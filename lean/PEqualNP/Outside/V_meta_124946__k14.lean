import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124946__k14_aux
abbrev NPs := List (Nat × Nat)
abbrev Ns := List Nat
abbrev Nf := Finset Nat


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α: Type} [DecidableEq α] (bop: α → α → Finset α) (uop: α → Finset α) (goal: α)

def build: ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv: ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A: Finset α) (z: α): Prop:=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s: Finset α) (z: α) (s': Finset α): Prop:=
  ∃ A rest: Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def lTr: List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ lTr zs s'

variable {bop uop goal}

theorem eY62 {k n: ℕ} {av: Finset α} (h: build bop uop goal k av) (hle: k ≤ n) :
    build bop uop goal n av:= by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem eY55 {k: ℕ} {av1 av2: Finset α} (h: build bop uop goal k av1) (hsub: av1 ⊆ av2) :
    build bop uop goal k av2:= by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem eY25 {u: ℕ} {av0 av1 av2: Finset α}
    (h: reachAv bop uop u av0 av1) (hsub: av2 ⊆ av1): reachAv bop uop u av0 av2:= by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem eY78 {u m: ℕ} {av0 av: Finset α}
    (hr: reachAv bop uop u av0 av) (hb: build bop uop goal m av) :
    build bop uop goal (u + m) av0:= by
  induction u generalizing av0 with
  | zero => simpa using eY55 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem eY43 {u: ℕ} {av0 av: Finset α} (h: reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av:= Or.inl h

theorem eY49 {u: ℕ} {av0 av: Finset α} (h: reachAv bop uop u av0 av)
    {a b z: α} (ha: a ∈ av) (hb: b ∈ av) (hab: a ≠ b) (hz: z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av):= by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem eY48 {u: ℕ} {av0 av: Finset α} (h: reachAv bop uop u av0 av)
    {a z: α} (ha: a ∈ av) (hz: z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av):= by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem eY91 {u: ℕ} {av0 s s': Finset α} {z: α}
    (hr: reachAv bop uop u av0 s) (hs: liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s':= by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub: rest ⊆ s:= hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha: a ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    have hb: b ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    exact eY25 (eY49 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha: a ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    exact eY25 (eY48 hr ha hz) (Finset.insert_subset_insert z hsub)

theorem eY61 {k: ℕ} {av: Finset α} (h: build bop uop goal k av) :
    ∃ zs: List α, zs.length ≤ k ∧ ∃ s ⊆ av, lTr bop uop goal zs s:= by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩:= ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩:= ih tail
      by_cases sub: t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem: z ∈ t:= by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout: z ∉ av:= fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:= t.erase z
        have hrest: rest ⊆ av:= by
          intro u hu; have hu':= Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s: Finset α:= ({a, b}: Finset α) ∪ rest
        have hs: s ⊆ av:= Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩:= ih tail
      by_cases sub: t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem: z ∈ t:= by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout: z ∉ av:= fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:= t.erase z
        have hrest: rest ⊆ av:= by
          intro u hu; have hu':= Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s: Finset α:= {a} ∪ rest
        have hs: s ⊆ av:= Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem eY71 {zs: List α} {s: Finset α} (h: lTr bop uop goal zs s) :
    build bop uop goal zs.length s:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb:= ih htl
    have hsub: insert z rest ⊆ insert z s:= Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, eY55 hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, eY55 hb hsub⟩)

theorem eY17 {zs: List α} {s: Finset α} (h: lTr bop uop goal zs s) :
    s.card ≤ zs.length + 1:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr: z ∉ rest:= fun hm => hout (Finset.mem_union_right _ hm)
    have ht:= ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:= Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1:= Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem eY57 (D: α → Prop) (hd: D goal)
    (hbop: ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop: ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs: List α} {s: Finset α} (h: lTr bop uop goal zs s): ∃ w ∈ s, D w:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩:= ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem eY36 (D: α → Prop) (hd: D goal)
    (hbop: ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs: List α} {s: Finset α} (h: lTr bop uop goal zs s) (hc: s.card = zs.length + 1) :
    ∃ w ∈ s, D w:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr: z ∉ rest:= fun hm => hout (Finset.mem_union_right _ hm)
    have ht:= eY17 htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:= Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1:= Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard': (insert z rest).card = zs.length + 1:= by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩:= ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop: ℕ → ℕ → Nf) (uop: ℕ → Nf) (goal: ℕ)

def liveStepPor (ls: ℕ) (s: Nf) (z: ℕ) (s': Nf): Prop:=
  ∃ A rest: Nf, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def lPr: ℕ → Ns → Nf → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ lPr z zs s'

variable {bop uop goal}

theorem eY12 {ls: ℕ} {zs: Ns} {s: Nf} (h: lPr bop uop goal ls zs s) :
    lTr bop uop goal zs s:= by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma eY96 {s0 s1 s2: Nf} {z1 z2: ℕ}
    (h1: liveStep bop uop s0 z1 s1) (h2: liveStep bop uop s1 z2 s2)
    (hnot: ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2):= by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne: z1 ≠ z2:= fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond: ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2):= fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2: z1 ∉ A2:= fun hm => hcond (Or.inr (Or.inl hm))
  have hlt: z2 < z1:= by
    have hle: z2 ≤ z1:= Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2: z1 ∈ r2:= by
    have hm: z1 ∈ A2 ∪ r2:= hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q:= r2.erase z1
  have hz1_nQ: z1 ∉ Q:= Finset.notMem_erase z1 r2
  have hr2_eq: r2 = insert z1 Q:= (Finset.insert_erase hz1_r2).symm
  have hz1_nr1: z1 ∉ r1:= fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq: r1 = A2 ∪ Q:= by
    ext x
    have hmem: x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q):= by
      have: insert z1 r1 = A2 ∪ insert z1 Q:= by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx: x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0: z2 ∈ s0
  · left
    have hz2_nr1: z2 ∉ r1:= fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1: z2 ∈ A1:= (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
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

def listLex: Ns → Ns → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma eY104: ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact eY104 xs htl

lemma eY58 (pfx: Ns) {xs ys: Ns} (h: listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys):= by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma eY107: ∀ (t: ℕ) (P: Ns → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs:= by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx: xs = []:= List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd: ∃ a: ℕ, ∃ tl: Ns, tl.length = t ∧ P (a :: tl):= by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0:= Nat.find hex_hd
    have ha0: ∃ tl: Ns, tl.length = t ∧ P (a0 :: tl):= Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩:= ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop: ℕ → ℕ → Nf) (uop: ℕ → Nf): Ns → Nf → Nf → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma eY81 {p q: Ns} {s0 s1 s2: Nf}
    (h1: traceReach bop uop p s0 s1) (h2: traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2:= by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma eY95 {p: Ns} {s0 s1 s2: Nf} {z: ℕ}
    (h1: traceReach bop uop p s0 s1) (h2: liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2:=
  eY81 h1 ⟨s2, h2, rfl⟩

lemma eY45 {p q: Ns} {s0 s1: Nf}
    (h1: traceReach bop uop p s0 s1) (h2: lTr bop uop goal q s1) :
    lTr bop uop goal (p ++ q) s0:= by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma eY65 {p: Ns} {av0 s0 s: Nf}
    (hsub: s0 ⊆ av0) (h: traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s:= by
  have h0: reachAv bop uop 0 av0 s0:= hsub
  have go: ∀ (p: Ns) (u: ℕ) (s1 s2: Nf),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2:= by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr':= eY91 hr hst
      have res:= ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma eY82 {t: ℕ} {av0 s0: Nf} {full_zs: Ns} (hs0: s0 ⊆ av0)
    (hmin_len: ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ lTr bop uop goal zs s)
    (hmin_lex: ∀ ys, ys.length = t → (∃ s' ⊆ av0, lTr bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx: Ns) (pfx: Ns) (s: Nf),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      lTr bop uop goal sfx s →
      lPr bop uop goal (pfx.getLastD 0) sfx s:= by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2: liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:= by
      cases hpeq: pfx.reverse with
      | nil =>
        have hp: pfx = []:= List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp: pfx = prev_rev.reverse ++ [z1]:= by
          have:= congrArg List.reverse hpeq; simpa using this
        have hlast: pfx.getLastD 0 = z1:= by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit: ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s:= by
          rw [hp] at hreach
          have go: ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s:= by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩:= ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩:= hsplit
        rcases eY96 hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av: reachAv bop uop prev_rev.reverse.length av0 s':=
            eY25 (eY65 hs0 hr_prev) hs'sub
          have htr_short: lTr bop uop goal (z1 :: sfx) s':= ⟨s_next, hst_short, htr_tl⟩
          have hb_tl: build bop uop goal (1 + sfx.length) s':= by
            simpa [Nat.add_comm] using eY71 htr_short
          have hb_all: build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            eY78 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩:= eY61 hb_all
          have hlt_t: zs'.length < t:= by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:= prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys: lTr bop uop goal ys s0:=
            eY45 hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys: ys.length = t:= by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex: listLex ys full_zs:= by
            have heq: full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):= by rw [← heq_full, hp]; simp
            rw [heq]; exact eY58 prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach': traceReach bop uop (pfx ++ [z2]) s0 s_next:= eY95 hreach hst2
    have heq': (pfx ++ [z2]) ++ sfx = full_zs:= by simpa [List.append_assoc] using heq_full
    have hlast': (pfx ++ [z2]).getLastD 0 = z2:= by simp
    have htl_por:= ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem eY106 {k: ℕ} {av0: Nf} (h: build bop uop goal k av0) :
    ∃ zs: Ns, zs.length ≤ k ∧ ∃ s ⊆ av0, lPr bop uop goal 0 zs s:= by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩:= eY61 h
  have hex: ∃ t: ℕ, ∃ zs: Ns, zs.length = t ∧ ∃ s ⊆ av0, lTr bop uop goal zs s:=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t:= Nat.find hex
  have ht_le: t ≤ k:= le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec: ∃ zs: Ns, zs.length = t ∧ ∃ s ⊆ av0, lTr bop uop goal zs s:= Nat.find_spec hex
  have hmin_len: ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ lTr bop uop goal zs s:= by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩:=
    eY107 t (fun xs => ∃ s ⊆ av0, lTr bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor:= eY82 hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem eY4 {β: Type} (L: List β) (f: β → Bool) (c: ℕ)
    (h1: (L.take c).all f = true) (h2: (L.drop c).all f = true): L.all f = true:= by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem eY2 {β: Type} (L: List β) (f: β → Bool) (s c: ℕ)
    (h1: ((L.drop s).take c).all f = true) (h2: (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true:= by
  have h2': ((L.drop s).drop c).all f = true:= by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β: Type} (L: List α) (g: α → β) (f: β → Bool)
    (h: (L.map g).all f = true): L.all (fun x => f (g x)) = true:= by
  simpa [List.all_map] using h

theorem eY1 {α: Type} {P: α → Prop}: ∀ x ∈ ([]: List α), P x:= fun _ h => nomatch h

theorem eY0 {α: Type} {P: α → Prop} {a: α} {l: List α} (ha: P a) (hl: ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x:= fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem eY23 {α: Type} {f: α → ℕ} {goal: ℕ} {ws: List α}
    (hn: (ws.map f).Nodup) (hs: (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal:= by
  have hc:= List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma eY121 {α: Type} {a b: α} {ws: List α} (ha: a ∈ ws) (hb: b ∈ ws) (hab: a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))):= by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩:= List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩:= List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩:= ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b: ℕ): Nat.land a b = a &&& b:= rfl
lemma lor_eq (a b: ℕ): Nat.lor a b = a ||| b:= rfl
lemma xor_eq (a b: ℕ): Nat.xor a b = a ^^^ b:= rfl

theorem brec {α: Type} (f t: α) (c: Bool) :
    (Bool.rec (motive:= fun _ => α) f t c) = if c = true then t else f:= by
  cases c <;> rfl

def laneV (x l: ℕ): ℕ:= (x >>> (6 * l)) &&& 63

lemma eY38 (x l: ℕ): laneV x l = (x / 64 ^ l) % 64:= by
  unfold laneV
  have h63: (63: ℕ) = 2 ^ 6 - 1:= by decide
  have h64: (64: ℕ) ^ l = 2 ^ (6 * l):= by
    have: (64: ℕ) = 2 ^ 6:= by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma eY5 (x: ℕ): laneV x 0 = x % 64:= by rw [eY38]; simp

lemma eY6 (x l: ℕ): laneV x (l + 1) = laneV (x / 64) l:= by
  rw [eY38, eY38, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l: ℕ): laneV x l < 64:= by
  rw [eY38]; exact Nat.mod_lt _ (by decide)

lemma eY115 {x L l: ℕ} (hx: x < 64 ^ L) (hl: L ≤ l): laneV x l = 0:= by
  rw [eY38]
  have hle: 64 ^ L ≤ 64 ^ l:= Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma eY22 (x y l: ℕ): laneV (x &&& y) l = laneV x l &&& laneV y l:= by
  unfold laneV
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63: ℕ).testBit r <;> rfl

lemma eY37 (x y l: ℕ): laneV (x ||| y) l = laneV x l ||| laneV y l:= by
  unfold laneV
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63: ℕ).testBit r <;> rfl

lemma eY39: ∀ (L x y: ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneV x l + laneV y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneV (x + y) l = laneV x l + laneV y l:= by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0: x = 0:= by simp at hx; omega
    have hy0: y = 0:= by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy': y / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0: x % 64 + y % 64 < 64:= by simpa [eY5] using hsum 0 (Nat.zero_lt_succ L)
    have htail: ∀ l < L, laneV (x / 64) l + laneV (y / 64) l < 64:= fun l hl => by
      simpa [eY6] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩:= ih (x / 64) (y / 64) hx' hy' htail
    have hdiv: (x + y) / 64 = x / 64 + y / 64:= by omega
    have hmod: (x + y) % 64 = x % 64 + y % 64:= by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have: 64 ^ (L + 1) = 64 * 64 ^ L:= by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [eY5, eY5, eY5, hmod]
      | succ l => rw [eY6, eY6, eY6, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma eY3: ∀ (L x y: ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneV y l ≤ laneV x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneV (x - y) l = laneV x l - laneV y l:= by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0: x = 0:= by simp at hx; omega
    have hy0: y = 0:= by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy': y / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0: y % 64 ≤ x % 64:= by simpa [eY5] using hle 0 (Nat.zero_lt_succ L)
    have htail: ∀ l < L, laneV (y / 64) l ≤ laneV (x / 64) l:= fun l hl => by
      simpa [eY6] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩:= ih (x / 64) (y / 64) hx' hy' htail
    have hge_div: y / 64 ≤ x / 64:= by
      by_contra hlt
      have hgt: x / 64 < y / 64:= Nat.lt_of_not_le hlt
      have: ∀ (k a b: ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneV b l ≤ laneV a l) → b ≤ a:= by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha': a / 64 < 64 ^ k:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb': b / 64 < 64 ^ k:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd: b % 64 ≤ a % 64:= by simpa [eY5] using h 0 (Nat.zero_lt_succ k)
          have htl:= ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [eY6] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv: (x - y) / 64 = x / 64 - y / 64:= by omega
    have hmod: (x - y) % 64 = x % 64 - y % 64:= by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [eY5, eY5, eY5, hmod]
    | succ l => rw [eY6, eY6, eY6, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def pkG: ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * pkG L

def pkI (K: ℕ): NPs → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * pkI K rest

lemma eY145 (L: ℕ): pkG L < 64 ^ L:= by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold pkG; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma eY122 (L l: ℕ) (hl: l < L): laneV (pkG L) l = 32:= by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold pkG
    cases l with
    | zero => rw [eY5]; omega
    | succ l =>
      rw [eY6]
      have hdiv: (32 + 64 * pkG L) / 64 = pkG L:= by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma eY13: ∀ (L x: ℕ), x < 64 ^ L →
    (x &&& pkG L = pkG L ↔ ∀ l < L, 32 ≤ laneV x l):= by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0: x = 0:= by simp at hx; omega
    subst hx0; simp [pkG]
  | succ L ih =>
    intro x hx
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit: ∀ a b: ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):= by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64: (64: ℕ) = 2 ^ 6:= by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr: r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64: (64: ℕ) = 2 ^ 6:= by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr: r < 6
        · have h64: (64: ℕ) = 2 ^ 6:= by decide
          have h1:= congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64: (64: ℕ) = 2 ^ 6:= by decide
          have hr': r = (r - 6) + 6:= by omega
          have h1:= congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold pkG
    have hm: (32 + 64 * pkG L) % 64 = 32:= by omega
    have hd: (32 + 64 * pkG L) / 64 = pkG L:= by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32: ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v):= by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [eY5]; exact h0
      | succ l => rw [eY6]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [eY5] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [eY6] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma eY83 (K: ℕ) (lns: NPs)
    (hK: K ≤ 30) (hLb: ∀ p ∈ lns, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    pkI K lns < 64 ^ lns.length ∧
    ∀ l < lns.length, laneV (pkI K lns) l = 32 + K - (lns.getD l (0, 0)).2:= by
  induction lns with
  | nil => exact ⟨by simp [pkI], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp:= hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩:= ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval: 32 + K - p.2 < 64:= by omega
    unfold pkI
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [eY5]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [eY6]
        have hdiv: ((32 + K - p.2) + 64 * pkI K rest) / 64 = pkI K rest:= by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma eY14 {x y L: ℕ} (hx: x < 64 ^ L): x &&& y < 64 ^ L:=
  lt_of_le_of_lt Nat.and_le_left hx

lemma eY119 {u v: ℕ} (hu: u ≤ 1) (hv: v ≤ 1): (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1):= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma eY109 {u v: ℕ} (hu: u ≤ 1) (hv: v ≤ 1): (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1):= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma eY114 {x y: ℕ} (hx: x ≤ 1) (hy: y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1):= by
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma eY94 {aa ab ba bb: ℕ} (h1: aa ≤ 1) (h2: ab ≤ 1) (h3: ba ≤ 1) (h4: bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)):= by
  rcases (by omega: aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega: ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega: ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega: bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma eY98 {aa ab ba bb: ℕ} (h1: aa ≤ 1) (h2: ab ≤ 1) (h3: ba ≤ 1) (h4: bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)):= by
  rcases (by omega: aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega: ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega: ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega: bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma eY113 {u v x y: ℕ} (h1: u ≤ 1) (h2: v ≤ 1) (h3: x ≤ 1) (h4: y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1:= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma eY120 {u v x y: ℕ} (h1: u ≤ 1) (h2: v ≤ 1) (h3: x ≤ 1) (h4: y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1:= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma eY20 {x y L: ℕ} (hx: x < 64 ^ L) (hy: y < 64 ^ L): x ||| y < 64 ^ L:= by
  have h64: (64: ℕ) ^ L = 2 ^ (6 * L):= by
    have: (64: ℕ) = 2 ^ 6:= by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bM (M a b: ℕ): Nf:= ({a &&& b, a ||| b}: Nf).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uM (M a: ℕ): Nf:= ({M ^^^ a}: Nf).filter (fun z => z ≠ 0 ∧ z ≠ M)
def avl (M: ℕ) (av: Nf) (x: ℕ): Prop:= x = 0 ∨ x = M ∨ x ∈ av

lemma eY108 (M a b: ℕ): bM M a b = bM M b a:= by
  simp [bM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma eY7 (M a b: ℕ): (a &&& b) &&& M = (a &&& M) &&& (b &&& M):= by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma eY11 (M a b: ℕ): (a ||| b) &&& M = (a &&& M) ||| (b &&& M):= by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma eY33 {M M': ℕ} (hsub: M' &&& M = M') (a: ℕ): (M ^^^ a) &&& M' = M' ^^^ (a &&& M'):= by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:= congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma eY136 {M x: ℕ} (h: x &&& M = x): x &&& M = x:= h
lemma eY21 {M x: ℕ} (h: x &&& M = x): x ||| M = M:= by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:= congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma eY42 {M M': ℕ} (av: Nf) {a b z: ℕ}
    (ha: avl M' av (a &&& M')) (hb: avl M' av (b &&& M'))
    (hz: z ∈ bM M a b) :
    avl M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bM M' a' b'):= by
  simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0: z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1: z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [eY7] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, eY7]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he: a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [eY11] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, eY21 (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, eY21 (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he: a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma eY41 {M M': ℕ} (hsub: M' &&& M = M') (av: Nf) {a z: ℕ}
    (ha: avl M' av (a &&& M')) (hz: z ∈ uM M a) :
    avl M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uM M' a'):= by
  simp only [uM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [eY33 hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0: M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1: M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w: ℕ): Bool:= decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma eY10 (M' w: ℕ): isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):= by
  unfold isFlatOn; simp

theorem eY30 {M M' tg0: ℕ} (hsub: M' &&& M = M')
    (ht0: tg0 &&& M' ≠ 0) (ht1: tg0 &&& M' ≠ M') :
    ∀ (zs: Ns) (s: Nf) (av: Nf),
      lTr (bM M) (uM M) tg0 zs s →
      (∀ w ∈ s, avl M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bM M') (uM M') (tg0 &&& M') m av:= by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {tg0} at htr; subst htr
    have hnf: isFlatOn M' tg0 = false:= by
      cases h: isFlatOn M' tg0
      · rfl
      · rcases (eY10 M' tg0).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc: ({tg0}: Nf).filter (fun w => isFlatOn M' w = true) = ∅:= by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv tg0 (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest: ∀ w ∈ rest, avl M' av (w &&& M'):= fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem: a ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem: b ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:= hinv a ha_mem
      have hb_inv:= hinv b hb_mem
      have hcard_s: (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):= by
        rw [hs, Finset.filter_union]
        have hu:= Finset.card_union_le (({a, b}: Nf).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair: (({a, b}: Nf).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):= by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s': ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0):= by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat: isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true:= by
        intro hfa hfb
        rw [eY10] at hfa hfb ⊢
        simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [eY7]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [eY11]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv: isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in: avl M' av (z &&& M'):= by
          rcases htriv with hfa | hfb | hfz
          · rcases (eY10 M' a).mp hfa with h0 | h1
            · simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [eY7, h0]; left; simp
              · rw [eY11, h0, Nat.zero_or]; exact hb_inv
            · simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [eY7, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [eY11, h1, Nat.or_comm, eY21 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (eY10 M' b).mp hfb with h0 | h1
            · simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [eY7, h0]; left; simp
              · rw [eY11, h0, Nat.or_zero]; exact ha_inv
            · simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [eY7, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [eY11, h1, eY21 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (eY10 M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv': ∀ w ∈ insert z rest, avl M' av (w &&& M'):= fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:= ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa: isFlatOn M' a <;> cases hfb: isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:= hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩:= htriv
        have hfa': isFlatOn M' a = false:= Bool.eq_false_iff.mpr hfa
        have hfb': isFlatOn M' b = false:= Bool.eq_false_iff.mpr hfb
        have hfz': isFlatOn M' z = false:= Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases eY42 av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv': ∀ w ∈ insert z rest, avl M' av (w &&& M'):= fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩:= ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv': ∀ w ∈ insert z rest, avl M' (insert (z &&& M') av) (w &&& M'):= by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩:= ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem: a ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:= hinv a ha_mem
      have hzeq: z = M ^^^ a:= (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq: isFlatOn M' z = isFlatOn M' a:= by
        rw [hzeq, Bool.eq_iff_iff, eY10, eY10, eY33 hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:= congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have:= congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s: (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):= by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu:= Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s': ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):= by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa: isFlatOn M' a = true
      · have hz_in: avl M' av (z &&& M'):= by
          rcases (eY10 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv': ∀ w ∈ insert z rest, avl M' av (w &&& M'):= fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:= ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases eY41 hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv': ∀ w ∈ insert z rest, avl M' av (w &&& M'):= fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩:= ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv': ∀ w ∈ insert z rest, avl M' (insert (z &&& M') av) (w &&& M'):= by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩:= ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc: List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem eY66 (l: List Bool) (i: ℕ): (enc l).testBit i = l.getD i false:= by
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

def loOf (ps0: NPs) (w: ℕ): ℕ:= enc (ps0.map fun pq => w.testBit pq.1)
def hiOf (ps0: NPs) (w: ℕ): ℕ:= enc (ps0.map fun pq => w.testBit pq.2)

lemma eY80 {α: Type} (l: List α) (f: α → Bool) (r: ℕ) :
    (l.map f).getD r false = if h: r < l.length then f l[r] else false:= by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h: r < l.length
  · simp [h]
  · simp [h]

lemma eY8 (ps0: NPs) (w r: ℕ) :
    (loOf ps0 w).testBit r = if h: r < ps0.length then w.testBit ps0[r].1 else false:= by
  rw [loOf, eY66, eY80]

lemma eY9 (ps0: NPs) (w r: ℕ) :
    (hiOf ps0 w).testBit r = if h: r < ps0.length then w.testBit ps0[r].2 else false:= by
  rw [hiOf, eY66, eY80]

lemma loOf_and (ps0: NPs) (a b: ℕ): loOf ps0 (a &&& b) = loOf ps0 a &&& loOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, eY8, eY8, eY8]
  split_ifs <;> simp

lemma loOf_or (ps0: NPs) (a b: ℕ): loOf ps0 (a ||| b) = loOf ps0 a ||| loOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, eY8, eY8, eY8]
  split_ifs <;> simp

lemma hiOf_and (ps0: NPs) (a b: ℕ): hiOf ps0 (a &&& b) = hiOf ps0 a &&& hiOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, eY9, eY9, eY9]
  split_ifs <;> simp

lemma hiOf_or (ps0: NPs) (a b: ℕ): hiOf ps0 (a ||| b) = hiOf ps0 a ||| hiOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, eY9, eY9, eY9]
  split_ifs <;> simp

lemma loOf_xor {M: ℕ} {ps0: NPs} (hM: ∀ pq ∈ ps0, M.testBit pq.1 = true) (a: ℕ) :
    loOf ps0 (M ^^^ a) = (2 ^ ps0.length - 1) ^^^ loOf ps0 a:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, eY8, eY8]
  by_cases hr: r < ps0.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M: ℕ} {ps0: NPs} (hM: ∀ pq ∈ ps0, M.testBit pq.2 = true) (a: ℕ) :
    hiOf ps0 (M ^^^ a) = (2 ^ ps0.length - 1) ^^^ hiOf ps0 a:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, eY9, eY9]
  by_cases hr: r < ps0.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M tg0: ℕ) (cells: Ns): NPs:=
  (cells.filter fun b => M.testBit b && tg0.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !tg0.testBit b).map fun q => (p, q)

lemma eY46 (M tg0: ℕ) (cells: Ns) :
    ∀ pq ∈ mkPairs M tg0 cells,
      M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false:= by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt: ℕ
  lo: ℕ
  hi: ℕ
  s0: ℕ
  s1: ℕ
  a: ℕ
  b: ℕ
  c: ℕ
  deriving DecidableEq

abbrev Ws := List W

structure St where
  ls: ℕ
  pz: ℕ
  ws: Ws
  deriving DecidableEq

section FastEval

def st (n: ℕ) (f: ℕ → Bool): Bool:=
  Nat.rec (motive:= fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α: Type} (n: ℕ) (f: ℕ → α): α:=
  Nat.rec (motive:= fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n: ℕ) (f: ℕ → Bool): st n f = f n:= by cases n <;> rfl
theorem stT_eq {α: Type} (n: ℕ) (f: ℕ → α): stT n f = f n:= by cases n <;> rfl

def orB (x y: Bool): Bool:= Bool.rec (motive:= fun _ => Bool) y true x
theorem orB_eq (x y: Bool): orB x y = (x || y):= by cases x <;> rfl

def porOk (ls a b s: ℕ): Bool:=
  Bool.rec (motive:= fun _ => Bool)
    (Bool.rec (motive:= fun _ => Bool)
      (Bool.rec (motive:= fun _ => Bool)
        (Bool.rec (motive:= fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s: ℕ): Bool:=
  Bool.rec (motive:= fun _ => Bool)
    (Bool.rec (motive:= fun _ => Bool)
      (Bool.rec (motive:= fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s: ℕ) (h: ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s): porOk ls a b s = true:= by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble: Nat.ble s ls = false:= by
      cases hb: Nat.ble s ls
      · rfl
      · have:= Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem eY144 (ls a s: ℕ) (h: ls = 0 ∨ ls = a ∨ ls < s): porOk1 ls a s = true:= by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble: Nat.ble s ls = false:= by
      cases hb: Nat.ble s ls
      · rfl
      · have:= Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d: Bool) (w: W): ℕ:= Bool.rec (motive:= fun _ => ℕ) w.s0 w.s1 d

def ncW (d: Bool) (ws: Ws): ℕ:=
  List.rec (motive:= fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem eY54 (d: Bool): ncW d [] = 0:= rfl
theorem eY19 (d: Bool) (w: W) (ws: Ws): ncW d (w :: ws) = (wsep d w) ||| ncW d ws:= rfl

theorem eY90 (d: Bool) (l1 l2: Ws): ncW d (l1 ++ l2) = ncW d l1 ||| ncW d l2:= by
  induction l1 with
  | nil => simp [eY54]
  | cons x xs ih => simp [eY19, ih, Nat.or_assoc]

theorem eY47 (d: Bool) (ws: Ws) (r: ℕ) :
    (ncW d ws).testBit r = ws.any (fun w => (wsep d w).testBit r):= by
  induction ws with
  | nil => simp [eY54]
  | cons w ws ih => simp [eY19, ih]

def dPG (spm: ℕ) (ws: Ws): ℕ → ℕ → Bool:=
  List.rec (motive:= fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) spm)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncW true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive:= fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive:= fun _ => Bool)
               (Bool.rec (motive:= fun _ => Bool)
                 (orB
                   (Bool.rec (motive:= fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) spm))
                   (Bool.rec (motive:= fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) spm)))
                 (Bool.rec (motive:= fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) spm))
                 (Nat.beq s1 sA))
               (Bool.rec (motive:= fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) spm))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) spm))))
    ws

def disjPair (spm: ℕ) (ws: Ws): Bool:=
  Bool.rec (motive:= fun _ => Bool) (dPG spm ws 0 0) true (Nat.beq (ncW false ws) spm)

def memW (z: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive:= fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z: ℕ) (ws: Ws): memW z ws = (ws.map W.tt).contains z:= by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive:= fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq: Nat.beq z x.tt = (z == x.tt):= rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z: ℕ) (ws: Ws): Bool:=
  Bool.rec (motive:= fun _ => Bool)
    (Bool.rec (motive:= fun _ => Bool)
      (Bool.rec (motive:= fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem eY79 {cell z: ℕ} {ws: Ws} (h0: z ≠ 0) (h1: z ≠ cell) (hm: z ∉ ws.map W.tt) :
    isFreshW cell z ws = true:= by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0: Nat.beq z 0 = false:= by
    cases h: Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1: Nat.beq z cell = false:= by
    cases h: Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm: (ws.map W.tt).contains z = false:= by
    cases h: (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc: Ws) (k: Ws → Bool): Bool:=
  List.rec (motive:= fun _ => Ws → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs: Ws): ∀ acc k, revK xs acc k = k (xs.reverse ++ acc):= by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (tg0: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun a t _ => List.rec (motive:= fun _ => Bool) (Nat.beq a.tt tg0) (fun _ _ _ => false) t) ws

theorem eY92 (tg0: ℕ) (ws: Ws): isGoalW tg0 ws = (ws.map W.tt == [tg0]):= by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (tg0 ngl: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun a t _ => List.rec (motive:= fun _ => Bool)
      (orB (Nat.beq a.tt tg0) (Nat.beq a.tt ngl))
      (fun b t2 _ => List.rec (motive:= fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) tg0) (Nat.beq (Nat.lor a.tt b.tt) tg0))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell tg0 ngl: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun a t _ => List.rec (motive:= fun _ => Bool)
      (orB (Nat.beq a.tt tg0) (Nat.beq a.tt ngl))
      (fun b t2 _ => List.rec (motive:= fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt tg0)
           (orB (Nat.beq b.tt tg0)
           (orB (Nat.beq ab tg0)
           (orB (Nat.beq aob tg0)
           (orB (Nat.beq ab ngl)
           (orB (Nat.beq aob ngl)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) tg0)
                (orB (Nat.beq (Nat.lor na b.tt) tg0)
                (orB (Nat.beq (Nat.land a.tt nb) tg0)
                     (Nat.beq (Nat.lor a.tt nb) tg0))))))))))
        (fun c t3 _ => List.rec (motive:= fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt tg0)
             (orB (Nat.beq b.tt tg0)
             (orB (Nat.beq c.tt tg0)
             (orB (Nat.beq (Nat.land ab c.tt) tg0)
             (orB (Nat.beq (Nat.lor aob c.tt) tg0)
             (orB (Nat.beq (Nat.lor ab c.tt) tg0)
             (orB (Nat.beq (Nat.land aob c.tt) tg0)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) tg0)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) tg0)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) tg0)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) tg0)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws: Ws): ℕ:=
  List.rec (motive:= fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws: Ws): lenW ws = ws.length:= by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (spm: ℕ) (chkT chkS: Bool) (next: ℕ → ℕ → Ws → Bool) (ls z: ℕ) (c: Ws): Bool:=
  Bool.rec (motive:= fun _ => Bool)
    (Bool.rec (motive:= fun _ => Bool) (next ls z c) (Bool.rec (motive:= fun _ => Bool) false (next ls z c) (disjPair spm c)) chkS)
    (Bool.rec (motive:= fun _ => Bool) false (next ls z c) (Nat.beq (ncW false c) spm))
    chkT

def bOne (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (a b: W) (sa sb pc1: ℕ) (pre mid post: Ws) (isOr: Bool): Bool:=
  st (Bool.rec (motive:= fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive:= fun _ => Bool) false
      (st (Bool.rec (motive:= fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive:= fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive:= fun _ => Bool) false
           (Bool.rec (motive:= fun _ => Bool) false
             (st (Bool.rec (motive:= fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive:= fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pc1 (ncW d post)) (Bool.rec (motive:= fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive:= fun _ => Bool) false
                     (Bool.rec (motive:= fun _ => Bool) false
                       (callChk spm false (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz mN) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ spm))
                     (Nat.ble (Nat.sub sz 1) mN))
                 (orB
                   (Bool.rec (motive:= fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive:= fun _ => Bool) false
                         (Bool.rec (motive:= fun _ => Bool) false
                           (callChk spm (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz mN) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) mN) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) spm))
                         (Nat.beq (Nat.land pza gd0) gd0))
                     (Nat.ble sz mN))
                 (orB
                   (Bool.rec (motive:= fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive:= fun _ => Bool) false
                         (Bool.rec (motive:= fun _ => Bool) false
                           (callChk spm (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz mN) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) mN) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) spm))
                         (Nat.beq (Nat.land pzb gd0) gd0))
                     (Nat.ble sz mN))
                   (Bool.rec (motive:= fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive:= fun _ => Bool) false
                         (callChk spm (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) mN) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) mN) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab gd0) gd0))
                     (Nat.ble (Nat.succ sz) mN)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 gd0) gd0))
      (porOk ls a.tt b.tt tt)

def bInner (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (a: W) (sa: ℕ) (pre: Ws) (rem mid: Ws) (pc1: ℕ): Bool:=
  List.rec (motive:= fun _ => Ws → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pc1 =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:= fun _ => Bool)
          (Bool.rec (motive:= fun _ => Bool) (ih (b :: mid) (Nat.lor pc1 sb)) true
            (bOne cell spm gd0 d mN sz ls pz next ws a b sa sb pc1 pre mid post true))
          true
          (bOne cell spm gd0 d mN sz ls pz next ws a b sa sb pc1 pre mid post false))
    rem mid pc1

def bOuter (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (rem pre: Ws) (pc0: ℕ): Bool:=
  List.rec (motive:= fun _ => Ws → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre pc0 =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:= fun _ => Bool) (ih (a :: pre) (Nat.lor pc0 sa)) true
          (bInner cell spm gd0 d mN sz ls pz next ws a sa pre rest [] pc0))
    rem pre pc0

def uOne (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (a: W) (pc0: ℕ) (pre post: Ws): Bool:=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive:= fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive:= fun _ => Bool) false
          (Bool.rec (motive:= fun _ => Bool) false
            (st (Nat.xor spm a.lo) fun zlo =>
             st (Nat.xor spm a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor pc0 (ncW d post)) (Bool.rec (motive:= fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive:= fun _ => Bool) false
                    (Bool.rec (motive:= fun _ => Bool) false
                      (callChk spm (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz mN) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) mN) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ spm))
                    (Nat.ble sz mN))
                  (Bool.rec (motive:= fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive:= fun _ => Bool) false
                        (callChk spm (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) mN) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) mN) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza gd0) gd0))
                    (Nat.ble (Nat.succ sz) mN)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 gd0) gd0))
      (porOk1 ls a.tt tt)

def uAux (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (rem pre: Ws) (pc0: ℕ): Bool:=
  List.rec (motive:= fun _ => Ws → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre pc0 =>
      Bool.rec (motive:= fun _ => Bool) (ih (a :: pre) (Nat.lor pc0 (wsep d a))) true
        (uOne cell spm gd0 d mN sz ls pz next ws a pc0 pre post))
    rem pre pc0

def stepF (cell tg0 spm gd0: ℕ) (nk: ℕ) (next: ℕ → ℕ → Ws → Bool) (ls pz: ℕ) (ws: Ws): Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun mN =>
      orB (isGoalW tg0 ws)
        (Bool.rec (motive:= fun _ => Bool)
          (orB (bOuter cell spm gd0 true mN sz ls pz next ws ws [] 0)
               (uAux cell spm gd0 true mN sz ls pz next ws ws [] 0))
          (Bool.rec (motive:= fun _ => Bool) false (bOuter cell spm gd0 false mN sz ls pz next ws ws [] 0)
            (Nat.beq (ncW false ws) spm))
          (Nat.beq sz (Nat.succ mN)))

def eF (cell tg0 ngl spm gd0: ℕ): ℕ → ℕ → ℕ → Ws → Bool:=
  Nat.rec (motive:= fun _ => ℕ → ℕ → Ws → Bool)
    (fun _ _ ws => isGoalW tg0 ws)
    (fun k ih =>
      Nat.rec (motive:= fun _ => ℕ → ℕ → Ws → Bool)
        (fun _ _ ws => reach1W tg0 ngl ws)
        (fun k1 _ =>
          Nat.rec (motive:= fun _ => ℕ → ℕ → Ws → Bool)
            (fun _ _ ws => reach2W cell tg0 ngl ws)
            (fun k2 _ => stepF cell tg0 spm gd0 (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post: Ws): Ws:= pre.reverse ++ (mid.reverse ++ post)

def keepChk (spm: ℕ) (chkT chkS: Bool) (ls pz: ℕ) (c: Ws): List St:=
  if chkT then (if Nat.beq (ncW false c) spm then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair spm c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem eY112 (spm: ℕ) (chkT chkS: Bool) (next: ℕ → ℕ → Ws → Bool) (ls pz: ℕ) (c: Ws) :
    callChk spm chkT chkS next ls pz c = (keepChk spm chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws):= by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncW false c) spm <;> cases disjPair spm c <;> simp

def kidsBOne (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (ws: Ws)
    (a b: W) (sa sb pc1: ℕ) (r post: Ws) (isOr: Bool): List St:=
  let tt:= if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:= if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:= if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:= Nat.lor x y
  let pz0:= Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 gd0) gd0 then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:= if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi:= if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1:= Nat.xor zlo zhi
  let zs0:= Nat.land zlo zs1
  let nw: W:= ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ:= Nat.lor (Nat.lor pc1 (ncW d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) mN && Nat.beq baseZ spm then keepChk spm false (d && Nat.beq sz mN) tt pz0 (nw :: r) else []) ++
  (let pza:= Nat.sub pz0 a.c
   if Nat.ble sz mN && Nat.beq (Nat.land pza gd0) gd0 && Nat.beq (Nat.lor baseZ sa) spm
   then keepChk spm (d && Nat.beq sz mN) (d && Nat.beq (Nat.succ sz) mN) tt pza (nw :: a :: r) else []) ++
  (let pzb:= Nat.sub pz0 b.c
   if Nat.ble sz mN && Nat.beq (Nat.land pzb gd0) gd0 && Nat.beq (Nat.lor baseZ sb) spm
   then keepChk spm (d && Nat.beq sz mN) (d && Nat.beq (Nat.succ sz) mN) tt pzb (nw :: b :: r) else []) ++
  (let pzab:= Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) mN && Nat.beq (Nat.land pzab gd0) gd0
   then keepChk spm (d && Nat.beq (Nat.succ sz) mN) (d && Nat.beq (Nat.succ (Nat.succ sz)) mN) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (ws: Ws) (a: W) (sa: ℕ) (pre: Ws) :
    Ws → Ws → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pc1 =>
    let sb:= wsep d b
    let r:= rOfW pre mid post
    kidsBOne cell spm gd0 d mN sz ls pz ws a b sa sb pc1 r post false ++
    kidsBOne cell spm gd0 d mN sz ls pz ws a b sa sb pc1 r post true ++
    kidsBInner cell spm gd0 d mN sz ls pz ws a sa pre post (b :: mid) (Nat.lor pc1 sb)

def kidsBOuter (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (ws: Ws): Ws → Ws → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, pc0 =>
    let sa:= wsep d a
    kidsBInner cell spm gd0 d mN sz ls pz ws a sa pre rest [] pc0 ++
    kidsBOuter cell spm gd0 d mN sz ls pz ws rest (a :: pre) (Nat.lor pc0 sa)

def kidsUOne (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (ws: Ws) (a: W) (pc0: ℕ) (r post: Ws): List St:=
  let tt:= Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:= Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 gd0) gd0 then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:= Nat.xor spm a.lo
  let zhi:= Nat.xor spm a.hi
  let zs0:= Nat.land a.hi a.s1
  let nw: W:= ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ:= Nat.lor (Nat.lor pc0 (ncW d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz mN && Nat.beq baseZ spm
   then keepChk spm (d && Nat.beq sz mN) (d && Nat.beq (Nat.succ sz) mN) tt pz0 (nw :: r) else []) ++
  (let pza:= Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) mN && Nat.beq (Nat.land pza gd0) gd0
   then keepChk spm (d && Nat.beq (Nat.succ sz) mN) (d && Nat.beq (Nat.succ (Nat.succ sz)) mN) tt pza (nw :: a :: r) else [])

def kidsU (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (ws: Ws): Ws → Ws → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, pc0 =>
    kidsUOne cell spm gd0 d mN sz ls pz ws a pc0 (pre.reverse ++ post) post ++
    kidsU cell spm gd0 d mN sz ls pz ws post (a :: pre) (Nat.lor pc0 (wsep d a))

def kidsL (cell spm gd0: ℕ) (nk: ℕ) (st0: St): List St:=
  let sz:= lenW st0.ws
  let mN:= Nat.succ nk
  if Nat.beq sz (Nat.succ mN) then
    if Nat.beq (ncW false st0.ws) spm then kidsBOuter cell spm gd0 false mN sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell spm gd0 true mN sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell spm gd0 true mN sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma eY73 {α: Type} (c: Bool) (l: List α) (f: α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):= by
  cases c <;> simp

theorem bOne_eq (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) (a b: W) (sa sb pc1: ℕ) (pre mid post: Ws) (isOr: Bool) :
    bOne cell spm gd0 d mN sz ls pz next ws a b sa sb pc1 pre mid post isOr =
      (kidsBOne cell spm gd0 d mN sz ls pz ws a b sa sb pc1 (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws):= by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, eY112]
  have hd: ∀ (b1: Bool) (c: Bool), (if b1 = true then c else false) = (b1 && c):= by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) gd0) gd0
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            eY73, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) gd0) gd0
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            eY73, hd, Bool.and_assoc]

theorem bInner_eq (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) (a: W) (sa: ℕ) (pre: Ws) :
    ∀ rem mid pc1,
      bInner cell spm gd0 d mN sz ls pz next ws a sa pre rem mid pc1 =
        (kidsBInner cell spm gd0 d mN sz ls pz ws a sa pre rem mid pc1).any (fun s => next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pc1
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:= fun _ => Bool)
        (Bool.rec (motive:= fun _ => Bool) (bInner cell spm gd0 d mN sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pc1 sb)) true
          (bOne cell spm gd0 d mN sz ls pz next ws a b sa sb pc1 pre mid post true))
        true
        (bOne cell spm gd0 d mN sz ls pz next ws a b sa sb pc1 pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell spm gd0 d mN sz ls pz ws a b sa (wsep d b) pc1 (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell spm gd0 d mN sz ls pz ws a b sa (wsep d b) pc1 (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem eY149 (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) :
    ∀ rem pre pc0,
      bOuter cell spm gd0 d mN sz ls pz next ws rem pre pc0 =
        (kidsBOuter cell spm gd0 d mN sz ls pz ws rem pre pc0).any (fun s => next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre pc0
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:= fun _ => Bool)
        (bOuter cell spm gd0 d mN sz ls pz next ws rest (a :: pre) (Nat.lor pc0 sa)) true
        (bInner cell spm gd0 d mN sz ls pz next ws a sa pre rest [] pc0)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell spm gd0 d mN sz ls pz ws a (wsep d a) pre rest [] pc0).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) (a: W) (pc0: ℕ) (pre post: Ws) :
    uOne cell spm gd0 d mN sz ls pz next ws a pc0 pre post =
      (kidsUOne cell spm gd0 d mN sz ls pz ws a pc0 (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws):= by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, eY112]
  have hd: ∀ (b1: Bool) (c: Bool), (if b1 = true then c else false) = (b1 && c):= by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) gd0) gd0
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, eY73, hd, Bool.and_assoc]

theorem uAux_eq (cell spm gd0: ℕ) (d: Bool) (mN sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) :
    ∀ rem pre pc0,
      uAux cell spm gd0 d mN sz ls pz next ws rem pre pc0 =
        (kidsU cell spm gd0 d mN sz ls pz ws rem pre pc0).any (fun s => next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre pc0
    change Bool.rec (motive:= fun _ => Bool)
      (uAux cell spm gd0 d mN sz ls pz next ws post (a :: pre) (Nat.lor pc0 (wsep d a))) true
      (uOne cell spm gd0 d mN sz ls pz next ws a pc0 pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell spm gd0 d mN sz ls pz ws a pc0 (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem eY132 (cell tg0 spm gd0: ℕ) (nk: ℕ) (next: ℕ → ℕ → Ws → Bool) (st0: St) :
    stepF cell tg0 spm gd0 nk next st0.ls st0.pz st0.ws =
      (isGoalW tg0 st0.ws || (kidsL cell spm gd0 nk st0).any (fun s => next s.ls s.pz s.ws)):= by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, eY149, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncW false st0.ws) spm <;> simp

def sumC (ws: Ws): ℕ:=
  List.rec (motive:= fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (spm gd0 bi0 k: ℕ) (l: Ws): Bool:=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub bi0 (sumC l)) gd0) gd0 &&
  Nat.beq (ncW (!Nat.beq l.length (k + 1)) l) spm &&
  (if Nat.beq l.length k then disjPair spm l else true)

end FastEval

section Soundness

def bitLane (x L: ℕ) (P: ℕ → Prop): Prop:=
  x < 64 ^ L ∧ ∀ l < L, laneV x l ≤ 1 ∧ (laneV x l = 1 → P l)

structure WWF (M: ℕ) (ps0: NPs) (lns: NPs) (w: W): Prop where
  sub: w.tt &&& M = w.tt
  hlo: w.lo = loOf ps0 w.tt
  hhi: w.hi = hiOf ps0 w.tt
  hs1: w.s1 = w.lo ^^^ w.hi
  hs0: w.s0 = w.lo &&& w.s1
  ha: bitLane w.a lns.length (fun l => w.tt &&& (lns.getD l (0, 0)).1 = 0)
  hb: bitLane w.b lns.length (fun l => w.tt &&& (lns.getD l (0, 0)).1 = (lns.getD l (0, 0)).1)
  hc: w.c = w.a ||| w.b

lemma eY15 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) :
    bitLane w.c lns.length (fun l => isFlatOn (lns.getD l (0, 0)).1 w.tt = true):= by
  refine ⟨hw.hc ▸ eY20 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, eY37]
  have ⟨ha1, haP⟩:= hw.ha.2 l hl
  have ⟨hb1, hbP⟩:= hw.hb.2 l hl
  obtain ⟨h1, h2⟩:= eY119 ha1 hb1
  refine ⟨h1, fun he => (eY10 _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma eY24 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) (r: ℕ) :
    w.s0.testBit r = if h: r < ps0.length then (w.tt.testBit ps0[r].1 && !w.tt.testBit ps0[r].2) else false:= by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, eY8, eY9]
  split_ifs with hr
  · cases w.tt.testBit ps0[r].1 <;> cases w.tt.testBit ps0[r].2 <;> rfl
  · rfl

lemma eY31 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) (r: ℕ) :
    (w.hi &&& w.s1).testBit r = if h: r < ps0.length then (!w.tt.testBit ps0[r].1 && w.tt.testBit ps0[r].2) else false:= by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, eY8, eY9]
  split_ifs with hr
  · cases w.tt.testBit ps0[r].1 <;> cases w.tt.testBit ps0[r].2 <;> rfl
  · rfl

lemma eY28 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) (r: ℕ) :
    w.s1.testBit r = if h: r < ps0.length then (w.tt.testBit ps0[r].1 != w.tt.testBit ps0[r].2) else false:= by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, eY8, eY9]
  split_ifs with hr
  · cases w.tt.testBit ps0[r].1 <;> cases w.tt.testBit ps0[r].2 <;> rfl
  · rfl

lemma WWF_and {M: ℕ} {ps0: NPs} {lns: NPs} {a b: W}
    (ha: WWF M ps0 lns a) (hb: WWF M ps0 lns b) :
    let tt:= a.tt &&& b.tt
    let lo:= a.lo &&& b.lo
    let hi:= a.hi &&& b.hi
    let s1:= lo ^^^ hi
    let s0:= lo &&& s1
    let xa:= a.a ||| b.a
    let xb:= a.b &&& b.b
    WWF M ps0 lns ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩:= by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [eY7, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨eY20 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [eY37]
    have ⟨u1, uP⟩:= ha.ha.2 l hl; have ⟨v1, vP⟩:= hb.ha.2 l hl
    obtain ⟨h1, h2⟩:= eY119 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [eY7]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨eY14 ha.hb.1, fun l hl => ?_⟩
    rw [eY22]
    have ⟨u1, uP⟩:= ha.hb.2 l hl; have ⟨v1, vP⟩:= hb.hb.2 l hl
    obtain ⟨h1, h2⟩:= eY109 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [eY7, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M: ℕ} {ps0: NPs} {lns: NPs} {a b: W}
    (ha: WWF M ps0 lns a) (hb: WWF M ps0 lns b) :
    let tt:= a.tt ||| b.tt
    let lo:= a.lo ||| b.lo
    let hi:= a.hi ||| b.hi
    let s1:= lo ^^^ hi
    let s0:= lo &&& s1
    let xa:= a.a &&& b.a
    let xb:= a.b ||| b.b
    WWF M ps0 lns ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩:= by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [eY11, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨eY14 ha.ha.1, fun l hl => ?_⟩
    rw [eY22]
    have ⟨u1, uP⟩:= ha.ha.2 l hl; have ⟨v1, vP⟩:= hb.ha.2 l hl
    obtain ⟨h1, h2⟩:= eY109 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [eY11, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨eY20 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [eY37]
    have ⟨u1, uP⟩:= ha.hb.2 l hl; have ⟨v1, vP⟩:= hb.hb.2 l hl
    obtain ⟨h1, h2⟩:= eY119 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [eY11]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, eY21 (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, eY21 (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M: ℕ} {ps0: NPs} {lns: NPs} {a: W}
    (hM_p: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub: ∀ p ∈ lns, p.1 &&& M = p.1)
    (ha: WWF M ps0 lns a) :
    let spm:= 2 ^ ps0.length - 1
    let lo:= spm ^^^ a.lo
    let hi:= spm ^^^ a.hi
    WWF M ps0 lns ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩:= by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub:= congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ ps0.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, eY8, eY9]
    by_cases hr: r < ps0.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit ps0[r].1 <;> cases a.tt.testBit ps0[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:= ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem: lns.getD l (0, 0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [eY33 (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:= ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem: lns.getD l (0, 0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [eY33 (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma eY74 {M: ℕ} {ps0: NPs} {lns: NPs} {a b: W}
    (ha: WWF M ps0 lns a) (hb: WWF M ps0 lns b) (isOr: Bool) :
    ∀ l < lns.length,
      let za:= if isOr then a.a &&& b.a else a.a ||| b.a
      let zb:= if isOr then a.b ||| b.b else a.b &&& b.b
      let zc:= za ||| zb
      laneV (a.c &&& b.c) l ≤ laneV zc l:= by
  intro l hl
  have h1:= (ha.ha.2 l hl).1; have h2:= (ha.hb.2 l hl).1
  have h3:= (hb.ha.2 l hl).1; have h4:= (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, eY22, eY37]
  · exact eY94 h1 h2 h3 h4
  · exact eY98 h1 h2 h3 h4

lemma bopM_sep (M p q a b z: ℕ) (hz: z ∈ bM M a b)
    (hd: z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:= by
  simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q: ℕ) (hp: M.testBit p = true) (hq: M.testBit q = true)
    (a z: ℕ) (hz: z ∈ uM M a) (hd: z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q:= by
  simp only [uM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma eY93 (M p q a b z: ℕ) (hz: z ∈ bM M a b)
    (hd: z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false):= by
  simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma eY148 (M p q a b z: ℕ) (hz: z ∈ bM M a b)
    (hd: z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true):= by
  simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma eY26 {M tg0: ℕ} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    {zs: Ns} {ws: Ws} (hwf: ∀ w ∈ ws, WWF M ps0 lns w)
    (h: lTr (bM M) (uM M) tg0 zs (ws.map W.tt).toFinset) :
    ncW true ws = 2 ^ ps0.length - 1:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [eY47, Nat.testBit_two_pow_sub_one]
  by_cases hr: r < ps0.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:= hp _ (List.getElem_mem hr)
    have hgd: tg0.testBit ps0[r].1 ≠ tg0.testBit ps0[r].2:= by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩:= eY57 (fun w => w.testBit ps0[r].1 ≠ w.testBit ps0[r].2)
      hgd (bopM_sep M ps0[r].1 ps0[r].2) (uopM_sep M ps0[r].1 ps0[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [eY28 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1: ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:= List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [eY28 (hwf w hw)] at hwr; simp [hr] at hwr

lemma eY27 {M tg0: ℕ} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    {k: ℕ} {zs: Ns} {ws: Ws} (hnd: (ws.map W.tt).Nodup)
    (hwf: ∀ w ∈ ws, WWF M ps0 lns w)
    (h: lTr (bM M) (uM M) tg0 zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k) (hc: ws.length = k + 1) :
    ncW false ws = 2 ^ ps0.length - 1:= by
  have hcard_le:= eY17 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq: zs.length = k:= by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [eY47, Nat.testBit_two_pow_sub_one]
  by_cases hr: r < ps0.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:= hp _ (List.getElem_mem hr)
    have hgd: tg0.testBit ps0[r].1 = true ∧ tg0.testBit ps0[r].2 = false:= ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩:= eY36 (fun w => w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false)
      hgd (eY93 M ps0[r].1 ps0[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [eY24 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1: ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:= List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [eY24 (hwf w hw)] at hwr; simp [hr] at hwr

theorem eY52 {M tg0: ℕ} {ps0: NPs}
    (hp: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false) :
    ∀ (zs: Ns) (s: Nf), lTr (bM M) (uM M) tg0 zs s → s.card = zs.length →
    ∃ R S: Nf, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr: r < ps0.length),
        (∃ w ∈ R, w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false) ∨
        (∃ w ∈ S, w.testBit ps0[r].1 = false ∧ w.testBit ps0[r].2 = true):= by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {tg0} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:= eY17 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs': s = insert a (insert b rest):= by rw [hs]; ext x; simp
      by_cases hreuse: a ∈ rest ∨ b ∈ rest
      · have hrc: rest.card ≥ zs.length:= by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have:= Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have:= Finset.card_insert_le a rest; omega
        have ht_eq: (insert z rest).card = zs.length + 1:= by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr:= hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩:= eY36 (fun w => w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (eY93 M ps0[r].1 ps0[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases eY93 M ps0[r].1 ps0[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩:= hreuse
        have hsc: s.card = rest.card + 2:= by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq: (insert z rest).card = zs.length:= by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩:= ih (insert z rest) htl ht_eq
        have hsubR: R'.erase z ⊆ rest:= fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS: S'.erase z ⊆ rest:= fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR: z ∈ R'
        · have hzS: z ∉ S':= Finset.disjoint_left.mp hdisj hzR
          have hSrest: S' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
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
            · by_cases hwz: w = z
              · subst hwz
                rcases eY93 M ps0[r].1 ps0[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS: z ∈ S'
          · have hRrest: R' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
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
              · by_cases hwz: w = z
                · subst hwz
                  rcases eY148 M ps0[r].1 ps0[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest: R' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest: S' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs': s = insert a rest:= by rw [hs]; ext x; simp
      have ha_nr: a ∉ rest:= by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc: s.card = rest.card + 1:= by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq: (insert z rest).card = zs.length + 1:= by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq: z = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr:= hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩:= eY36 (fun w => w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (eY93 M ps0[r].1 ps0[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1: a.testBit ps0[r].1 <;> cases ha2: a.testBit ps0[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma eY56 {M: ℕ} {ps0: NPs} {lns: NPs}
    (rest: Ws) (hwf: ∀ w ∈ rest, WWF M ps0 lns w)
    (R S: Nf) (r0 sA: ℕ)
    (hR: R ⊆ (rest.map W.tt).toFinset) (hS: S ⊆ (rest.map W.tt).toFinset)
    (hcov: ∀ r (hr: r < ps0.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
      (∃ u ∈ S, u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true))
    (hhi: ∀ r, ps0.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncW true rest)) (2 ^ ps0.length - 1) = true:= by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, eY47, Nat.testBit_two_pow_sub_one]
  by_cases hr: r < ps0.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [eY28 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [eY28 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩:= hhi r (Nat.le_of_not_lt hr)
    have h3: rest.any (fun w => (wsep true w).testBit r) = false:= by
      cases hq: rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩:= List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [eY28 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma eY60 {M: ℕ} {ps0: NPs} {lns: NPs} :
    ∀ (ws: Ws), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ps0 lns w) →
    ∀ (R S: Nf) (r0 sA: ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr: r < ps0.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
        (∃ u ∈ S, u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true)) →
      (∀ r, ps0.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      dPG (2 ^ ps0.length - 1) ws r0 sA = true:= by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0: R = ∅:= Finset.subset_empty.mp (by simpa using hR)
    have hS0: S = ∅:= Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ ps0.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr: r < ps0.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩:= hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd': w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup:= List.nodup_cons.mp hnd
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest, WWF M ps0 lns x:= fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncW true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (dPG (2 ^ ps0.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ps0.length - 1)))
          (Bool.rec false (dPG (2 ^ ps0.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ps0.length - 1))))
          (Bool.rec false (dPG (2 ^ ps0.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ps0.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (dPG (2 ^ ps0.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ps0.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ ps0.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone: Nat.beq (Nat.lor r0 sA) (2 ^ ps0.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er: ∀ (A: Nf), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset:= by
        intro A hA u hu
        have hu':= Finset.mem_erase.mp hu
        have hm:= List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1: ∀ r, ps0.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false:= by
        intro r hr; have ⟨h1, h2⟩:= hhi r hr
        have hlt: ¬ r < ps0.length:= by omega
        rw [lor_eq, Nat.testBit_lor, eY24 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1: ∀ r, ps0.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false:= by
        intro r hr; have ⟨h1, h2⟩:= hhi r hr
        have hlt: ¬ r < ps0.length:= by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, eY31 hwf_w]; simp [h1, h2, hlt]
      have hcov_R: w.tt ∉ S → ∀ r (hr: r < ps0.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
          (∃ u ∈ S, u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw: u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, eY24 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S: w.tt ∉ R → ∀ r (hr: r < ps0.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw: u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, eY31 hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1: Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r: Nat.lor r0 w.s0 = r0:= Nat.beq_eq.mp hr1
        have hcov': ∀ r (hr: r < ps0.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw: u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, eY24 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw: u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, eY31 hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf:= eY56 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1: Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s: Nat.lor sA (Nat.land w.hi w.s1) = sA:= Nat.beq_eq.mp hs1
          have hcov': ∀ r (hr: r < ps0.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw: u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, eY24 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw: u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, eY31 hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf:= eY56 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS: w.tt ∈ S
          · right
            have hwR: w.tt ∉ R:= Finset.disjoint_right.mp hdisj hwS
            have hRrest: R ⊆ (rest.map W.tt).toFinset:= fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf:= eY56 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest: S ⊆ (rest.map W.tt).toFinset:= fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf:= eY56 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma eY53 {M tg0: ℕ} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    {k: ℕ} {zs: Ns} {ws: Ws} (hnd: (ws.map W.tt).Nodup)
    (hwf: ∀ w ∈ ws, WWF M ps0 lns w)
    (h: lTr (bM M) (uM M) tg0 zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k) (hc: ws.length = k) :
    disjPair (2 ^ ps0.length - 1) ws = true:= by
  unfold disjPair; rw [brec]
  by_cases h0: Nat.beq (ncW false ws) (2 ^ ps0.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le:= eY17 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight: zs.length + 1 = k
    · exfalso
      have hcut0:= eY27 hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq: zs.length = k:= by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩:=
        eY52 hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact eY60 ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma eY50 {M tg0: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup)
    (h: lTr (bM M) (uM M) tg0 zs (ws.map W.tt).toFinset) (hle: zs.length ≤ 1) :
    reach1W tg0 (M ^^^ tg0) ws = true:= by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩:= eY23 hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0: zs = []:= List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {tg0} at htl
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0: rest = ∅:= by
      have hc:= congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg: z = tg0:= Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs': (ws.map W.tt).toFinset = {a, b}:= by simpa using hs
      have hlen: ws.length = 2:= by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs: ({x.tt, y.tt}: Nf) = {a, b}:= by simpa using hs'
        have hxy: (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):= by
          have hx: x.tt ∈ ({a, b}: Nf):= hxy_fs ▸ by simp
          have hy: y.tt ∈ ({a, b}: Nf):= hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne: x.tt ≠ y.tt:= by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs': (ws.map W.tt).toFinset = {a}:= by simpa using hs
      obtain ⟨x, rfl, hx⟩:= eY23 hnd hs'
      simp only [uM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae: a = M ^^^ z:= by
        have:= congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma eY88 {M tg0: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup) (hsub: ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0: tg0 ≠ 0) (ht1: tg0 ≠ M)
    (h: lTr (bM M) (uM M) tg0 zs (ws.map W.tt).toFinset) (hle: zs.length ≤ 2) :
    reach2W M tg0 (M ^^^ tg0) ws = true:= by
  have hcomp_and_or: ∀ a: ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M:= by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:= congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:= congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1: zs.length ≤ 1
  · have hr1:= eY50 hnd h h1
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
  · have hlen2: zs.length = 2:= by omega
    have hcard_ws:= eY17 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {tg0} at htl
      have hzr2: z2 ∉ rest2:= fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20: rest2 = ∅:= by
        have hc:= congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g: z2 = tg0:= Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1': insert z1 rest1 = A2:= by simpa using hs1
      have hzr1: z1 ∉ rest1:= fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne: ws ≠ []:= by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp): a ∈ (∅: Nf)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs: ({x.tt}: Nf) = A1 ∪ rest1:= by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha: a ∈ ({x.tt}: Nf):= hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb: b ∈ ({x.tt}: Nf):= hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa: x.tt = a:= by
            have ha: a ∈ ({x.tt}: Nf):= hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq: z1 = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub: rest1 ⊆ {a}:= by
            intro u hu; have: u ∈ ({x.tt}: Nf):= hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2: ({u, v}: Nf) ⊆ {z1, a}:= hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu: u = z1 ∨ u = a:= by simpa using hsub2 (by simp)
            have hv: v = z1 ∨ v = a:= by simpa using hsub2 (by simp)
            have huv_pair: (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):= by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza:= hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq: z1 = u:= Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq: tg0 = M ^^^ z1:= by
              have:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt: x.tt = tg0:= by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy: x.tt ≠ y.tt:= by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs: ({x.tt, y.tt}: Nf) = A1 ∪ rest1:= by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy: ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:= fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy: (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):= by
            have ha:= hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb:= hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op: z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:= by
            simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv: z1 = u ∨ z1 = v:= by
              have: z1 ∈ ({u, v}: Nf):= hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother: ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):= by
              rcases hz1_uv with rfl | rfl
              · have hv: v ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: v ∈ ({z1, v}: Nf)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu: u ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: u ∈ ({u, z1}: Nf)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:= hother
            simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz: tg0 = z1 &&& w ∨ tg0 = z1 ||| w:= by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb: ∀ p q: ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:= fun p q => by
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
          · have hu_eq: z1 = u:= Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq: z1 = M ^^^ tg0:= by
              have h1:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have:= congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy: a = x.tt ∨ a = y.tt:= hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq: z1 = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv: z1 = u ∨ z1 = v:= by
              have: z1 ∈ ({u, v}: Nf):= hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother: ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):= by
              rcases hz1_uv with rfl | rfl
              · have hv: v ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: v ∈ ({z1, v}: Nf)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu: u ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: u ∈ ({u, z1}: Nf)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:= hother
            simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz: tg0 = z1 &&& w ∨ tg0 = z1 ||| w:= by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza:= hcomp_and_or x.tt (hsub x (by simp))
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
              have hza:= hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq: z1 = u:= Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq: tg0 = M ^^^ z1:= by
              have h1:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat: a = tg0:= by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3: x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:= by
          have h1:= List.nodup_cons.mp hnd
          have h2:= List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs: ({x.tt, y.tt, w.tt}: Nf) = A1 ∪ rest1:= by simpa using hs0
        have hcard3: (A1 ∪ rest1).card = 3:= by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard: rest1.card = 1:= by
              have hc2: (insert z1 rest1).card = 2:= by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩:= Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair: (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):= by
              have h1: u ∈ ({z1, c}: Nf):= hs1' ▸ by simp
              have h2: v ∈ ({z1, c}: Nf):= hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc: ({a, b, c}: Nf) = {x.tt, y.tt, w.tt}:= by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc: a ≠ c:= by
              intro he; subst he
              have: ({a, b}: Nf) ∪ {a} = {a, b}:= by ext q; simp
              rw [this] at hcard3; have:= Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc: b ≠ c:= by
              intro he; subst he
              have: ({a, b}: Nf) ∪ {b} = {a, b}:= by ext q; simp
              rw [this] at hcard3; have:= Finset.card_insert_le a {b}; simp at this; omega
            have hperm3: (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):= by
              have ha: a ∈ ({x.tt, y.tt, w.tt}: Nf):= habc ▸ by simp
              have hb: b ∈ ({x.tt, y.tt, w.tt}: Nf):= habc ▸ by simp
              have hc': c ∈ ({x.tt, y.tt, w.tt}: Nf):= habc ▸ by simp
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
            simp only [bM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz: tg0 = z1 &&& c ∨ tg0 = z1 ||| c:= by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3: ∀ p q r: ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:= fun p q r => by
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
          · exfalso
            have hc1: (insert z1 rest1).card = 1:= by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0: rest1.card = 0:= by omega
            have hu:= Finset.card_union_le ({a, b}: Nf) rest1
            have h2:= Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard: rest1.card ≤ 1:= by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2: (insert z1 rest1).card = 2:= by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1: (insert z1 rest1).card = 1:= by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu:= Finset.card_union_le ({a}: Nf) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws: Ws) (l: ℕ): ℕ:= (ws.map fun w => laneV w.c l).sum

lemma eY67 {M: ℕ} {ps0: NPs} {lns: NPs}
    {ws: Ws} (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws, WWF M ps0 lns w)
    {l: ℕ} (hl: l < lns.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lns.getD l (0, 0)).1 t = true)).card:= by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd':= List.nodup_cons.mp hnd
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest, WWF M ps0 lns x:= fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht:= ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩:= (eY15 hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm: w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lns.getD l (0, 0)).1 t = true):=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf: isFlatOn (lns.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0: laneV w.c l = 0:= by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn: ℕ → Nf) (lns: NPs) (k pz: ℕ) (ws: Ws): Prop:=
  pz < 64 ^ lns.length ∧
  ∀ l < lns.length,
    let M_l:= (lns.getD l (0, 0)).1
    let lb_l:= (lns.getD l (0, 0)).2
    laneV pz l ≤ 62 ∧
    ∃ u: ℕ, ∃ av: Nf,
      reachAv (bM M_l) (uM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, avl M_l av (w.tt &&& M_l)) ∧
      laneV pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma eY35 {M tg0: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (lOk0: ∀ p ∈ lns, p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bM p.1) (uM p.1) (tg0 &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws, WWF M ps0 lns w)
    (hinv: LaneInv avM_fn lns k pz ws)
    (htr: lTr (bM M) (uM M) tg0 zs (ws.map W.tt).toFinset) (hle: zs.length ≤ k) :
    pz &&& pkG lns.length = pkG lns.length:= by
  rw [eY13 lns.length pz hinv.1]
  intro l hl
  have hmem: lns.getD l (0, 0) ∈ lns:= by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩:= lOk0 _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:= hinv.2 l hl
  have hav_fs: ∀ t ∈ (ws.map W.tt).toFinset, avl (lns.getD l (0, 0)).1 av (t &&& (lns.getD l (0, 0)).1):= by
    intro t ht; obtain ⟨w, hw, rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩:= eY30 hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all:= eY78 hr_av hb_m
  have hge_lb: (lns.getD l (0, 0)).2 ≤ u + m:= by
    by_contra hlt
    exact hno (eY62 hb_all (by omega))
  have hfc:= eY67 hnd hwf hl
  omega

lemma eY70 {cell spm gd0: ℕ} {d: Bool} {mN sz ls pz: ℕ} {ws pre: Ws} {a b: W} :
    ∀ (l1 acc: Ws) (accCut: ℕ) (post: Ws) (c: St),
      (c ∈ kidsBOne cell spm gd0 d mN sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncW d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell spm gd0 d mN sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncW d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell spm gd0 d mN sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:= by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, eY54, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, eY19, lor_eq, Nat.or_assoc] using hc

lemma eY69 {cell spm gd0: ℕ} {d: Bool} {mN sz ls pz: ℕ} {ws: Ws} {a b: W} :
    ∀ (l0 acc: Ws) (accCut: ℕ) (l1 post: Ws) (c: St),
      (c ∈ kidsBOne cell spm gd0 d mN sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncW d l0)) (ncW d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell spm gd0 d mN sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncW d l0)) (ncW d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell spm gd0 d mN sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:= by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, eY54, lor_eq, Nat.or_zero] at hc ⊢
    left; exact eY70 l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, eY19, lor_eq, Nat.or_assoc] using hc

lemma eY111 {cell spm gd0: ℕ} {d: Bool} {mN sz ls pz: ℕ} {ws: Ws} {a: W} :
    ∀ (l0 acc: Ws) (accCut: ℕ) (post: Ws) (c: St),
      c ∈ kidsUOne cell spm gd0 d mN sz ls pz ws a (Nat.lor accCut (ncW d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell spm gd0 d mN sz ls pz ws (l0 ++ (a :: post)) acc accCut:= by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, eY54, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, eY19, lor_eq, Nat.or_assoc] using hc

lemma eY75 {l1 l2: Ws} (hp: l1.Perm l2) (l: ℕ): sumLaneC l1 l = sumLaneC l2 l:=
  (hp.map _).sum_eq

lemma eY59 {M: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    {k pz: ℕ} {ws r: Ws} {a b nw: W} (isOr: Bool)
    (hwf_a: WWF M ps0 lns a) (hwf_b: WWF M ps0 lns b)
    (hnw_tt: nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c: nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop: nw.tt ∈ bM M a.tt b.tt)
    (hperm: ws.Perm (a :: b :: r))
    (hinv: LaneInv avM_fn lns (k + 1) pz ws)
    (hge32: ∀ l < lns.length, 32 ≤ laneV pz l)
    (keepA keepB: Bool) :
    let pz0:= (pz + (a.c &&& b.c)) - nw.c
    let pz':= match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws:= match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lns k pz' cws ∧
    (pz0 < 64 ^ lns.length ∧ ∀ l < lns.length, laneV pz0 l ≤ 62 ∧
      laneV pz0 l + laneV nw.c l = laneV pz l + laneV (a.c &&& b.c) l):= by
  have hac_bl:= eY15 hwf_a
  have hbc_bl:= eY15 hwf_b
  have habc_lt: a.c &&& b.c < 64 ^ lns.length:= eY14 hac_bl.1
  have hzc_lt: nw.c < 64 ^ lns.length:= by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact eY20 (eY20 hwf_a.ha.1 hwf_b.ha.1) (eY14 hwf_a.hb.1)
    · exact eY20 (eY14 hwf_a.ha.1) (eY20 hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1: ∀ l < lns.length, laneV nw.c l ≤ 1:= by
    intro l hl; rw [hnw_c]
    have h1:= (hwf_a.ha.2 l hl).1; have h2:= (hwf_a.hb.2 l hl).1
    have h3:= (hwf_b.ha.2 l hl).1; have h4:= (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, eY22, eY37]
    · exact eY113 h1 h2 h3 h4
    · exact eY120 h1 h2 h3 h4
  have habc_le1: ∀ l < lns.length, laneV (a.c &&& b.c) l ≤ 1:= by
    intro l hl; rw [eY22]
    have h1:= (hac_bl.2 l hl).1; have h2:= (hbc_bl.2 l hl).1
    exact (eY109 h1 h2).1
  have hadd:= eY39 lns.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have:= (hinv.2 l hl).1; have:= habc_le1 l hl; omega)
  have hsub0:= eY3 lns.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have:= hge32 l hl; have:= hzc_le1 l hl; omega)
  have hcl:= eY74 hwf_a hwf_b isOr
  have hpz0_props: ∀ l < lns.length, laneV ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneV ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneV ((pz + (a.c &&& b.c)) - nw.c) l + laneV nw.c l = laneV pz l + laneV (a.c &&& b.c) l:= by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62:= (hinv.2 l hl).1
    have h32:= hge32 l hl
    have hcz:= hzc_le1 l hl
    have hle_cz: laneV (a.c &&& b.c) l ≤ laneV nw.c l:= by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane: ∀ l (hl: l < lns.length),
      let M_l:= (lns.getD l (0, 0)).1
      let lb_l:= (lns.getD l (0, 0)).2
      ∃ u': ℕ, ∃ av': Nf,
        reachAv (bM M_l) (uM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), avl M_l av' (w.tt &&& M_l)) ∧
        laneV ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:= by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:= hinv.2 l hl
    have ha_in: a ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hb_in: b ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hr_in: ∀ x ∈ r, x ∈ ws:= fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws: sumLaneC ws l = laneV a.c l + laneV b.c l + sumLaneC r l:= by
      rw [eY75 hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr: sumLaneC (nw :: r) l = laneV nw.c l + sumLaneC r l:= by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩:= hpz0_props l hl
    have hca1:= (hac_bl.2 l hl).1; have hcb1:= (hbc_bl.2 l hl).1
    by_cases hboth0: laneV a.c l = 0 ∧ laneV b.c l = 0
    · rcases eY42 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, eY43 hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0: laneV (a.c &&& b.c) l = 0:= by rw [eY22, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lns.getD l (0, 0)).1) av, eY49 hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0: laneV (a.c &&& b.c) l = 0:= by rw [eY22, hboth0.1, hboth0.2]; rfl
          omega
    · have hone: laneV a.c l = 1 ∨ laneV b.c l = 1:= by omega
      have hz_in: avl (lns.getD l (0, 0)).1 av (nw.tt &&& (lns.getD l (0, 0)).1):= by
        rcases hone with hca | hcb
        · rcases (eY10 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [eY7, h0]; left; simp
            · rw [eY11, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [eY7, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [eY11, h1, Nat.or_comm, eY21 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (eY10 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [eY7, h0]; left; simp
            · rw [eY11, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [eY7, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [eY11, h1, eY21 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel:= (eY114 hca1 hcb1).2 hone
        rw [eY22] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:= hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb:= eY3 lns.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have:= (hpz0_props l hl).2.1; have:= (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1; have hcb:= (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc: sumLaneC (nw :: b :: r) l = laneV b.c l + sumLaneC (nw :: r) l:= by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:= eY3 lns.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1; have hca:= (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc: sumLaneC (nw :: a :: r) l = laneV a.c l + sumLaneC (nw :: r) l:= by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:= eY3 lns.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; omega)
    have hsab:= eY3 lns.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; have:= (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1
    have hca:= (hac_bl.2 l hl).1; have hcb:= (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc: sumLaneC (nw :: a :: b :: r) l = laneV a.c l + laneV b.c l + sumLaneC (nw :: r) l:= by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma eY72 {M: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (hL_sub: ∀ p ∈ lns, p.1 &&& M = p.1)
    {k pz: ℕ} {ws r: Ws} {a nw: W}
    (hwf_a: WWF M ps0 lns a)
    (hnw_tt: nw.tt = M ^^^ a.tt) (hnw_c: nw.c = a.c)
    (hz_uop: nw.tt ∈ uM M a.tt)
    (hperm: ws.Perm (a :: r))
    (hinv: LaneInv avM_fn lns (k + 1) pz ws)
    (hge32: ∀ l < lns.length, 32 ≤ laneV pz l)
    (keepA: Bool) :
    let pz0:= pz - a.c
    let pz':= if keepA then pz0 - a.c else pz0
    let cws:= if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lns k pz' cws ∧
    (pz0 < 64 ^ lns.length ∧ ∀ l < lns.length, laneV pz0 l ≤ 62 ∧ laneV pz0 l = laneV pz l - laneV a.c l):= by
  have hac_bl:= eY15 hwf_a
  have hsub0:= eY3 lns.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have:= hge32 l hl; have:= (hac_bl.2 l hl).1; omega)
  have hstep_lane: ∀ l (hl: l < lns.length),
      let M_l:= (lns.getD l (0, 0)).1
      let lb_l:= (lns.getD l (0, 0)).2
      ∃ u': ℕ, ∃ av': Nf,
        reachAv (bM M_l) (uM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), avl M_l av' (w.tt &&& M_l)) ∧
        laneV (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:= by
    intro l hl
    have hmem: lns.getD l (0, 0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:= hinv.2 l hl
    have ha_in: a ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hr_in: ∀ x ∈ r, x ∈ ws:= fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws: sumLaneC ws l = laneV a.c l + sumLaneC r l:= by
      rw [eY75 hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr: sumLaneC (nw :: r) l = laneV a.c l + sumLaneC r l:= by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1:= (hac_bl.2 l hl).1; have h32:= hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0: laneV a.c l = 0
    · rcases eY41 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, eY43 hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lns.getD l (0, 0)).1) av, eY48 hr_av ha' hz', ?_, by omega⟩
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
    · have hca1': laneV a.c l = 1:= by omega
      have hz_in: avl (lns.getD l (0, 0)).1 av (nw.tt &&& (lns.getD l (0, 0)).1):= by
        rw [hnw_tt, eY33 (hL_sub _ hmem)]
        rcases (eY10 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have:= (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:= hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have:= (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa:= eY3 lns.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have:= hge32 l hl; have:= (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:= hstep_lane l hl
    have h62:= (hinv.2 l hl).1; have h32:= hge32 l hl; have hca:= (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc: sumLaneC (nw :: a :: r) l = laneV a.c l + sumLaneC (nw :: r) l:= by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma eY110 {M tg0: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    (lOk0: ∀ p ∈ lns, p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bM p.1) (uM p.1) (tg0 &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws, WWF M ps0 lns w)
    (hinv: LaneInv avM_fn lns (k + 3) pz ws)
    (hpor: lPr (bM M) (uM M) tg0 ls zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k + 3) (hng: ws.map W.tt ≠ [tg0]) :
    ∃ c ∈ kidsL M (2 ^ ps0.length - 1) (pkG lns.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ps0 lns w) ∧
        LaneInv avM_fn lns (k + 2) c.pz c.ws ∧
        lPr (bM M) (uM M) tg0 c.ls zs' (c.ws.map W.tt).toFinset:= by
  have htr:= eY12 hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩:= eY23 hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr:= eY12 htl_por
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle': zs'.length ≤ k + 2:= by simp only [List.length_cons] at hle; omega
    have htr_card:= eY17 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32: ∀ l < lns.length, 32 ≤ laneV pz l:=
      (eY13 lns.length pz hinv.1).mp (eY35 lOk0 hnd hwf hinv htr hle)
    let spm:= 2 ^ ps0.length - 1
    let gd:= pkG lns.length
    have hmem_chk: ∀ (chkT chkS: Bool) (cls cpz: ℕ) (cws: Ws),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ps0 lns w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk spm chkT chkS cls cpz cws:= by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd:= eY53 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, spm]
      · have h0:= eY27 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, spm]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem: a_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem: b_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩:= List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩:= List.mem_map.mp hb_mem
      have hwab: wa ≠ wb:= fun he => hab_tt (congrArg W.tt he)
      have go: ∀ {d: Bool} {a b: W} {l0 l1 post: Ws},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt}: Nf) ∪ rest →
          z ∈ bM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws: Ws, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ps0 lns w) →
            (cws.map W.tt).toFinset = insert z rest → ncW d cws = spm) →
          ∃ c ∈ kidsBOuter M spm gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ps0 lns w) ∧
              LaneInv avM_fn lns (k + 2) c.pz c.ws ∧
              lPr (bM M) (uM M) tg0 c.ls zs' (c.ws.map W.tt).toFinset:= by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r:= l0 ++ l1 ++ post
        have hperm: ws.Perm (a :: b :: r):= by
          rw [hws]
          have p1: (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))):= List.perm_middle
          have p2: (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)):= by
            simpa [List.append_assoc] using (List.perm_middle (l₁:= l0 ++ l1) (a:= b) (l₂:= post))
          exact p1.trans (p2.cons a)
        have hnd_abr: ((a :: b :: r).map W.tt).Nodup:= (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr: a.tt ∉ r.map W.tt:= fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr: b.tt ∉ r.map W.tt:= (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd: (r.map W.tt).Nodup:= (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab': a.tt ≠ b.tt:= fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len: ws.length = r.length + 2:= by simpa using hperm.length_eq
        have hwf_a: WWF M ps0 lns a:= hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b: WWF M ps0 lns b:= hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r: ∀ w ∈ r, WWF M ps0 lns w:= fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props:= Finset.mem_filter.mp hz'
        have hfr: isFreshW M z ws = true:=
          eY79 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b: porOk ls a.tt b.tt z = true:= porOk_of ls a.tt b.tt z hpor_ab
        have hz_op: ∃ isOr: Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt:= by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩:= hz_op
        let zlo:= if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi:= if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1:= zlo ^^^ zhi
        let zs0:= zlo &&& zs1
        let za:= if isOr then a.a &&& b.a else a.a ||| b.a
        let zb:= if isOr then a.b ||| b.b else a.b &&& b.b
        let zc:= za ||| zb
        let nw: W:= ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw: WWF M ps0 lns nw:= by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne: ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt:= by
          intro v
          have hbase: (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):= by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he: v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt}: Nf) ∪ rest:= by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1: v ≠ a.tt:= fun h => ha_nr (h ▸ hv)
            have h2: v ≠ b.tt:= fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA: Bool:= decide (a.tt ∈ rest)
        let keepB: Bool:= decide (b.tt ∈ rest)
        let pz0:= (pz + (a.c &&& b.c)) - nw.c
        have hli:= eY59 (nw:= nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv:= hli.1
        have hpz0_lt:= hli.2.1
        have h_cws_def: ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M ps0 lns w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3:= by
          have hz_nr: z ∉ r.map W.tt:= fun hm => hzr (henne z |>.mp hm).1
          have hz_na: z ≠ a.tt:= fun he => hout (hset ▸ by simp [he])
          have hz_nb: z ≠ b.tt:= fun he => hout (hset ▸ by simp [he])
          cases hka: keepA <;> cases hkb: keepB
          · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
            have hb': b.tt ∉ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: r).map W.tt).Nodup:= List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c: ((nw :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c: (nw :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
            have hb': b.tt ∈ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c: ((nw :: b :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2: v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c: (nw :: b :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
            have hb': b.tt ∉ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: a :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c: ((nw :: a :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1: v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c: (nw :: a :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
            have hb': b.tt ∈ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: a :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c: ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1: v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2: v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c: (nw :: a :: b :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩:= h_cws_def
        have hstep_inv': LaneInv avM_fn lns (k + 2) cpz cws:= by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd: cpz &&& gd = gd:= eY35 lOk0 hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd: pz0 &&& gd = gd:= by
          rw [eY13 lns.length pz0 hpz0_lt]
          intro l hl
          have h32c:= (eY13 lns.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le: laneV cpz l ≤ laneV pz0 l:= by
            rw [hcpz_eq]
            have hac_bl:= eY15 hwf_a; have hbc_bl:= eY15 hwf_b
            have h31: ∀ j < lns.length, 31 ≤ laneV pz0 j:= by
              intro j hj
              have hq: laneV pz0 j + laneV nw.c j = laneV pz j + laneV (a.c &&& b.c) j:= (hli.2.2 j hj).2
              have:= hge32 j hj
              have:= (eY15 hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(eY3 lns.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have:= h31 j hj; have:= (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(eY3 lns.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:= h31 j hj; have:= (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa:= eY3 lns.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:= h31 j hj; have:= (hac_bl.2 j hj).1; omega)
              have hsab:= eY3 lns.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have:= h31 j hj; have:= (hac_bl.2 j hj).1; have:= (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut: ncW d cws = spm:= hcut_c cws hnc hwfc hfc
        have hbase_cut: Nat.lor (Nat.lor (Nat.lor 0 (ncW d l0)) (ncW d l1)) (ncW d post) = ncW d r:= by
          simp [r, eY90, Nat.or_assoc]
        have hbin: ⟨z, cpz, cws⟩ ∈ kidsBOne M spm gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncW d l0)) (ncW d l1)) r post isOr:= by
          unfold kidsBOne
          have hpor': porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true:= by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0': Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true:= by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr': isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true:= by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0: Nat.beq (Nat.land pz0 gd) gd = true:= Nat.beq_eq.mpr hpz0_gd
          have hbase_eq: Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncW d l0)) (ncW d l1)) (ncW d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncW d r:= by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq: (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩: W) = nw:= by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if: (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:= by
            cases isOr <;> simp [hz_eq]
          have hpz0_if: Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:= by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if: Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncW d l0)) (ncW d l1)) (ncW d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncW d r:= by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka: keepA <;> cases hkb: keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b: Nat.ble (Nat.sub ws.length 1) (k + 3) = true:= Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b: Nat.beq (wsep d nw ||| ncW d r) spm = true:= by simpa [Nat.beq_eq, eY19] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            have hcut_b: Nat.beq (Nat.lor (wsep d nw ||| ncW d r) (wsep d b)) spm = true:= by
              rw [Nat.beq_eq, lor_eq, ← hcut, eY19, eY19]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncW d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            have hcut_b: Nat.beq (Nat.lor (wsep d nw ||| ncW d r) (wsep d a)) spm = true:= by
              rw [Nat.beq_eq, lor_eq, ← hcut, eY19, eY19]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncW d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b: Nat.ble (Nat.succ ws.length) (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out: ⟨z, cpz, cws⟩ ∈ kidsBOuter M spm gd d (k + 3) ws.length ls pz ws ws [] 0:= by
          have htmp: ⟨z, cpz, cws⟩ ∈ kidsBOuter M spm gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0:= by
            apply eY69 l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq: rOfW (l0.reverse ++ []) l1.reverse post = r:= by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t: ws.length = k + 4:= Nat.beq_eq.mp htight
        have hcut_child: ∀ (cws: Ws), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ps0 lns w) →
            (cws.map W.tt).toFinset = insert z rest → ncW false cws = spm:= by
          intro cws hnc hwfc hfc
          have hwr: ws.length ≤ rest.card + 2:= by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1:= Finset.card_union_le ({wa.tt, wb.tt}: Nf) rest
            have h2:= Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen: cws.length = k + 3:= by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact eY27 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair: ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:= by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:= eY121 hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (eY108 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0:= eY27 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair: ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:= by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:= eY121 hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩:= go hws hs hz hpor_pair (fun _ _ hwfc hfc => eY26 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩:= go hws (by rw [hs, Finset.pair_comm]) (eY108 M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => eY26 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem: a_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩:= List.mem_map.mp ha_mem
      have hz_props:= Finset.mem_filter.mp hz
      have hzeq: z = M ^^^ a.tt:= Finset.mem_singleton.mp hz_props.1
      have hws_le: ws.length ≤ k + 3:= by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have:= Finset.card_union_le ({a.tt}: Nf) rest; rw [Finset.card_singleton] at this; omega
      have hfr: isFreshW M z ws = true:=
        eY79 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u: porOk1 ls a.tt z = true:= eY144 ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩:= List.append_of_mem ha_in
      let r:= l0 ++ post
      have hperm: ws.Perm (a :: r):= by rw [hws]; exact List.perm_middle
      have hnd_ar: ((a :: r).map W.tt).Nodup:= (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr: a.tt ∉ r.map W.tt:= (List.nodup_cons.mp hnd_ar).1
      have hr_nd: (r.map W.tt).Nodup:= (List.nodup_cons.mp hnd_ar).2
      have hr_len: ws.length = r.length + 1:= by simpa using hperm.length_eq
      have hwf_a: WWF M ps0 lns a:= hwf a ha_in
      have hwf_r: ∀ w ∈ r, WWF M ps0 lns w:= fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw: W:= ⟨z, spm ^^^ a.lo, spm ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw: WWF M ps0 lns nw:= by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (lOk0 p h).1) hwf_a
      have henne: ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt:= by
        intro v
        have hbase: (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:= by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he: v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}: Nf) ∪ rest:= by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne: v ≠ a.tt:= fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA: Bool:= decide (a.tt ∈ rest)
      have hli:= eY72 (nw:= nw) (fun p h => (lOk0 p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv:= hli.1
      have hpz0_lt:= hli.2.1
      have hz_nr: z ∉ r.map W.tt:= fun hm => hzr (henne z |>.mp hm).1
      have hz_na: z ≠ a.tt:= fun he => hout (hs ▸ by simp [he])
      let cws:= if keepA then nw :: a :: r else nw :: r
      let cpz:= if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c: (cws.map W.tt).Nodup:= by
        cases hka: keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc: ∀ w ∈ cws, WWF M ps0 lns w:= by
        cases hka: keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc: (cws.map W.tt).toFinset = insert z rest:= by
        cases hka: keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1: v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c: cws.length ≤ k + 3:= by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd: cpz &&& gd = gd:= eY35 lOk0 hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd: (pz - a.c) &&& gd = gd:= by
        rw [eY13 lns.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c:= (eY13 lns.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka: keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl:= eY15 hwf_a
          have hsa:= eY3 lns.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have:= hge32 j hj; have:= (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut: ncW true cws = spm:= eY26 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut: Nat.lor (Nat.lor 0 (ncW true l0)) (ncW true post) = ncW true r:= by
        simp [r, eY90]
      have hun: ⟨z, cpz, cws⟩ ∈ kidsUOne M spm gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncW true l0)) r post:= by
        unfold kidsUOne
        have hpor': porOk1 ls a.tt (Nat.xor M a.tt) = true:= by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0': Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true:= Nat.beq_eq.mpr hpz0_gd
        have hfr': isFreshW M (Nat.xor M a.tt) ws = true:= by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq: (⟨Nat.xor M a.tt, Nat.xor spm a.lo, Nat.xor spm a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩: W) = nw:= by
          simp [nw, hzeq]
        have hbase_eq: Nat.lor (Nat.lor (Nat.lor 0 (ncW true l0)) (ncW true post)) a.s1 = wsep true nw ||| ncW true r:= by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka: keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr hws_le
          have hcut_b: Nat.beq (wsep true nw ||| ncW true r) spm = true:= by simpa [Nat.beq_eq, eY19] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b: Nat.ble (Nat.succ ws.length) (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b: Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un: ⟨z, cpz, cws⟩ ∈ kidsU M spm gd true (k + 3) ws.length ls pz ws ws [] 0:= by
        have htmp: ⟨z, cpz, cws⟩ ∈ kidsU M spm gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0:= by
          apply eY111 l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap: Nat.beq ws.length (k + 4) = false:= by
        cases hb: Nat.beq ws.length (k + 4)
        · rfl
        · have:= Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem eY103 {M tg0: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (ht0: tg0 ≠ 0) (ht1: tg0 ≠ M)
    (hp: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    (lOk0: ∀ p ∈ lns, p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bM p.1) (uM p.1) (tg0 &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz: ℕ) (zs: Ns) (ws: Ws),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ps0 lns w) →
      LaneInv avM_fn lns k pz ws →
      lPr (bM M) (uM M) tg0 ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      eF M tg0 (M ^^^ tg0) (2 ^ ps0.length - 1) (pkG lns.length) k ls pz ws = true:= by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0: zs = []:= List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩:= eY23 hnd hpor
    simp [eF, eY92, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact eY50 hnd (eY12 hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact eY88 hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (eY12 hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M tg0 (2 ^ ps0.length - 1) (pkG lns.length) (k + 2)
          (eF M tg0 (M ^^^ tg0) (2 ^ ps0.length - 1) (pkG lns.length) (k + 2)) ls pz ws = true
        have hst:= eY132 M tg0 (2 ^ ps0.length - 1) (pkG lns.length) (k + 2)
          (eF M tg0 (M ^^^ tg0) (2 ^ ps0.length - 1) (pkG lns.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg: ws.map W.tt = [tg0]
        · left; simp [eY92, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩:= eY110 hp lOk0 hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt: ℕ): NPs → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt: ℕ): NPs → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma eY85 (tt: ℕ) (lns: NPs) :
    bitLane (packFlatA tt lns) lns.length (fun l => tt &&& (lns.getD l (0, 0)).1 = 0):= by
  induction lns with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit: (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:= by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:= ih.1; omega
    · cases l with
      | zero =>
        rw [eY5]; simp only [List.getD_cons_zero]
        have hm: ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):= by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [eY6]
        have hd: ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest:= by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma eY84 (tt: ℕ) (lns: NPs) :
    bitLane (packFlatB tt lns) lns.length (fun l => tt &&& (lns.getD l (0, 0)).1 = (lns.getD l (0, 0)).1):= by
  induction lns with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit: (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:= by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:= ih.1; omega
    · cases l with
      | zero =>
        rw [eY5]; simp only [List.getD_cons_zero]
        have hm: ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):= by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [eY6]
        have hd: ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest:= by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma eY131 {M: ℕ} {ps0: NPs} {lns: NPs}
    {ws: Ws} (hwf: ∀ w ∈ ws, WWF M ps0 lns w) (hlen: ws.length ≤ 63) :
    sumC ws < 64 ^ lns.length ∧
    ∀ l < lns.length, laneV (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length:= by
  induction ws with
  | nil =>
    exact ⟨Nat.pow_pos (by decide), fun l _ => ⟨by simp [sumC, sumLaneC, eY38], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest, WWF M ps0 lns x:= fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩:= ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl:= eY15 hwf_w
    have hadd:= eY39 lns.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have:= (hc_bl.2 l hl).1; have:= (hl_r l hl).1; have:= (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneV (w.c + sumC rest) l = laneV w.c l + sumLaneC rest l ∧
      laneV w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have:= (hc_bl.2 l hl).1; have:= (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM: ℕ:= 36
def celF: ℕ:= 68719476735
def tarF: ℕ:= 17521292126

lemma eY146: celF = 2 ^ NM - 1:= by decide +kernel

lemma eY29 (r: ℕ): celF.testBit r = decide (r < NM):= by
  rw [eY146, Nat.testBit_two_pow_sub_one]

def allCells: List (Fin 6 × Fin 6):= [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p: Fin 6 × Fin 6): List Bool:= PEqualNP.Represents.oneEach p.1 p.2
def X_FULL: List (List Bool):= allCells.map oneRow
def INP_ALL: Ns:= [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (sk0: Ns) (M: ℕ): Nf:= (sk0.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SRef (sk0: Ns) (M k: ℕ): Prop:= ¬ build (bM M) (uM M) (tarF &&& M) k (avM sk0 M)

def checkW (M: ℕ) (ps0: NPs) (lns: NPs) (w: W): Bool:=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf ps0 w.tt) && Nat.beq w.hi (hiOf ps0 w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lns) && Nat.beq w.b (packFlatB w.tt lns) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (ps0: NPs) (lns: NPs) (w: ℕ): W:=
  let lo:= loOf ps0 w
  let hi:= hiOf ps0 w
  let s1:= Nat.xor lo hi
  let s0:= Nat.land lo s1
  let a:= packFlatA w lns
  let b:= packFlatB w lns
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat: Ns → Ns → Ns
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (sk0: Ns) (M tg0: ℕ) (lns: NPs): Ws:=
  let ps0:= mkPairs M tg0 (List.range NM)
  let raw:= (sk0.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW ps0 lns)

def checkNode (sk0: Ns) (M tg0 ngl spm gd0 bi0 K: ℕ) (lns: NPs) (iw0: Ws): Bool:=
  let ps0:= mkPairs M tg0 (List.range NM)
  Nat.beq (Nat.land M celF) M &&
  Nat.beq tg0 (Nat.land tarF M) && !Nat.beq tg0 0 && !Nat.beq tg0 M &&
  Nat.beq ngl (Nat.xor M tg0) &&
  Nat.beq spm (2 ^ ps0.length - 1) &&
  Nat.beq gd0 (pkG lns.length) &&
  Nat.beq bi0 (pkI K lns) &&
  Nat.ble K 30 &&
  lns.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land tarF p.1) 0 && !Nat.beq (Nat.land tarF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (iw0.map W.tt).Nodup &&
  iw0.all (checkW M ps0 lns) &&
  sk0.all (fun x => let y:= Nat.land x M; Nat.beq y 0 || Nat.beq y M || (iw0.map W.tt).contains y) &&
  iw0.all (fun w => (sk0.map (fun x => Nat.land x M)).contains w.tt)

lemma eY141 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (h: checkW M ps0 lns w = true): WWF M ps0 lns w:= by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩:= h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact eY85 w.tt lns
  · rw [hb]; exact eY84 w.tt lns

def step (w: List Bool) (g: Gate): List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W: List (List Bool)) (i: ℕ): ℕ:= enc (W.map fun w => w.getD i false)

theorem eY118 (W: List (List Bool)) (i r: ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false:= by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem eY16 (W: List (List Bool)) (i r: ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false:= by
  rw [beh, eY66, eY118]

theorem eY101 {W: List (List Bool)} {r: ℕ} (h: r < W.length): W.getD r [] ∈ W:= by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem eY102 {W: List (List Bool)} {r: ℕ} (h: W.length ≤ r): W.getD r [] = []:= by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem eY116 {w: List Bool} {g: Gate} {i: ℕ} (hi: i ≠ w.length) :
    (step w g).getD i false = w.getD i false:= by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem eY117 {w: List Bool} {g: Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false):= by
  simp [step, List.getD_eq_getElem?_getD]

theorem eY100 (W: List (List Bool)) (g: Gate) (r: ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:= by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h: r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W, w.length = L) (g: Gate) {i: ℕ}
    (hi: i ≠ L): beh (W.map (fun w => step w g)) i = beh W i:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [eY16, eY16, eY100]
  by_cases h: r < W.length
  · simp only [h, ↓reduceIte]; rw [eY116 (by rw [hl _ (eY101 h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [eY102 (Nat.le_of_not_lt h)]

theorem eY142 {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W, w.length = L) {i: ℕ}
    (hi: L ≤ i): beh W i = 0:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [eY16, Nat.zero_testBit]
  by_cases h: r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (eY101 h)]; exact hi)
  · rw [eY102 (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W: List (List Bool)} (hN: W.length = NM) (i r: ℕ) (hr: NM ≤ r) :
    (beh W i).testBit r = false:= by
  rw [eY16, eY102 (by omega)]; rfl

lemma eY123 {x: ℕ} (hx: ∀ r, NM ≤ r → x.testBit r = false): x &&& celF = x:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, eY29]
  by_cases h: r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma eY135 {x: ℕ} (hx: ∀ r, NM ≤ r → x.testBit r = false): x ||| celF = celF:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, eY29]
  by_cases h: r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g: Gate): Prop:=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not}: Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W, w.length = L)
    (hN: W.length = NM) (g: Gate) (z: ℕ)
    (hz: ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [eY16, eY100]
  by_cases h: r < W.length
  · simp only [h, ↓reduceIte]
    have:= eY117 (w:= W.getD r []) (g:= g)
    rw [hl _ (eY101 h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem eY137 {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W, w.length = L)
    (hN: W.length = NM) (av: Nf) (hinv: ∀ i, avl celF av (beh W i))
    (g: Gate) (hg: okGateN g) :
    ∃ z, (avl celF av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bM celF a b) ∨
        (∃ a ∈ av, z ∈ uM celF a)) ∧
      beh (W.map (fun w => step w g)) L = z:= by
  obtain ⟨op, inputs⟩:= g
  obtain ⟨hop, hlen⟩:= hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi:= beh_ltNM hN
  have hmk: ∀ r, NM ≤ r → celF.testBit r = false:= fun r hr => by rw [eY29]; simp; omega
  have hmk': ∀ r, r < NM → celF.testBit r = true:= fun r hr => by rw [eY29]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨celF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨celF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [eY16, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [eY16, GateOp.eval], hi i r⟩
    · refine ⟨celF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0: celF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1: celF ^^^ beh W i = celF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, eY16, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0: beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1: beh W i &&& beh W j = celF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, eY123 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, eY123 (hi i)]; exact hinv i
              · by_cases he: beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [eY16, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0: beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1: beh W i ||| beh W j = celF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, eY135 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, eY135 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he: beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [eY16, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨celF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0: celF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1: celF ^^^ beh W i = celF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, eY16, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs: List Gate) (W: List (List Bool)): List (List Bool):=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem eY133 (gs: List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w):= by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem eY143 (gs: List Gate) (hg: ∀ g ∈ gs, okGateN g)
    (ht0: tarF ≠ 0) (ht1: tarF ≠ celF) :
    ∀ (L: ℕ) (W: List (List Bool)) (av: Nf), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, avl celF av (beh W i)) → ∀ o, beh (stepAll gs W) o = tarF →
      build (bM celF) (uM celF) tarF gs.length av:= by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩:= eY137 hl hN av hinv g (hg g (by simp))
    have hl': ∀ w ∈ W.map (fun w => step w g), w.length = L + 1:= by
      intro w hw; obtain ⟨w0, hw0, rfl⟩:= List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN': (W.map (fun w => step w g)).length = NM:= by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv': ∀ i, avl celF av (beh (W.map (fun w => step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv': ∀ i, avl celF (insert z av) (beh (W.map (fun w => step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv': ∀ i, avl celF (insert z av) (beh (W.map (fun w => step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len: X_FULL.length = NM:= by decide +kernel
lemma hX_wlen: ∀ w ∈ X_FULL, w.length = 12:= by decide +kernel
lemma eY40: tarF ≠ 0 ∧ tarF ≠ celF ∧ tarF &&& celF = tarF:= by decide +kernel
lemma hINP_cov: (List.range 12).all (fun i =>
    let x:= beh X_FULL i
    Nat.beq x 0 || Nat.beq x celF || (INP_ALL.map (fun u => Nat.land u celF)).contains x) = true:= by decide +kernel
lemma hGOAL_eq: enc (allCells.map (fun p => (17521292126: ℕ).testBit (6 * p.1.val + p.2.val))) = tarF:= by decide +kernel

def RootBlock (M k: Nat) (l: Ws): Prop:= ∀ zs: Ns,
  lTr (bM M) (uM M) (tarF &&& M) zs (l.map W.tt).toFinset → zs.length ≤ k → False

def GoodCut (M k: Nat) (l: Ws) (d: Nat) (sk0: Ns) (b: Nat): Prop:=
  d &&& M = d ∧ tarF &&& d ≠ 0 ∧ tarF &&& d ≠ d ∧
  (∀ w ∈ l, w.tt &&& d = 0 ∨ w.tt &&& d = d ∨ w.tt &&& d ∈ avM sk0 d) ∧
  k ≤ b + (((l.map W.tt).toFinset.filter (fun w => isFlatOn d w = true)).card)

theorem closeCut {M k: Nat} {l: Ws} {d: Nat} {sk0: Ns} {b: Nat}
    (hr: SRef sk0 d b) (hc: GoodCut M k l d sk0 b): RootBlock M k l:= by
  obtain ⟨hd,h0,h1,hs,hk⟩:= hc
  intro zs h hl
  have he: (tarF &&& M) &&& d = tarF &&& d:= by
    rw [Nat.and_assoc, Nat.and_comm M, hd]
  have hh: ∀ w ∈ (l.map W.tt).toFinset, avl d (avM sk0 d) (w &&& d):= by
    intro w hw
    obtain ⟨v,hv,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hw)
    exact hs v hv
  obtain ⟨j,hj,hb⟩:= eY30 hd (he ▸ h0) (he ▸ h1) zs _ _ h hh
  rw [he] at hb
  exact hr (eY62 hb (by omega))

structure Cut where
  d: Nat
  xs: Ns
  b: Nat

theorem flatCount {l : Ws} (hn : (l.map W.tt).Nodup) (d : Nat) :
    (l.filter (fun w => isFlatOn d w.tt)).length = ((l.map W.tt).toFinset.filter (fun x => isFlatOn d x = true)).card := by
  have eq : ((l.filter (fun w => isFlatOn d w.tt)).map W.tt).toFinset = (l.map W.tt).toFinset.filter (fun x => isFlatOn d x = true) := by
    ext x; simp only [List.mem_toFinset,List.mem_map,List.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨w,⟨hw,hf⟩,rfl⟩; exact ⟨⟨w,hw,rfl⟩,hf⟩
    · rintro ⟨⟨w,hw,rfl⟩,hf⟩; exact ⟨w,⟨hw,hf⟩,rfl⟩
  have nd := hn.sublist (List.Sublist.map W.tt (List.filter_sublist (p:=fun w => isFlatOn d w.tt) (l:=l)))
  rw [← eq,List.toFinset_card_of_nodup nd,List.length_map]

def cutOK (M k : Nat) (l : Ws) (p : Cut) : Bool :=
  decide (k ≤ p.b + (l.filter (fun w => isFlatOn p.d w.tt)).length) &&
  decide (p.d &&& M = p.d ∧ tarF &&& p.d ≠ 0 ∧ tarF &&& p.d ≠ p.d) &&
  (l.all fun w => let x := w.tt &&& p.d; x == 0 || x == p.d || (p.xs.map (· &&& p.d)).contains x)

theorem eY130 {M k: Nat} {l: Ws} {p: Cut} (hn : (l.map W.tt).Nodup) (h: cutOK M k l p = true) :
    GoodCut M k l p.d p.xs p.b:= by
  simp only [cutOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2,?_,by simpa only [flatCount hn] using h.1.1⟩
  intro w hw
  have ht:= h.2 w hw
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ht
  rcases ht with (h0 | h1) | hm
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · by_cases h0: w.tt &&& p.d = 0
    · exact Or.inl h0
    · by_cases h1: w.tt &&& p.d = p.d
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,h0,h1⟩))

def rootTest (M t q m g bi K: Nat) (cuts: List Cut) (l: Ws): Bool:=
  cuts.any (cutOK M K l) || !eF M t q m g K 0 (bi - sumC l) l

theorem eY147 (l a : Ns) (x : Nat) : x ∈ dedupNat l a ↔ x ∈ a ∨ x ∈ l := by
  induction l generalizing a with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    unfold dedupNat; split
    · rename_i h; rw [ih]; have hy := List.contains_iff_mem.mp h
      simp only [List.mem_cons]; constructor <;> rintro (ha|hb)
      · exact Or.inl ha
      · exact Or.inr (Or.inr hb)
      · exact Or.inl ha
      · rcases hb with rfl|hb; exact Or.inl hy; exact Or.inr hb
    · rw [ih]; simp only [List.mem_cons]; tauto

theorem eY129 (l a : Ns) (ha : a.Nodup) : (dedupNat l a).Nodup := by
  induction l generalizing a with
  | nil => simpa [dedupNat] using ha
  | cons y ys ih => 
    unfold dedupNat; split
    · exact ih _ ha
    · rename_i h; exact ih _ (List.nodup_cons.mpr ⟨fun hm => h (List.contains_iff_mem.mpr hm),ha⟩)

def bareNode (M tg0 ngl spm gd0 bi0 K : Nat) (lns : NPs) : Bool :=
  let ps0 := mkPairs M tg0 (List.range NM)
  Nat.beq (Nat.land M celF) M && Nat.beq tg0 (Nat.land tarF M) && !Nat.beq tg0 0 && !Nat.beq tg0 M &&
  Nat.beq ngl (Nat.xor M tg0) && Nat.beq spm (2 ^ ps0.length - 1) && Nat.beq gd0 (pkG lns.length) &&
  Nat.beq bi0 (pkI K lns) && Nat.ble K 30 &&
  lns.all (fun p => Nat.beq (Nat.land p.1 M) p.1 && !Nat.beq (Nat.land tarF p.1) 0 &&
    !Nat.beq (Nat.land tarF p.1) p.1 && Nat.ble 1 p.2 && Nat.ble p.2 31)

theorem eY63 {M t q m g bi k : Nat} {ls : NPs} (sk0 : Ns)
    (ok : bareNode M t q m g bi k ls = true) : checkNode sk0 M t q m g bi k ls (mkInpw sk0 M t ls) = true := by
  let ps0 := mkPairs M t (List.range NM)
  let raw := (sk0.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  let ws := dedupNat raw []
  have hs (x : Nat) : x ∈ ws ↔ x ∈ raw := by simp [ws,eY147]
  have ids : ((ws.map (mkW ps0 ls)).map W.tt) = ws := by simp [mkW,List.map_map,Function.comp_def]
  change (((bareNode M t q m g bi k ls && decide (((ws.map (mkW ps0 ls)).map W.tt).Nodup)) &&
      (ws.map (mkW ps0 ls)).all (checkW M ps0 ls)) && sk0.all _) && (ws.map (mkW ps0 ls)).all _ = true
  rw [ok,ids]; simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨trivial,eY129 _ _ (by simp)⟩,?_⟩,?_⟩,?_⟩
  · intro w hw; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hm,hf⟩ := List.mem_filter.mp ((hs _).mp hx)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    simpa [checkW,mkW,land_eq,Nat.and_assoc] using hf
  · intro x hx
    change (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M || ((ws.map (mkW ps0 ls)).map W.tt).contains (Nat.land x M)) = true
    rw [ids]; simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem]
    by_cases hz : Nat.land x M = 0
    · exact Or.inl (Or.inl hz)
    by_cases hm : Nat.land x M = M
    · exact Or.inl (Or.inr hm)
    apply Or.inr; apply (hs _).mpr; apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    have e0 : Nat.beq (Nat.land x M) 0 = false := Bool.eq_false_iff.mpr (fun e => hz (Nat.beq_eq.mp e))
    have e1 : Nat.beq (Nat.land x M) M = false := Bool.eq_false_iff.mpr (fun e => hm (Nat.beq_eq.mp e))
    simp only [e0,e1,Bool.not_false,Bool.true_and]

  · intro w hw; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact List.contains_iff_mem.mpr (List.mem_filter.mp ((hs x).mp hx)).1

def evalMix (sk0 : Ns) (M tg0 ngl spm gd0 bi0 K : Nat) (ls : NPs) (cs : List Cut) : Bool :=
  let ws := mkInpw sk0 M tg0 ls
  bareNode M tg0 ngl spm gd0 bi0 K ls &&
    (ws.sublists.filter (okRoot spm gd0 bi0 K)).all (rootTest M tg0 ngl spm gd0 bi0 K cs)

def swapGateWord (i j w: Nat): Nat:=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem eY86 (i j w k: Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k):= by
  by_cases eqij: i = j
  · subst j
    simp [swapGateWord]
  by_cases ki: k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h: w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a: w.testBit i <;> cases b: w.testBit j <;> simp_all
  by_cases kj: k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h: w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a: w.testBit i <;> cases b: w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord: NPs → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex: NPs → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem eY18 (xs: NPs) (w k: Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k):= by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (eY86 i j _ k).trans (ih _)

theorem eY51 (xs: NPs): Function.Injective (permGateWord xs):= by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩:= (permGateIndex xs).surjective k
  simpa only [eY18] using congrArg (fun z: Nat => z.testBit j) eq

theorem eY34 (xs: NPs) (a b: Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [eY18, Nat.testBit_land]

theorem eY97 (xs: NPs) (a b: Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [eY18, Nat.testBit_lor]

theorem eY89 (xs: NPs) (a b: Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [eY18, Nat.testBit_xor]

theorem eY44 (xs: NPs): permGateWord xs 0 = 0:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [eY18]

theorem eY68 (xs: NPs) (m g: Nat) (k: Nat) (s: Nf) :
    build (bM m) (uM m) g k s →
    build (bM (permGateWord xs m)) (uM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)):= by
  let f:= permGateWord xs
  have fi: Function.Injective f:= eY51 xs
  have z0: f 0 = 0:= eY44 xs
  have proper {x: Nat} (hn: x ≠ 0 ∧ x ≠ m): f x ≠ 0 ∧ f x ≠ f m:=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩:= Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (eY34 xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eY97 xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩:= Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (eY89 xs m a)
      · simpa only [Finset.image_insert] using ih _ next

theorem permSubRefuteBy {sstock dstock: Ns} (xs: NPs) {src dst k: ℕ}
    (maskOK: permGateWord xs dst = src)
    (goalOK: permGateWord xs (tarF &&& dst) = tarF &&& src)
    (inputsOK: (avM dstock dst).image (permGateWord xs) = avM sstock src)
    (lower: SRef sstock src k): SRef dstock dst k:= by
  intro witness
  have transferred:= eY68 xs _ _ _ _ witness
  rw [maskOK,goalOK,inputsOK] at transferred
  exact lower transferred

def axW (bits: Nat): Ns:= (List.range 12).filterMap fun i => if bits.testBit i then some (INP_ALL.getD i 0) else none

def box (rc: Nat): Nat:= ((axW (rc &&& 63)).foldr Nat.lor 0) &&& ((axW (rc &&& 4032)).foldr Nat.lor 0)

def B (rc sk0 k: Nat): Prop:= SRef (axW sk0) (box rc) k

def laneOf (p: Nat × Nat): Nat × Nat:= (box p.1,p.2)
def cutOf (p: Nat × Nat × Nat): Cut:= ⟨box p.1,axW p.2.1,p.2.2⟩

abbrev weq (s rc: Nat): Prop:= avM (axW s) (box rc) = avM (axW (s &&& rc)) (box rc)

def checkB (rc sk0 k: Nat) (ls: NPs) (cs: List (Nat × Nat × Nat)): Bool:=
  let M:= box rc
  let t:= tarF &&& M
  let ll:= ls.map laneOf
  ls.all (fun p => decide (weq sk0 p.1)) &&
    evalMix (axW sk0) M t (M ^^^ t) (2 ^ (mkPairs M t (List.range NM)).length - 1)
      (pkG ll.length) (pkI k ll) k ll (cs.map cutOf)

def axisSwap (a: Nat): NPs:=
  if a == 72 then (List.range 36).filterMap fun i => if i / 6 < i % 6 then some (i,6*(i%6)+i/6) else none
  else let u:= a % 36 / 6; let v:= a % 6
       (List.range 6).map fun i => if a < 36 then (6*u+i,6*v+i) else (6*i+u,6*i+v)

def fastWord: NPs → Nat → Nat
  | [], w => w
  | (a,b)::l, w => stT (fastWord l w) (swapGateWord a b)

theorem eY32 (xs: NPs) (w: Nat): fastWord xs w = permGateWord xs w:= by
  induction xs with
  | nil => rfl
  | cons p l ih => cases p; simp only [fastWord,stT_eq,ih,permGateWord]

def avList (l: Ns) (m: Nat):= (l.map (· &&& m)).filter fun x => x != 0 && x != m

theorem eY64 (l: Ns) (m: Nat): (avList l m).toFinset = avM l m:= by
  ext w; simp [avList,avM]

theorem eY125 (xs: NPs) (l: Ns) (m: Nat) :
    (avM l m).image (permGateWord xs) = avM (l.map (permGateWord xs)) (permGateWord xs m):= by
  let f:= permGateWord xs
  have inj:= eY51 xs
  have zero:= eY44 xs
  ext x
  simp only [avM,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,⟨⟨w,hw,rfl⟩,hn,hm⟩,rfl⟩
    exact ⟨⟨_,⟨w,hw,rfl⟩,(eY34 xs w m).symm⟩,fun e => hn (inj (e.trans zero.symm)),fun e => hm (inj e)⟩
  · rintro ⟨⟨_,⟨w,hw,rfl⟩,rfl⟩,hn,hm⟩
    rw [← eY34] at hn hm ⊢
    exact ⟨_,⟨⟨w,hw,rfl⟩,fun e => hn (e ▸ zero),fun e => hm (congrArg f e)⟩,rfl⟩

def sameItems (a b: Ns): Bool:= a.all b.contains && b.all a.contains

theorem eY76 {a b: Ns} (h: sameItems a b = true): a.toFinset = b.toFinset:= by
  have hh:= Bool.and_eq_true_iff.mp h
  ext x; simp only [List.mem_toFinset]
  exact ⟨fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp hh.1 x hx),fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp hh.2 x hx)⟩

theorem transportFast {r s rr ss k: Nat} (codes: Ns) (h: B r s k)
    (ok: let f:= fastWord (codes.flatMap axisSwap);
      f (box rr) = box r ∧ f (tarF &&& box rr) = tarF &&& box r ∧
      sameItems (avList ((axW ss).map f) (box r)) (avList (axW s) (box r)) = true): B rr ss k:= by
  simp only [eY32] at ok
  apply permSubRefuteBy _ ok.1 ok.2.1 _ h
  rw [eY125,ok.1,← eY64,← eY64]
  apply eY76
  simpa only [← funext (eY32 (codes.flatMap axisSwap))] using ok.2.2

structure Params where
  m: Nat
  t: Nat
  q: Nat
  sp: Nat
  g: Nat
  bi: Nat
  k: Nat
  sk0: Ns
  ls: NPs
  cs: List Cut

def params (rc st k: Nat) (ls: NPs) (cs: List (Nat × Nat × Nat)): Params:=
  let m:= box rc
  let t:= tarF &&& m
  let l:= ls.map laneOf
  ⟨m,t,m ^^^ t,2 ^ (mkPairs m t (List.range NM)).length - 1,pkG l.length,
   pkI k l,k,axW st,l,cs.map cutOf⟩

def Params.inputs (p: Params):= mkInpw p.sk0 p.m p.t p.ls
def Params.roots (p: Params):= p.inputs.sublists.filter (okRoot p.sp p.g p.bi p.k)
def Params.hit (p: Params) (l: Ws):= p.cs.any (cutOK p.m p.k l)
def Params.states (p: Params): List St:= (p.roots.filter (fun l => !p.hit l)).map (fun l => ⟨0,p.bi - sumC l,l⟩)
def Params.bad (p: Params) (k: Nat) (s: St): Bool:= !eF p.m p.t p.q p.sp p.g k s.ls s.pz s.ws
def Params.next (p: Params) (k: Nat) (L: List St): List St:= L.flatMap (kidsL p.m p.sp p.g k)
def Params.init (p: Params): Bool:= bareNode p.m p.t p.q p.sp p.g p.bi p.k p.ls


def Psbl (p: Params) (k: Nat) (s: St): Prop:=
  ∃ zs: Ns, zs.length ≤ k ∧ (s.ws.map W.tt).Nodup ∧
    (∀ w ∈ s.ws, WWF p.m (mkPairs p.m p.t (List.range NM)) p.ls w) ∧
    LaneInv (avM p.sk0) p.ls k s.pz s.ws ∧
    lPr (bM p.m) (uM p.m) p.t s.ls zs (s.ws.map W.tt).toFinset

structure CtxO (p: Params): Prop where
  ht: p.t = tarF &&& p.m
  hp0: p.t ≠ 0
  hp1: p.t ≠ p.m
  hq: p.q = p.m ^^^ p.t
  hs: p.sp = 2 ^ (mkPairs p.m p.t (List.range NM)).length - 1
  hg: p.g = pkG p.ls.length
  hl: ∀ q ∈ p.ls, q.1 &&& p.m = q.1 ∧ p.t &&& q.1 ≠ 0 ∧ p.t &&& q.1 ≠ q.1 ∧
    1 ≤ q.2 ∧ ¬ build (bM q.1) (uM q.1) (p.t &&& q.1) (q.2-1) (avM p.sk0 q.1)

theorem Psbl.fallback {p: Params} {k: Nat} {s: St} (hc: CtxO p)
    (h: Psbl p k s): p.bad k s = false:= by
  obtain ⟨zs,hlen,hnd,hwf,hinv,hpor⟩:= h
  have hr:= eY103 hc.hp0 hc.hp1 (eY46 p.m p.t (List.range NM)) hc.hl
    k s.ls s.pz zs s.ws hnd hwf hinv hpor hlen
  unfold Params.bad
  rw [hc.hq,hc.hs,hc.hg,hr]
  rfl

theorem Psbl.child {p: Params} {k: Nat} {s: St} (hc: CtxO p)
    (h: Psbl p (k+3) s) (hg: isGoalW p.t s.ws = false) :
    ∃ c ∈ kidsL p.m p.sp p.g (k+2) s, Psbl p (k+2) c:= by
  obtain ⟨zs,hlen,hnd,hwf,hinv,hpor⟩:= h
  have hn: s.ws.map W.tt ≠ [p.t]:= by
    intro he; simp [eY92,he] at hg
  rw [hc.hs,hc.hg]
  obtain ⟨c,hm,z,h1,h2,h3,h4,h5⟩:=
    eY110 (eY46 p.m p.t (List.range NM)) hc.hl hnd hwf hinv hpor hlen hn
  exact ⟨c,hm,z,h1,h2,h3,h4,h5⟩

set_option maxHeartbeats 0 in
theorem eY99 {sk0: Ns} {M tg0 ngl spm gd0 bi0 K: ℕ} {lns: NPs} {iw0: Ws} {cuts: List Cut}
    (hchk: checkNode sk0 M tg0 ngl spm gd0 bi0 K lns iw0 = true)
    (hL: ∀ p ∈ lns, SRef sk0 p.1 (p.2 - 1))
    (hc: ∀ p ∈ cuts, SRef p.xs p.d p.b)
    (hin: iw0 = mkInpw sk0 M tg0 lns)
    (hRoots: let p: Params:= ⟨M,tg0,ngl,spm,gd0,bi0,K,sk0,lns,cuts⟩;
              CtxO p → ∀ s ∈ p.states, ¬Psbl p K s) :
    SRef sk0 M K:= by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hG0⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:= hchk
  have ht0: tg0 ≠ 0:= fun he => by simp [he] at ht0_b
  have ht1: tg0 ≠ M:= fun he => by simp [he] at ht1_b
  let ps0:= mkPairs M tg0 (List.range NM)
  have hP0: ∀ pq ∈ ps0, M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false:= eY46 M tg0 (List.range NM)
  have lPr0: ∀ p ∈ lns, p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bM p.1) (uM p.1) (tg0 &&& p.1) (p.2 - 1) (avM sk0 p.1):= by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:= hL_chk p hp
    have htp_eq: tg0 &&& p.1 = tarF &&& p.1:= by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd: ∀ p ∈ lns, 1 ≤ p.2 ∧ p.2 ≤ 31:= by
    intro p hp
    have hc:= hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩:= eY106 hb
  let l:= iw0.filter (fun w => decide (w.tt ∈ S))
  have hl_sub: l ∈ iw0.sublists:= List.mem_sublists.mpr List.filter_sublist
  have hnL: (l.map W.tt).Nodup:= by
    have hsubl: (l.map W.tt).Sublist (iw0.map W.tt):= List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwL: ∀ w ∈ l, WWF M ps0 lns w:= fun w hw =>
    eY141 (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs: (l.map W.tt).toFinset = S:= by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:= hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:= List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor': lPr (bM M) (uM M) tg0 0 zs (l.map W.tt).toFinset:= hl_fs ▸ hpor
  have htr':= eY12 hpor'
  have hcard_l: l.length ≤ K + 1:= by
    have:= eY17 htr'
    rw [List.toFinset_card_of_nodup hnL, List.length_map] at this; omega
  have hbi:= eY83 K lns (by omega) hL_bnd
  have hsc:= eY131 hwL (by omega)
  have subB:= eY3 lns.length (pkI K lns) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem: lns.getD idx (0, 0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:= hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:= (hsc.2 idx hidx).2; omega)
  have hiL: LaneInv (avM sk0) lns K (bi0 - sumC l) l:= by
    rw [hbinit]
    refine ⟨subB.1, fun idx hidx => ?_⟩
    have hmem: lns.getD idx (0, 0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:= lPr0 _ hmem
    have hlb:= hL_bnd _ hmem
    rw [subB.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:= (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM sk0 (lns.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw: w ∈ iw0:= (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:= List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm: w.tt &&& (lns.getD idx (0, 0)).1 = u &&& (lns.getD idx (0, 0)).1:= by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0: u &&& (lns.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1: u &&& (lns.getD idx (0, 0)).1 = (lns.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l: (bi0 - sumC l) &&& gd0 = gd0:= by
    rw [hG0]; exact eY35 lPr0 hnL hwL hiL htr' hzs_le
  have hne: l.isEmpty = false:= by
    cases hl: l
    · exfalso
      have h1:= eY26 hP0 hwL htr'
      rw [hl, eY54] at h1
      have hp_pos: 0 < ps0.length:= by
        have hpos: ∃ b < NM, M.testBit b = true ∧ tg0.testBit b = true:= by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, eY29] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg: ∃ b < NM, M.testBit b = true ∧ tg0.testBit b = false:= by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · have htb: tg0.testBit b = true:= by
                cases h: tg0.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, eY29] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:= hpos
        obtain ⟨q, hq1, hq2, hq3⟩:= hneg
        have hmem: (p, q) ∈ ps0:= by
          simp only [ps0, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow: 1 < 2 ^ ps0.length:= Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok: okRoot spm gd0 bi0 K l = true:= by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen: Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact eY26 hP0 hwL htr'
      · simp only [Bool.not_true]; exact eY27 hP0 hnL hwL htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact eY53 hP0 hnL hwL htr' hzs_le h
      · rfl
  have hl_root: l ∈ iw0.sublists.filter (okRoot spm gd0 bi0 K):= List.mem_filter.mpr ⟨hl_sub, hok⟩
  let p: Params:= ⟨M,tg0,ngl,spm,gd0,bi0,K,sk0,lns,cuts⟩
  have ctx: CtxO p:= ⟨ht_eq,ht0,ht1,hngoal,hm60,hG0,lPr0⟩
  by_cases hit: p.hit l = true
  · obtain ⟨c,hm,ho⟩:= List.any_eq_true.mp hit
    exact closeCut (hc c hm) (eY130 hnL ho) zs (ht_eq ▸ htr') hzs_le
  · have hm: l ∈ p.roots:= by
      change l ∈ (mkInpw sk0 M tg0 lns).sublists.filter _
      rwa [← hin]
    have hf: l ∈ p.roots.filter (fun v => !p.hit v):= List.mem_filter.mpr ⟨hm,by simpa using hit⟩
    have hs: (⟨0,bi0 - sumC l,l⟩: St) ∈ p.states:= List.mem_map.mpr ⟨l,hf,rfl⟩
    exact hRoots ctx _ hs ⟨zs,hzs_le,hnL,hwL,hiL,hpor'⟩

theorem mixNode {sk0 : Ns} {M tg0 ngl spm gd0 bi0 K : Nat} {ls : NPs} {cs : List Cut}
    (hl : ∀ p ∈ ls, SRef sk0 p.1 (p.2 - 1)) (hc : ∀ p ∈ cs, SRef p.xs p.d p.b)
    (h : evalMix sk0 M tg0 ngl spm gd0 bi0 K ls cs = true) : SRef sk0 M K := by
  obtain ⟨hi,hr⟩ := Bool.and_eq_true_iff.mp h
  apply eY99 (hchk := eY63 sk0 hi) (hL := hl) (hc := hc) (hin := rfl)
  let p : Params := ⟨M,tg0,ngl,spm,gd0,bi0,K,sk0,ls,cs⟩
  change CtxO p → ∀ s ∈ p.states, ¬Psbl p K s
  intro ctx s hs hp
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hm,nh⟩ := List.mem_filter.mp hl
  have hy := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hr l hm)
  rcases hy with hit|bad
  · change (!p.hit l) = true at nh; rw [show p.hit l = true from hit] at nh; contradiction
  · have hb := hp.fallback ctx; change (!eF M tg0 ngl spm gd0 K 0 (bi0 - sumC l) l) = false at hb
    rw [hb] at bad; contradiction

theorem validKids (p : Params) (k : Nat) (s : St) (ok : St → Bool) (ctx : CtxO p)
    (inc : ∀ t, Psbl p (k+2) t → ok t = false)
    (hg : isGoalW p.t s.ws = false) (hh : (kidsL p.m p.sp p.g (k+2) s).all ok = true) : ¬Psbl p (k+3) s := by
  intro h; obtain ⟨u,hu,hp⟩ := h.child ctx hg
  have hv := List.all_eq_true.mp hh u hu
  rw [inc _ hp] at hv; contradiction

theorem certB {rc s k: Nat} {ls: NPs} {cs: List (Nat × Nat × Nat)}
    (hl: ∀ p ∈ ls, B p.1 (s &&& p.1) (p.2-1))
    (hc: ∀ p ∈ cs, B p.1 p.2.1 p.2.2)
    (hv: checkB rc s k ls cs = true): B rc s k:= by
  simp only [checkB,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hv
  apply mixNode (h:= hv.2)
  · intro p hp
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hp
    have e:= hv.1 q hq
    unfold weq at e
    change ¬ build _ _ _ _ (avM (axW s) (box q.1))
    rw [e]; exact hl q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hp
    exact hc q hq

theorem certParts {rc st k: Nat} {ls: NPs} {cs: List (Nat × Nat × Nat)}
    (hl: ∀ p ∈ ls, B p.1 (st &&& p.1) (p.2-1))
    (hc: ∀ p ∈ cs, B p.1 p.2.1 p.2.2)
    (hw: ls.all (fun z => decide (weq st z.1)) = true)
    (hi: (params rc st k ls cs).init = true)
    (hr: let p:= params rc st k ls cs; CtxO p → ∀ s ∈ p.states, ¬Psbl p k s): B rc st k:= by
  apply eY99 (hchk:= eY63 _ hi) (hin:= rfl) (hRoots:= hr)
  · intro p hp
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hp
    have e:= of_decide_eq_true (List.all_eq_true.mp hw q hq)
    unfold weq at e
    change ¬ build _ _ _ _ (avM (axW st) (box q.1))
    rw [e]; exact hl q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hp
    exact hc q hq

inductive APath {α: Type} [DecidableEq α] (bin: Bool → α → α → α) (neg: α → α) (goal: α → Prop) :
    Nat → Finset α → Prop
  | hit {k av x}: x ∈ av → goal x → APath bin neg goal k av
  | both {k av a b op}: a ∈ av → b ∈ av →
      APath bin neg goal k (insert (bin op a b) av) → APath bin neg goal (k+1) av
  | unary {k av a}: a ∈ av →
      APath bin neg goal k (insert (neg a) av) → APath bin neg goal (k+1) av

section FamilyLift

variable {α: Type} [DecidableEq α]
variable (m t: Nat) (flat: Nat → Prop) [DecidablePred flat]
variable (good: α → Nat → Prop) (bin: Bool → α → α → α) (neg: α → α)

def fNum (f: Nat → Prop) [DecidablePred f] (s: Nf):= (s.filter f).card
def fBank (av: Finset α) (s: Nf):= ∀ w ∈ s, flat w ∨ ∃ x ∈ av, good x w

structure FSem: Prop where
  tg0: ¬ flat t
  bb: ∀ a b z, z ∈ bM m a b → flat a → flat b → flat z
  bu: ∀ a z, z ∈ uM m a → flat a → flat z
  absorb: ∀ a b z, z ∈ bM m a b → flat a → ∀ x, good x b → good x z
  join: ∀ a b z, z ∈ bM m a b → ∀ x y, good x a → good y b → ∃ d, good (bin d x y) z
  flip: ∀ a z, z ∈ uM m a → ∀ x, good x a → good (neg x) z

variable {m t flat good bin neg}

theorem eY124 (a b: Nat) (r: Nf) :
    fNum flat ({a,b} ∪ r) ≤ fNum flat r + (if flat a then 1 else 0) + (if flat b then 1 else 0):= by
  unfold fNum
  rw [Finset.insert_union,Finset.singleton_union,Finset.filter_insert,Finset.filter_insert]
  have hA:= Finset.card_insert_le a (insert b (Finset.filter flat r))
  have hB:= Finset.card_insert_le b (Finset.filter flat r)
  have hC:= Finset.card_insert_le a (Finset.filter flat r)
  split_ifs <;> omega

theorem eY139 (z: Nat) (r: Nf) (hz: z ∉ r) :
    fNum flat (insert z r) = fNum flat r + (if flat z then 1 else 0):= by
  unfold fNum; rw [Finset.filter_insert]; split_ifs with h
  · rw [Finset.card_insert_of_notMem]; exact fun hm => hz (Finset.mem_filter.mp hm).1
  · simp

theorem eY138 (a: Nat) (r: Nf) :
    fNum flat ({a} ∪ r) ≤ fNum flat r + (if flat a then 1 else 0):= by
  unfold fNum; rw [Finset.singleton_union,Finset.filter_insert]; split_ifs
  · exact Finset.card_insert_le ..
  · simp

theorem eY128 {zs: Ns} {s: Nf} (h: lTr (bM m) (uM m) t zs s)
    {flat: Nat → Prop} [DecidablePred flat] (tar: ¬flat t)
    (bb: ∀ a b z, z ∈ bM m a b → flat a → flat b → flat z)
    (bu: ∀ a z, z ∈ uM m a → flat a → flat z): fNum flat s ≤ zs.length:= by
  induction zs generalizing s with
  | nil => change s = {t} at h; simp [h,fNum,tar]
  | cons z zs ih =>
    rcases h with ⟨_,⟨A,r,hok,hout,rfl,rfl⟩,ht⟩
    have hz: z ∉ r:= fun j => hout (Finset.mem_union_right _ j)
    have hh:= ih ht
    rw [eY139 z r hz] at hh
    simp only [List.length_cons]
    rcases hok with ⟨a,b,_,rfl,hab⟩ | ⟨a,rfl,ha⟩
    · have hq:= eY124 (flat:=flat) a b r
      by_cases h1: flat a <;> by_cases h2: flat b <;> by_cases h3: flat z <;>
        simp_all only [ite_true,ite_false,reduceCtorEq] <;> first | omega | exact False.elim (h3 (bb _ _ _ hab h1 h2))
    · have hq:= eY138 (flat:=flat) a r
      by_cases h1: flat a <;> by_cases h3: flat z <;> simp_all only [ite_true,ite_false] <;> omega

theorem liftFamily (sem: FSem m t flat good bin neg) {zs: Ns} {s: Nf}
    (tr: lTr (bM m) (uM m) t zs s) {av: Finset α} (hb: fBank flat good av s)
    {k: Nat} (budget: zs.length ≤ k + fNum flat s) :
    APath bin neg (fun x => good x t) k av:= by
  induction zs generalizing s av k with
  | nil =>
    change s = {t} at tr
    obtain h | ⟨x,hx,hg⟩:= hb t (tr ▸ Finset.mem_singleton_self t)
    · exact False.elim (sem.tg0 h)
    · exact .hit hx hg
  | cons z zs ih =>
    rcases tr with ⟨_,⟨A,r,hok,hout,rfl,rfl⟩,ht⟩
    have hz: z ∉ r:= fun j => hout (Finset.mem_union_right _ j)
    have he:= eY139 (flat:=flat) z r hz
    have lb:= eY128 ht sem.tg0 sem.bb sem.bu
    simp only [List.length_cons] at budget
    have old: ∀ v ∈ r, flat v ∨ ∃ x ∈ av, good x v:= fun v hv => hb v (Finset.mem_union_right _ hv)
    have pass (h: flat z ∨ ∃ x ∈ av, good x z) (le: zs.length ≤ k + fNum flat (insert z r)) :
        APath bin neg (fun x => good x t) k av:=
      ih ht (fun w hw => (Finset.mem_insert.mp hw).elim (fun eq => eq ▸ h) (old w)) le
    have extend {v: α} (ok: good v z): fBank flat good (insert v av) (insert z r):= by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr ⟨v,Finset.mem_insert_self _ _,ok⟩
      · rcases old w hw with p | ⟨x,hx,gx⟩
        · exact Or.inl p
        · exact Or.inr ⟨x,Finset.mem_insert_of_mem hx,gx⟩
    rcases hok with ⟨a,b,_,rfl,hab⟩ | ⟨a,rfl,ha⟩
    · have aq:= hb a (Finset.mem_union_left _ (by simp))
      have bq:= hb b (Finset.mem_union_left _ (by simp))
      have num:= eY124 (flat:=flat) a b r
      by_cases fa: flat a
      · by_cases fb: flat b
        · have fz:= sem.bb a b z hab fa fb
          apply pass (Or.inl fz); simp only [fa,fb,fz,ite_true,ite_false] at he num; omega
        · obtain ⟨y,hy,gy⟩:= bq.resolve_left fb
          apply pass (Or.inr ⟨y,hy,sem.absorb _ _ _ hab fa y gy⟩)
          simp only [fa,fb,ite_true,ite_false] at num; split_ifs at he <;> omega
      · obtain ⟨x,hx,gx⟩:= aq.resolve_left fa
        by_cases fb: flat b
        · apply pass (Or.inr ⟨x,hx,sem.absorb _ _ _ ((eY108 m a b) ▸ hab) fb x gx⟩)
          simp only [fa,fb,ite_true,ite_false] at num; split_ifs at he <;> omega
        · obtain ⟨y,hy,gy⟩:= bq.resolve_left fb
          obtain ⟨d,hd⟩:= sem.join _ _ _ hab x y gx gy
          simp only [fa,fb,ite_true,ite_false] at num
          cases k with
          | zero => split_ifs at he <;> omega
          | succ j => exact .both hx hy (ih ht (extend hd) (by split_ifs at he <;> omega))
    · have aq:= hb a (Finset.mem_union_left _ (by simp))
      have num:= eY138 (flat:=flat) a r
      by_cases fa: flat a
      · have fz:= sem.bu _ _ ha fa
        apply pass (Or.inl fz); simp only [fa,fz,ite_true,ite_false] at he num; omega
      · obtain ⟨x,hx,gx⟩:= aq.resolve_left fa
        simp only [fa,ite_true,ite_false] at num
        cases k with
        | zero => split_ifs at he <;> omega
        | succ j => exact .unary hx (ih ht (extend (sem.flip _ _ ha x gx)) (by split_ifs at he <;> omega))

end FamilyLift

abbrev Group:= NPs
def ag (g: Group) (w f: Nat): Prop:= ∀ p ∈ g, w.testBit p.1 = f.testBit p.2
def fGood (D: List Group) (m1: Nat) (fam: Nat → Nat → Prop) (i w: Nat): Prop:=
  ∀ g ∈ D, ∃ f, (f = 0 ∨ f = m1 ∨ fam i f) ∧ ag g w f
def fFlat (D: List Group) (m1 w: Nat): Prop:= ∀ g ∈ D, ag g w 0 ∨ ag g w m1

theorem fSemantics (M T U: Nat) (D: List Group) (fam: Nat → Nat → Prop)
    (op: Bool → Nat → Nat → Nat) (ng: Nat → Nat)
    (ht: ¬ fFlat D U T)
    (hdom: ∀ g ∈ D, ∀ p ∈ g, M.testBit p.1 = true ∧ U.testBit p.2 = true)
    (hop: ∀ d i j a b, (a = 0 ∨ a = U ∨ fam i a) →
       (b = 0 ∨ b = U ∨ fam j b) →
       let z:= if d then a ||| b else a &&& b
       z = 0 ∨ z = U ∨ fam (op d i j) z)
    (hng: ∀ i a, (a = 0 ∨ a = U ∨ fam i a) →
       U ^^^ a = 0 ∨ U ^^^ a = U ∨ fam (ng i) (U ^^^ a)) :
    FSem M T (fFlat D U) (fGood D U fam) op ng:= by
  have cl (a b z: Nat) (hz: z ∈ bM M a b): z = a &&& b ∨ z = a ||| b:= by
    have hh:= (Finset.mem_filter.mp hz).1
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have cu (a z: Nat) (hz: z ∈ uM M a): z = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
  have comb (g: Group) (a b x y: Nat) (hx: ag g a x) (hy: ag g b y) :
      ag g (a &&& b) (x &&& y) ∧ ag g (a ||| b) (x ||| y):= by
    constructor <;> intro p hp <;> simp only [Nat.testBit_land,Nat.testBit_lor,hx p hp,hy p hp]
  have zero (g: Group) (w: Nat): ag g w 0 ↔ ∀ p ∈ g, w.testBit p.1 = false:= by simp [ag]
  have ones (g: Group) (hg: g ∈ D) (w: Nat): ag g w U ↔ ∀ p ∈ g, w.testBit p.1 = true:= by
    constructor <;> intro h p hp
    · rw [h p hp,(hdom g hg p hp).2]
    · rw [h p hp,(hdom g hg p hp).2]
  have abs (g: Group) (hg: g ∈ D) (a b z y: Nat) (ha: ag g a 0 ∨ ag g a U)
      (hb: ag g b y) (hz: z ∈ bM M a b): ag g z 0 ∨ ag g z U ∨ ag g z y:= by
    rcases (cl a b z hz) with rfl | rfl <;> rcases ha with h | h
    · left; intro p hp; simp [Nat.testBit_land,(zero g a).mp h p hp]
    · right; right; intro p hp; simp [Nat.testBit_land,(ones g hg a).mp h p hp,hb p hp]
    · right; right; intro p hp; simp [Nat.testBit_lor,(zero g a).mp h p hp,hb p hp]
    · right; left; apply (ones g hg _).mpr; intro p hp; simp [Nat.testBit_lor,(ones g hg a).mp h p hp]
  refine ⟨ht,?_,?_,?_,?_,?_⟩
  · intro a b z hz ha hb g hg
    rcases hb g hg with h | h
    · rcases abs g hg a b z 0 (ha g hg) h hz with h' | h' | h' <;> tauto
    · rcases abs g hg a b z U (ha g hg) h hz with h' | h' | h' <;> tauto
  · intro a z hz ha g hg
    rw [cu a z hz]
    rcases ha g hg with h | h
    · right; apply (ones g hg _).mpr; intro p hp; simp [Nat.testBit_xor,(hdom g hg p hp).1,(zero g a).mp h p hp]
    · left; apply (zero g _).mpr; intro p hp; simp [Nat.testBit_xor,(hdom g hg p hp).1,(ones g hg a).mp h p hp]
  · intro a b z hz ha x hx g hg
    obtain ⟨f,hm,hf⟩:= hx g hg
    rcases abs g hg a b z f (ha g hg) hf hz with h | h | h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨U,Or.inr (Or.inl rfl),h⟩
    · exact ⟨f,hm,h⟩
  · intro a b z hz i j hi hj
    rcases cl _ _ _ hz with rfl | rfl
    · refine ⟨false,?_⟩; intro g hg
      obtain ⟨x,hx,ax⟩:= hi g hg; obtain ⟨y,hy,ay⟩:= hj g hg
      exact ⟨x &&& y,hop false i j x y hx hy,(comb g a b x y ax ay).1⟩
    · refine ⟨true,?_⟩; intro g hg
      obtain ⟨x,hx,ax⟩:= hi g hg; obtain ⟨y,hy,ay⟩:= hj g hg
      exact ⟨x ||| y,hop true i j x y hx hy,(comb g a b x y ax ay).2⟩
  · intro a z hz i hi g hg
    obtain ⟨x,hx,hf⟩:= hi g hg
    refine ⟨U ^^^ x,hng i x hx,?_⟩
    intro p hp
    simp only [cu a z hz,Nat.testBit_xor,(hdom g hg p hp).1,(hdom g hg p hp).2,hf p hp]

structure FTable where
  u: Nat
  n: Nat
  functions: Nat → Ns
  row: Bool → Nat → Nat
  inverse: Nat → Nat
  width: Nat
  mask: Nat

def FTable.item (m: FTable) (i f: Nat): Prop:= i = 0 ∨ f ∈ m.functions i
def FTable.bin (m: FTable) (d: Bool) (i j: Nat): Nat:=
  if i = 0 ∨ j = 0 ∨ m.n ≤ i ∨ m.n ≤ j then 0 else
    (m.row d (min i j) >>> (m.width * (max i j - min i j))) &&& m.mask
def FTable.neg (m: FTable) (i: Nat): Nat:= if i = 0 ∨ m.n ≤ i then 0 else m.inverse i
def FTable.ok (m: FTable) (i f: Nat): Bool:= i == 0 || f == 0 || f == m.u || (m.functions i).contains f
def FTable.ax (m: FTable) (i: Nat): Ns:= 0 :: m.u :: m.functions i
def FTable.rowOK (m: FTable) (i: Nat): Bool:=
  (m.neg i == 0 || (m.ax i).all fun a => m.ok (m.neg i) (m.u ^^^ a)) &&
  (List.range m.n).all fun j => [false,true].all fun d =>
    m.bin d i j == 0 || (m.ax i).all fun a => (m.ax j).all fun b =>
      m.ok (m.bin d i j) (if d then a ||| b else a &&& b)

theorem FTable.ok_iff (m: FTable) (i f: Nat) :
    m.ok i f = true ↔ f = 0 ∨ f = m.u ∨ m.item i f:= by
  simp only [FTable.ok,FTable.item,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]; tauto
theorem FTable.ax_mem {m: FTable} {i f: Nat} (hi: i ≠ 0)
    (h: f = 0 ∨ f = m.u ∨ m.item i f): f ∈ m.ax i:= by
  simpa [FTable.ax,FTable.item,hi] using h

theorem FTable.sound (m: FTable) (h: ∀ i < m.n, m.rowOK i = true)
    (M T: Nat) (D: List Group)
    (ht: ¬ fFlat D m.u T)
    (hdom: ∀ g ∈ D, ∀ p ∈ g, M.testBit p.1 = true ∧ m.u.testBit p.2 = true) :
    FSem M T (fFlat D m.u) (fGood D m.u m.item) m.bin m.neg:= by
  apply fSemantics M T m.u D m.item m.bin m.neg ht hdom
  · intro d i j a b ha hb
    by_cases hz: m.bin d i j = 0
    · exact Or.inr (Or.inr (Or.inl hz))
    have hbound: ¬(i = 0 ∨ j = 0 ∨ m.n ≤ i ∨ m.n ≤ j):= by
      intro he; simp [FTable.bin,he] at hz
    have hi: i < m.n:= by omega
    have hj: j < m.n:= by omega
    have rr:= (Bool.and_eq_true_iff.mp (h i hi)).2
    have dj:= List.all_eq_true.mp (List.all_eq_true.mp rr j (List.mem_range.mpr hj)) d (by cases d <;> simp)
    have hit:= (Bool.or_eq_true_iff.mp dj).resolve_left (by simpa using hz)
    exact (m.ok_iff ..).mp (List.all_eq_true.mp (List.all_eq_true.mp hit a (ax_mem (by tauto) ha)) b (ax_mem (by tauto) hb))
  · intro i a ha
    by_cases hz: m.neg i = 0
    · exact Or.inr (Or.inr (Or.inl hz))
    have hb: ¬(i = 0 ∨ m.n ≤ i):= by intro he; simp [FTable.neg,he] at hz
    have hi: i < m.n:= by omega
    have rr:= (Bool.and_eq_true_iff.mp (h i hi)).1
    have hit:= (Bool.or_eq_true_iff.mp rr).resolve_left (by simpa using hz)
    exact (m.ok_iff ..).mp (List.all_eq_true.mp hit a (ax_mem (by tauto) ha))

def fTry (m: FTable) (ok: Nat → Bool): Nat → Ns → Bool
  | 0, _ => true
  | k+1, av =>
    let test:= fun i => ok i && fTry m ok k (i :: av)
    av.all fun a => test (m.neg a) && av.all fun b => test (m.bin false a b) && test (m.bin true a b)

theorem eY140 {m: FTable} {ok: Nat → Bool} {P: Nat → Prop} (hp: ∀ i, ok i = true → ¬P i)
    {k: Nat} {av: Nf} (h: APath m.bin m.neg P k av) (l: Ns)
    (hl: av ⊆ l.toFinset) (hok: ∀ i ∈ l, ok i = true) (cert: fTry m ok k l = true): False:= by
  induction h generalizing l with
  | hit hx hw => exact hp _ (hok _ (List.mem_toFinset.mp (hl hx))) hw
  | both ha hb h ih =>
    have ea:= List.all_eq_true.mp cert _ (List.mem_toFinset.mp (hl ha))
    have eb:= List.all_eq_true.mp (Bool.and_eq_true_iff.mp ea).2 _ (List.mem_toFinset.mp (hl hb))
    rename_i kn avn a b op
    have z:= Bool.and_eq_true_iff.mp eb
    have t: ok (m.bin op a b) = true ∧ fTry m ok kn (m.bin op a b :: l) = true:= by
      cases op
      · exact Bool.and_eq_true_iff.mp z.1
      · exact Bool.and_eq_true_iff.mp z.2
    apply ih _ (by simpa using Finset.insert_subset_insert _ hl) _ t.2
    intro i hi; rcases List.mem_cons.mp hi with rfl | hi; exact t.1; exact hok i hi
  | unary ha h ih =>
    have ea:= List.all_eq_true.mp cert _ (List.mem_toFinset.mp (hl ha))
    have t:= Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ea).1
    apply ih _ (by simpa using Finset.insert_subset_insert _ hl) _ t.2
    intro i hi; rcases List.mem_cons.mp hi with rfl | hi; exact t.1; exact hok i hi

def digitsAt: Ns → Nat → Group
  | [],_ => []
  | v::vs,z => (Nat.land z 63,Nat.shiftRight v 1) :: digitsAt vs (Nat.shiftRight z 6)

def patternAt (v f: Nat): Bool:= f.testBit (Nat.shiftRight v 1) == v.testBit 0
def fitsPattern (l: Ns) (f: Nat): Bool:= l.all (fun v => patternAt v f)
def agB (g: Group) (w f: Nat): Bool:= g.all (fun p => w.testBit p.1 == f.testBit p.2)
theorem agB_eq {g: Group} {w f: Nat}: agB g w f = true ↔ ag g w f:= by
  simp [agB,ag]

def scanObs (M T U: Nat): Ns → Nat → Bool
  | [],_ => true
  | v::vs,z => M.testBit (Nat.land z 63) && U.testBit (Nat.shiftRight v 1) &&
      (T.testBit (Nat.land z 63) == v.testBit 0) && scanObs M T U vs (Nat.shiftRight z 6)

theorem eY87 {M T U: Nat} (l: Ns) (z: Nat) (h: scanObs M T U l z = true) :
    (∀ p ∈ digitsAt l z, M.testBit p.1 = true ∧ U.testBit p.2 = true) ∧
    ∀ f, ag (digitsAt l z) T f → fitsPattern l f = true:= by
  induction l generalizing z with
  | nil => simp [digitsAt,fitsPattern]
  | cons a l ih =>
    obtain ⟨⟨⟨hm,hu⟩,ht⟩,htail⟩:= by simpa only [scanObs,Bool.and_eq_true,beq_iff_eq] using h
    obtain ⟨dom,fit⟩:= ih _ htail
    constructor
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact ⟨hm,hu⟩; exact dom _ hp
    · intro f hf; simp only [fitsPattern,List.all_cons,Bool.and_eq_true]
      have hh:= hf _ (List.mem_cons_self (l:=digitsAt l (Nat.shiftRight z 6)))
      exact ⟨by simpa [patternAt,← ht] using hh.symm,fit f (fun p hp => hf p (List.mem_cons_of_mem _ hp))⟩

structure ObsEntry where
  pat: Ns
  allow: Nat

structure ObsModel where
  tab: FTable
  limit: Nat
  column: Nat → Nat
  entry: Nat → ObsEntry
  count: Nat

def ObsModel.colOK (o: ObsModel) (i: Nat): Bool:=
  (o.tab.ax i).all fun f => Nat.ble f o.tab.u && (o.column f).testBit i
def ObsModel.entOK (o: ObsModel) (j: Nat): Bool:=
  let e:= o.entry j
  (List.range (o.tab.u+1)).all fun f =>
    !fitsPattern e.pat f || Nat.beq (Nat.land (o.column f) e.allow) (o.column f)

def obsList (o: ObsModel) (s: NPs):=
  s.map (fun q => digitsAt (o.entry q.1).pat q.2)
def obsAND (o: ObsModel): NPs → Nat → Nat
  | [],x => x
  | q::qs,x => obsAND o qs (Nat.land x (o.entry q.1).allow)
theorem eY134 (o: ObsModel) (l: NPs) (x i: Nat)
    (h: x.testBit i = true) (hh: ∀ q ∈ l, (o.entry q.1).allow.testBit i = true) :
    (obsAND o l x).testBit i = true:= by
  induction l generalizing x with
  | nil => exact h
  | cons q qs ih =>
    apply ih
    · simp [Nat.testBit_land,h,hh q (by simp)]
    · intro p hp; exact hh p (List.mem_cons_of_mem _ hp)

theorem obsImpossible (o: ObsModel) (M T mask: Nat) (l: NPs)
    (hcol: ∀ i < o.limit, o.colOK i = true) (hent: ∀ j < o.count, o.entOK j = true)
    (hscan: l.all (fun q => Nat.blt q.1 o.count && scanObs M T o.tab.u (o.entry q.1).pat q.2) = true)
    (hmask: obsAND o l mask = 0)
    {i: Nat} (hi: i < o.limit) (h0: i ≠ 0) (hok: mask.testBit i = true)
    (hg: fGood (obsList o l) o.tab.u o.tab.item i T): False:= by
  have hit:= eY134 o l mask i hok (by
    intro q hq
    obtain ⟨hq0,hh⟩:= Bool.and_eq_true_iff.mp (List.all_eq_true.mp hscan q hq)
    obtain ⟨f,hf,agree⟩:= hg _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
    have hf':= FTable.ax_mem h0 hf
    obtain ⟨hu,bc⟩:= Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hcol i hi) f hf')
    have fg:= (eY87 _ _ hh).2 f agree
    have er:= List.all_eq_true.mp (hent q.1 (Nat.blt_eq.mp hq0)) f (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.ble_eq.mp hu)))
    simp only [fg,Bool.not_true,Bool.false_or,Nat.beq_eq] at er
    have bit:= congrArg (fun w: Nat => w.testBit i) er
    simpa [Nat.testBit_land,bc] using bit)
  simp [hmask] at hit

def flatB (D: List Group) (U w: Nat): Bool:= D.all (fun g => agB g w 0 || agB g w U)
theorem eY105 {D: List Group} {U w: Nat}: flatB D U w = true ↔ fFlat D U w:= by
  simp only [flatB,fFlat,List.all_eq_true,Bool.or_eq_true,agB_eq]

structure ObsKit where
  model: ObsModel
  init: Ns
  bits: Nat
  depth: Nat

def ObsKit.ok (o: ObsKit) (i: Nat):= Nat.blt i o.model.limit && o.bits.testBit i
structure KitValid (o: ObsKit): Prop where
  hrow: ∀ i < o.model.tab.n, o.model.tab.rowOK i = true
  hcol: ∀ i < o.model.limit, o.model.colOK i = true
  hent: ∀ i < o.model.count, o.model.entOK i = true
  hbase: ∀ i ∈ o.init, o.ok i = true
  hzero: o.bits.testBit 0 = false
  hrun: fTry o.model.tab o.ok o.depth o.init = true

def ObsKit.check (o: ObsKit) (M T k: Nat) (ws: Ws) (l: NPs): Bool:=
  let D:= obsList o.model l
  let U:= o.model.tab.u
  let models:= o.model.tab
  let flat:= flatB D U
  Nat.beq (obsAND o.model l o.bits) 0 && !flat T &&
    (l.all fun q => Nat.blt q.1 o.model.count && scanObs M T U (o.model.entry q.1).pat q.2) &&
    Nat.ble k (o.depth + (ws.filter fun w => flat w.tt).length) &&
    (ws.all fun w => flat w.tt || o.init.any (fun i =>
      D.all (fun g => (models.ax i).any fun f => agB g w.tt f)))

theorem ObsKit.reject {o: ObsKit} (V: KitValid o) {M T k: Nat} {ws: Ws} {l: NPs}
    (wcheck: o.check M T k ws l = true)
    (hnd: (ws.map W.tt).Nodup) {zs: Ns} (hlen: zs.length ≤ k)
    (hr: lTr (bM M) (uM M) T zs (ws.map W.tt).toFinset): False:= by
  let D:= obsList o.model l
  let U:= o.model.tab.u
  let F:= fFlat D U
  letI: DecidablePred F:= fun w => decidable_of_iff (flatB D U w = true) eY105
  obtain ⟨⟨⟨⟨mask,noflat⟩,sc⟩,budget⟩,bank⟩:= by
    simpa only [ObsKit.check,Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',Nat.ble_eq] using wcheck
  have sem:= o.model.tab.sound V.hrow M T D (fun h => by rw [eY105.mpr h] at noflat; contradiction) (by
    intro g hg
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hg
    exact (eY87 _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sc q hq)).2).1)
  have bank': fBank F (fGood D U o.model.tab.item) o.init.toFinset (ws.map W.tt).toFinset:= by
    intro x hx
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hx)
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp bank w hw) with h | h
    · exact Or.inl (eY105.mp h)
    · obtain ⟨i,hi,ok⟩:= List.any_eq_true.mp h
      refine Or.inr ⟨i,List.mem_toFinset.mpr hi,?_⟩
      intro g hg
      obtain ⟨f,hf,hag⟩:= List.any_eq_true.mp (List.all_eq_true.mp ok g hg)
      refine ⟨f,?_,agB_eq.mp hag⟩
      simp only [FTable.ax,List.mem_cons] at hf; unfold FTable.item; tauto
  have same: fNum F (ws.map W.tt).toFinset = (ws.filter fun w => flatB D U w.tt).length:= by
    have eq: ((ws.filter fun w => flatB D U w.tt).map W.tt).toFinset =
        (ws.map W.tt).toFinset.filter F:= by
      ext x; simp only [List.mem_toFinset,List.mem_map,Finset.mem_filter,List.mem_filter,eY105]
      constructor
      · rintro ⟨w,⟨hw,hf⟩,rfl⟩; exact ⟨⟨w,hw,rfl⟩,hf⟩
      · rintro ⟨⟨w,hw,rfl⟩,hf⟩; exact ⟨w,⟨hw,hf⟩,rfl⟩
    have nd:= hnd.sublist (List.Sublist.map W.tt (List.filter_sublist (p:=fun w => flatB D U w.tt) (l:=ws)))
    rw [fNum,← eq,List.toFinset_card_of_nodup nd,List.length_map]
  have h:= liftFamily sem hr bank' (k:=o.depth) (by rw [same]; exact le_trans hlen budget)
  apply eY140 (m:=o.model.tab) (ok:=o.ok) _ h o.init (Finset.Subset.refl _) V.hbase V.hrun
  intro i hi hg
  obtain ⟨hb,hk⟩:= Bool.and_eq_true_iff.mp hi
  apply obsImpossible o.model M T o.bits l V.hcol V.hent sc mask (Nat.blt_eq.mp hb) _ hk hg
  intro e; subst i; rw [V.hzero] at hk; contradiction

def t2f (i: Nat): Ns:= (if Nat.ble i 10 then (if Nat.ble i 4 then (if Nat.ble i 1 then (if Nat.ble i 0 then [] else [10]) else (if Nat.ble i 2 then [12] else (if Nat.ble i 3 then [5] else [3]))) else (if Nat.ble i 7 then (if Nat.ble i 5 then [8,10,12] else (if Nat.ble i 6 then [10,12,14] else [2,3,10])) else (if Nat.ble i 8 then [3,10,11] else (if Nat.ble i 9 then [3,12] else [5,10])))) else (if Nat.ble i 16 then (if Nat.ble i 13 then (if Nat.ble i 11 then [4,5,12] else (if Nat.ble i 12 then [5,12,13] else [3,5,7])) else (if Nat.ble i 14 then [8,10,12,14] else (if Nat.ble i 15 then [1,3,5] else [2,3,10,11]))) else (if Nat.ble i 19 then (if Nat.ble i 17 then [2,3,4,5,7,8,10,12] else (if Nat.ble i 18 then [1,2,3,4,5,10,12,14] else [3,5,7,8,10,11,12,13])) else (if Nat.ble i 20 then [1,3,5,10,11,12,13,14] else (if Nat.ble i 21 then [4,5,12,13] else [1,3,5,7])))))
def t20 (i: Nat): Nat:= (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0x0 else 0x49d19c55181dc53a8a1) else (if Nat.ble i 2 then 0x24e8d5714ce2e2a562 else 0x2ab50000945e3)) else (if Nat.ble i 5 then (if Nat.ble i 4 then 0x1303ca24 else 0x1d100000001c5) else (if Nat.ble i 6 then 0x24e000000000e else 0x7))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then 0x10 else 0x9) else (if Nat.ble i 10 then 0xa else 0xb)) else (if Nat.ble i 13 then (if Nat.ble i 12 then 0x15 else 0x16) else (if Nat.ble i 14 then 0xe else 0xf))))
def t21 (i: Nat): Nat:= (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0x0 else 0x51d3a4954440ce428c1) else (if Nat.ble i 2 then 0x28e9b2b44d24672582 else 0x19550000a4da3)) else (if Nat.ble i 5 then (if Nat.ble i 4 then 0x12885264 else 0x1d300000001ce) else (if Nat.ble i 6 then 0x28e0000000006 else 0x10))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then 0x8 else 0x9) else (if Nat.ble i 10 then 0xa else 0x15)) else (if Nat.ble i 13 then (if Nat.ble i 12 then 0xc else 0xd) else (if Nat.ble i 14 then 0xe else 0x16))))
def t2i (i: Nat): Nat:= (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0 else 3) else (if Nat.ble i 2 then 4 else 1)) else (if Nat.ble i 5 then (if Nat.ble i 4 then 2 else 13) else (if Nat.ble i 6 then 15 else 12))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then 11 else 9) else (if Nat.ble i 10 then 10 else 8)) else (if Nat.ble i 13 then (if Nat.ble i 12 then 7 else 5) else (if Nat.ble i 14 then 22 else 6))))
def t2 : FTable:= ⟨15,16,t2f,(fun d => if d then t21 else t20),t2i,5,31⟩
theorem t2r0: (((List.range 16).drop 0).take 8).all t2.rowOK = true:= by decide +kernel
theorem t2r8: ((List.range 16).drop 8).all t2.rowOK = true:= by decide +kernel
theorem t2oks: (List.range 16).all t2.rowOK = true:= (eY4 (List.range 16) t2.rowOK 8 t2r0 t2r8)
def t2ok1 (i: Nat): Bool:= Nat.testBit 0x7e i
theorem t2k1: fTry t2 t2ok1 1 [1,2] = true:= by decide +kernel
def t2ok2 (i: Nat): Bool:= Nat.testBit 0xfffe i
theorem t2k2: fTry t2 t2ok2 2 [1,2] = true:= by decide +kernel
def t2ok3 (i: Nat): Bool:= Nat.testBit 0x7ffffe i
theorem t2k3: fTry t2 t2ok3 3 [1,2] = true:= by decide +kernel

def s3f (i: Nat): Ns:= (if Nat.ble i 55 then (if Nat.ble i 27 then (if Nat.ble i 13 then (if Nat.ble i 6 then (if Nat.ble i 2 then (if Nat.ble i 0 then [] else (if Nat.ble i 1 then [170] else [204])) else (if Nat.ble i 4 then (if Nat.ble i 3 then [240] else [85]) else (if Nat.ble i 5 then [51] else [136,170,204]))) else (if Nat.ble i 9 then (if Nat.ble i 7 then [170,204,238] else (if Nat.ble i 8 then [15] else [160,170,240])) else (if Nat.ble i 11 then (if Nat.ble i 10 then [170,240,250] else [192,204,240]) else (if Nat.ble i 12 then [204,240,252] else [10,15,170])))) else (if Nat.ble i 20 then (if Nat.ble i 16 then (if Nat.ble i 14 then [15,170,175] else (if Nat.ble i 15 then [12,15,204] else [15,204,207])) else (if Nat.ble i 18 then (if Nat.ble i 17 then [15,240] else [34,51,170]) else (if Nat.ble i 19 then [51,170,187] else [51,204]))) else (if Nat.ble i 23 then (if Nat.ble i 21 then [48,51,240] else (if Nat.ble i 22 then [51,240,243] else [85,170])) else (if Nat.ble i 25 then (if Nat.ble i 24 then [68,85,204] else [85,204,221]) else (if Nat.ble i 26 then [80,85,240] else [85,240,245]))))) else (if Nat.ble i 41 then (if Nat.ble i 34 then (if Nat.ble i 30 then (if Nat.ble i 28 then [51,85,119] else (if Nat.ble i 29 then [136,170,204,238] else [128,136,160,170,192,204,240])) else (if Nat.ble i 32 then (if Nat.ble i 31 then [136,170,204,240,248,250,252] else [17,51,85]) else (if Nat.ble i 33 then [160,170,192,204,224,238,240] else [170,204,238,240,250,252,254]))) else (if Nat.ble i 37 then (if Nat.ble i 35 then [15,85,95] else (if Nat.ble i 36 then [160,170,240,250] else [160,170,204,236,238,240,252])) else (if Nat.ble i 39 then (if Nat.ble i 38 then [15,51,63] else [170,192,204,234,238,240,250]) else (if Nat.ble i 40 then [192,204,240,252] else [5,15,85])))) else (if Nat.ble i 48 then (if Nat.ble i 44 then (if Nat.ble i 42 then [136,170,192,200,204,240,250] else (if Nat.ble i 43 then [3,15,51] else [136,160,168,170,204,240,252])) else (if Nat.ble i 46 then (if Nat.ble i 45 then [10,15,170,175] else [8,10,12,15,136,170,204]) else (if Nat.ble i 47 then [10,15,170,204,206,207,238] else [10,15,80,85,95,160,170,240]))) else (if Nat.ble i 51 then (if Nat.ble i 49 then [5,10,15,80,85,170,240,250] else (if Nat.ble i 50 then [12,15,136,140,170,175,204] else [15,170,175,204,207,238,239])) else (if Nat.ble i 53 then (if Nat.ble i 52 then [15,85,95,160,170,175,240,245] else [5,15,85,170,175,240,245,250]) else (if Nat.ble i 54 then [12,15,204,207] else [12,15,170,174,175,204,238])))))) else (if Nat.ble i 83 then (if Nat.ble i 69 then (if Nat.ble i 62 then (if Nat.ble i 58 then (if Nat.ble i 56 then [12,15,48,51,63,192,204,240] else (if Nat.ble i 57 then [3,12,15,48,51,204,240,252] else [15,136,143,170,175,204,207])) else (if Nat.ble i 60 then (if Nat.ble i 59 then [10,15,136,138,170,204,207] else [15,51,63,192,204,207,240,243]) else (if Nat.ble i 61 then [3,15,51,204,207,240,243,252] else [10,12,14,15,170,204,238]))) else (if Nat.ble i 65 then (if Nat.ble i 63 then [34,51,170,187] else (if Nat.ble i 64 then [34,51,68,85,119,136,170,204] else [17,34,51,68,85,170,204,238])) else (if Nat.ble i 67 then (if Nat.ble i 66 then [32,34,48,51,160,170,240] else [34,51,170,240,242,243,250]) else (if Nat.ble i 68 then [51,85,119,136,170,187,204,221] else [17,51,85,170,187,204,221,238])))) else (if Nat.ble i 76 then (if Nat.ble i 72 then (if Nat.ble i 70 then [48,51,160,170,176,187,240] else (if Nat.ble i 71 then [51,170,187,240,243,250,251] else [48,51,240,243])) else (if Nat.ble i 74 then (if Nat.ble i 73 then [48,51,170,186,187,240,250] else [51,160,170,179,187,240,243]) else (if Nat.ble i 75 then [34,51,160,162,170,240,243] else [34,48,50,51,170,240,250]))) else (if Nat.ble i 79 then (if Nat.ble i 77 then [3,15,51,63] else (if Nat.ble i 78 then [2,3,10,15,34,51,170] else [3,15,51,170,171,175,187])) else (if Nat.ble i 81 then (if Nat.ble i 80 then [10,15,34,42,51,63,170] else [15,51,63,170,175,187,191]) else (if Nat.ble i 82 then [68,85,204,221] else [64,68,80,85,192,204,240]))))) else (if Nat.ble i 97 then (if Nat.ble i 90 then (if Nat.ble i 86 then (if Nat.ble i 84 then [68,85,204,240,244,245,252] else (if Nat.ble i 85 then [80,85,192,204,208,221,240] else [85,204,221,240,245,252,253])) else (if Nat.ble i 88 then (if Nat.ble i 87 then [80,85,240,245] else [80,85,204,220,221,240,252]) else (if Nat.ble i 89 then [85,192,204,213,221,240,245] else [68,85,192,196,204,240,245]))) else (if Nat.ble i 93 then (if Nat.ble i 91 then [68,80,84,85,204,240,252] else (if Nat.ble i 92 then [5,15,85,95] else [4,5,12,15,68,85,204])) else (if Nat.ble i 95 then (if Nat.ble i 94 then [5,15,85,204,205,207,221] else [17,51,85,119]) else (if Nat.ble i 96 then [16,17,48,51,80,85,240] else [17,51,85,240,241,243,245])))) else (if Nat.ble i 104 then (if Nat.ble i 100 then (if Nat.ble i 98 then [12,15,68,76,85,95,204] else (if Nat.ble i 99 then [15,85,95,204,207,221,223] else [48,51,80,85,112,119,240])) else (if Nat.ble i 102 then (if Nat.ble i 101 then [51,85,119,240,243,245,247] else [128,136,160,168,170,192,200,204,224,234,236,238,240,248,250,252]) else (if Nat.ble i 103 then [136,160,168,170,192,200,204,224,234,236,238,240,248,250,252,254] else [15,51,63,85,95,119,127]))) else (if Nat.ble i 107 then (if Nat.ble i 105 then [3,5,7,15,51,85,119] else (if Nat.ble i 106 then [15,17,31,51,63,85,95] else [1,3,5,15,17,51,85])) else (if Nat.ble i 109 then (if Nat.ble i 108 then [3,15,17,19,51,85,95] else [5,15,17,21,51,63,85]) else (if Nat.ble i 110 then [5,15,51,55,63,85,119] else [3,15,51,85,87,95,119])))))))
def s30 (i: Nat): Nat:= (if Nat.ble i 21 then (if Nat.ble i 10 then (if Nat.ble i 4 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0x0 else 0x593b331cd9a86648c33e68398f1d80d1844805e5c280fc93076b968d58792091a743122e24301) else (if Nat.ble i 2 then 0x199caabaa3338cd9b167cd0731e3b02d53a46203c705224070d87b25ca05aa3c3ce862860582 else (if Nat.ble i 3 then 0x3339ccc54667199230ce870663d9b25735569b09055c468445e3868c140b48248a13c54d03 else 0xae6a9182e000000000000000005ba6c58298301004))) else (if Nat.ble i 7 then (if Nat.ble i 5 then 0x241528fc900000000072e26425706005 else (if Nat.ble i 6 then 0x331e3b000000000000000000000000000198f663cb8e86 else 0xcf9a08000740000000000000000000000000003366cd99f1d)) else (if Nat.ble i 8 then 0x8b61eb46b970c5808 else (if Nat.ble i 9 then 0x6648c00000000f000000000000000000000000000000cc79209 else 0x666200000009006700000000000000000000000000000000000019b324)))) else (if Nat.ble i 15 then (if Nat.ble i 12 then (if Nat.ble i 11 then 0x1466700000000000003c00000000000000000000000000000140b else 0x6672000280000000019c00000000000000000000000000000000000028) else (if Nat.ble i 13 then 0xd else (if Nat.ble i 14 then 0x2d else 0xf))) else (if Nat.ble i 18 then (if Nat.ble i 16 then 0x36 else (if Nat.ble i 17 then 0x11 else 0x12)) else (if Nat.ble i 19 then 0x3f else (if Nat.ble i 20 then 0x14 else 0x15))))) else (if Nat.ble i 32 then (if Nat.ble i 26 then (if Nat.ble i 23 then (if Nat.ble i 22 then 0x48 else 0x17) else (if Nat.ble i 24 then 0x18 else (if Nat.ble i 25 then 0x52 else 0x1a))) else (if Nat.ble i 29 then (if Nat.ble i 27 then 0x57 else (if Nat.ble i 28 then 0x5f else 0x1d)) else (if Nat.ble i 30 then 0x1e else (if Nat.ble i 31 then 0x66 else 0x20)))) else (if Nat.ble i 38 then (if Nat.ble i 35 then (if Nat.ble i 33 then 0x66 else (if Nat.ble i 34 then 0x67 else 0x5c)) else (if Nat.ble i 36 then 0x24 else (if Nat.ble i 37 then 0x66 else 0x4d))) else (if Nat.ble i 41 then (if Nat.ble i 39 then 0x66 else (if Nat.ble i 40 then 0x28 else 0x29)) else (if Nat.ble i 42 then 0x66 else (if Nat.ble i 43 then 0x2b else 0x66))))))
def s31 (i: Nat): Nat:= (if Nat.ble i 21 then (if Nat.ble i 10 then (if Nat.ble i 4 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0x0 else 0xcf3f335ce9e8e748d11668b9f31d88d58c5825e3c98a4dfb566dc72d449c5241c1ce932e28381) else (if Nat.ble i 2 then 0x199ee7bca33bc4b9f1a2cd173e63b12b58334a2bd72522c17a41b335e314224a4039d2864602 else (if Nat.ble i 3 then 0x333dccd5467799d234459f09fcd9f29baf5aa352d21ec78645eb96ac462814908a23e58d83 else 0x375ccd22e0000000000000000056b2d5a238b10e04))) else (if Nat.ble i 7 then (if Nat.ble i 5 then 0xb48284df8000000007af23ca4d16205 else (if Nat.ble i 6 then 0x33e63b10000000000000000000000000019f367cce8e9d else 0x459e28000740000000000000000000000000001167459d987)) else (if Nat.ble i 8 then 0x8906c396bd78d5a08 else (if Nat.ble i 9 then 0x6748d000000033000000000000000000000000000000cf99224 else 0x676a00000009002200000000000000000000000000000000000008b38a)))) else (if Nat.ble i 15 then (if Nat.ble i 12 then (if Nat.ble i 11 then 0x146778000000000000cc000000000000000000000000000001428 else 0x677a00028000000000880000000000000000000000000000000000000c) else (if Nat.ble i 13 then 0x2d else (if Nat.ble i 14 then 0xe else 0x36))) else (if Nat.ble i 18 then (if Nat.ble i 16 then 0x10 else (if Nat.ble i 17 then 0x11 else 0x3f)) else (if Nat.ble i 19 then 0x13 else (if Nat.ble i 20 then 0x14 else 0x48))))) else (if Nat.ble i 32 then (if Nat.ble i 26 then (if Nat.ble i 23 then (if Nat.ble i 22 then 0x16 else 0x17) else (if Nat.ble i 24 then 0x52 else (if Nat.ble i 25 then 0x19 else 0x57))) else (if Nat.ble i 29 then (if Nat.ble i 27 then 0x1b else (if Nat.ble i 28 then 0x1c else 0x1d)) else (if Nat.ble i 30 then 0x66 else (if Nat.ble i 31 then 0x67 else 0x5f)))) else (if Nat.ble i 38 then (if Nat.ble i 35 then (if Nat.ble i 33 then 0x67 else (if Nat.ble i 34 then 0x22 else 0x23)) else (if Nat.ble i 36 then 0x24 else (if Nat.ble i 37 then 0x67 else 0x26))) else (if Nat.ble i 41 then (if Nat.ble i 39 then 0x67 else (if Nat.ble i 40 then 0x28 else 0x5c)) else (if Nat.ble i 42 then 0x67 else (if Nat.ble i 43 then 0x4d else 0x67))))))
def s3i (i: Nat): Nat:= (if Nat.ble i 21 then (if Nat.ble i 10 then (if Nat.ble i 4 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0 else 4) else (if Nat.ble i 2 then 5 else (if Nat.ble i 3 then 8 else 1))) else (if Nat.ble i 7 then (if Nat.ble i 5 then 2 else (if Nat.ble i 6 then 28 else 32)) else (if Nat.ble i 8 then 3 else (if Nat.ble i 9 then 35 else 41)))) else (if Nat.ble i 15 then (if Nat.ble i 12 then (if Nat.ble i 11 then 38 else 43) else (if Nat.ble i 13 then 27 else (if Nat.ble i 14 then 26 else 22))) else (if Nat.ble i 18 then (if Nat.ble i 16 then 21 else (if Nat.ble i 17 then 17 else 25)) else (if Nat.ble i 19 then 24 else (if Nat.ble i 20 then 20 else 16))))) else (if Nat.ble i 32 then (if Nat.ble i 26 then (if Nat.ble i 23 then (if Nat.ble i 22 then 15 else 23) else (if Nat.ble i 24 then 19 else (if Nat.ble i 25 then 18 else 14))) else (if Nat.ble i 29 then (if Nat.ble i 27 then 13 else (if Nat.ble i 28 then 6 else 95)) else (if Nat.ble i 30 then 104 else (if Nat.ble i 31 then 105 else 7)))) else (if Nat.ble i 38 then (if Nat.ble i 35 then (if Nat.ble i 33 then 106 else (if Nat.ble i 34 then 107 else 9)) else (if Nat.ble i 36 then 92 else (if Nat.ble i 37 then 108 else 11))) else (if Nat.ble i 41 then (if Nat.ble i 39 then 109 else (if Nat.ble i 40 then 77 else 10)) else (if Nat.ble i 42 then 110 else (if Nat.ble i 43 then 12 else 111))))))
def s3 : FTable:= ⟨255,45,s3f,(fun d => if d then s31 else s30),s3i,7,127⟩
theorem s3r0: (((List.range 45).drop 0).take 8).all s3.rowOK = true:= by decide +kernel
theorem s3r8: (((List.range 45).drop 8).take 8).all s3.rowOK = true:= by decide +kernel
theorem s3r16: (((List.range 45).drop 16).take 8).all s3.rowOK = true:= by decide +kernel
theorem s3r24: (((List.range 45).drop 24).take 8).all s3.rowOK = true:= by decide +kernel
theorem s3r32: (((List.range 45).drop 32).take 8).all s3.rowOK = true:= by decide +kernel
theorem s3r40: ((List.range 45).drop 40).all s3.rowOK = true:= by decide +kernel
theorem s3oks: (List.range 45).all s3.rowOK = true:= (eY4 (List.range 45) s3.rowOK 8 s3r0 (eY2 (List.range 45) s3.rowOK 8 8 s3r8 (eY2 (List.range 45) s3.rowOK 16 8 s3r16 (eY2 (List.range 45) s3.rowOK 24 8 s3r24 (eY2 (List.range 45) s3.rowOK 32 8 s3r32 s3r40)))))

def obs2col (i: Nat): Nat:= (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0x7fffff else 0x548000) else (if Nat.ble i 2 then 0x70080 else 0x5fa390)) else (if Nat.ble i 5 then (if Nat.ble i 4 then 0x260800 else 0x7ebc08) else (if Nat.ble i 6 then 0x0 else 0x4a2000))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then 0xa4020 else 0x0) else (if Nat.ble i 10 then 0x1f45e2 else 0x190100)) else (if Nat.ble i 13 then (if Nat.ble i 12 then 0x3e5a64 else 0x381000) else (if Nat.ble i 14 then 0x144040 else 0x7fffff))))
def obs2ent (i: Nat): ObsEntry:= (if Nat.ble i 2 then (if Nat.ble i 0 then ⟨[0,3,5],0x144040⟩ else (if Nat.ble i 1 then ⟨[0,3,6],0x70080⟩ else ⟨[1,2],0x7ebc08⟩)) else (if Nat.ble i 4 then (if Nat.ble i 3 then ⟨[1,2,7],0x381000⟩ else ⟨[1,4],0x5fa390⟩) else (if Nat.ble i 5 then ⟨[2,4,7],0xa4020⟩ else ⟨[3,5,6],0x4a2000⟩)))
def obs2: ObsModel:= ⟨t2,23,obs2col,obs2ent,7⟩
theorem obs2colsb0: (((List.range 23).drop 0).take 12).all obs2.colOK = true:= by decide +kernel
theorem obs2colsb12: ((List.range 23).drop 12).all obs2.colOK = true:= by decide +kernel
theorem obs2cols: (List.range 23).all obs2.colOK = true:= (eY4 (List.range 23) obs2.colOK 12 obs2colsb0 obs2colsb12)
theorem obs2entsb0: (((List.range 7).drop 0).take 4).all obs2.entOK = true:= by decide +kernel
theorem obs2entsb4: ((List.range 7).drop 4).all obs2.entOK = true:= by decide +kernel
theorem obs2ents: (List.range 7).all obs2.entOK = true:= (eY4 (List.range 7) obs2.entOK 4 obs2entsb0 obs2entsb4)
def k2d1: ObsKit:= ⟨obs2,[1,2],0x7e,1⟩
theorem k2d1run: fTry t2 k2d1.ok 1 [1,2] = true:= by decide +kernel
theorem k2d1valid: KitValid k2d1:= by
  constructor
  · intro i hi; exact List.all_eq_true.mp t2oks i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs2cols i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs2ents i (List.mem_range.mpr hi)
  · have h: k2d1.init.all k2d1.ok = true:= by decide +kernel
    exact List.all_eq_true.mp h
  · decide +kernel
  · exact k2d1run
def k2d2: ObsKit:= ⟨obs2,[1,2],0xfffe,2⟩
theorem k2d2run: fTry t2 k2d2.ok 2 [1,2] = true:= by decide +kernel
theorem k2d2valid: KitValid k2d2:= by
  constructor
  · intro i hi; exact List.all_eq_true.mp t2oks i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs2cols i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs2ents i (List.mem_range.mpr hi)
  · have h: k2d2.init.all k2d2.ok = true:= by decide +kernel
    exact List.all_eq_true.mp h
  · decide +kernel
  · exact k2d2run
def k2d3: ObsKit:= ⟨obs2,[1,2],0x7ffffe,3⟩
theorem k2d3run: fTry t2 k2d3.ok 3 [1,2] = true:= by decide +kernel
theorem k2d3valid: KitValid k2d3:= by
  constructor
  · intro i hi; exact List.all_eq_true.mp t2oks i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs2cols i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs2ents i (List.mem_range.mpr hi)
  · have h: k2d3.init.all k2d3.ok = true:= by decide +kernel
    exact List.all_eq_true.mp h
  · decide +kernel
  · exact k2d3run
def obs3col (i: Nat): Nat:= (if Nat.ble i 127 then (if Nat.ble i 63 then (if Nat.ble i 31 then (if Nat.ble i 15 then (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then 0xffffffffffffffffffffffffffff else 0x800000000000000000000000000) else (if Nat.ble i 2 then 0x40000000000000000000 else 0x9a000000e0002200080000000000)) else (if Nat.ble i 5 then (if Nat.ble i 4 then 0x200000000000000000000000 else 0x6a00700000000022020000000000) else (if Nat.ble i 6 then 0x0 else 0x200000000000000000000000000))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then 0x400000000000 else 0x0) else (if Nat.ble i 10 then 0x140004803e00000002000 else 0x0)) else (if Nat.ble i 13 then (if Nat.ble i 12 then 0x42000000043c4400000008000 else 0x0) else (if Nat.ble i 14 then 0x4000000000000000 else 0xff0c7003e0007fffea480003e100)))) else (if Nat.ble i 23 then (if Nat.ble i 19 then (if Nat.ble i 17 then (if Nat.ble i 16 then 0x1000000000000000000000000 else 0x3c03800000220000000100000000) else (if Nat.ble i 18 then 0x0 else 0x1000000000000000000000000000)) else (if Nat.ble i 21 then (if Nat.ble i 20 then 0x0 else 0x2000000000000000000000000000) else 0x0)) else (if Nat.ble i 27 then 0x0 else (if Nat.ble i 29 then 0x0 else (if Nat.ble i 30 then 0x0 else 0x400000000000000000000000000))))) else (if Nat.ble i 47 then (if Nat.ble i 39 then (if Nat.ble i 35 then (if Nat.ble i 33 then (if Nat.ble i 32 then 0x40000000000000000 else 0x0) else (if Nat.ble i 34 then 0x1580f8000000000040000 else 0x0)) else 0x0) else (if Nat.ble i 43 then (if Nat.ble i 41 then 0x0 else (if Nat.ble i 42 then 0x100000000000000000000 else 0x0)) else 0x0)) else (if Nat.ble i 55 then (if Nat.ble i 51 then (if Nat.ble i 49 then (if Nat.ble i 48 then 0x11000013440300000000200000 else 0x0) else (if Nat.ble i 50 then 0x10000000000000000000 else 0xff338003ffffb3000841107c0020)) else (if Nat.ble i 53 then 0x0 else (if Nat.ble i 54 then 0x0 else 0x4000000000000000000000000000))) else (if Nat.ble i 59 then 0x0 else (if Nat.ble i 61 then 0x0 else (if Nat.ble i 62 then 0x0 else 0x6500000320001100004000000000)))))) else (if Nat.ble i 95 then (if Nat.ble i 79 then (if Nat.ble i 71 then (if Nat.ble i 67 then (if Nat.ble i 65 then (if Nat.ble i 64 then 0x800000000000000000000 else 0x0) else 0x0) else (if Nat.ble i 69 then (if Nat.ble i 68 then 0x42c1c00030000000001000000 else 0x0) else 0x0)) else (if Nat.ble i 75 then 0x0 else (if Nat.ble i 77 then (if Nat.ble i 76 then 0x4000000000000000000000000 else 0x0) else 0x0))) else (if Nat.ble i 87 then (if Nat.ble i 83 then (if Nat.ble i 81 then (if Nat.ble i 80 then 0x1109a800000003000004000000 else 0x0) else 0x0) else (if Nat.ble i 85 then (if Nat.ble i 84 then 0x80000000000000000000000 else 0xff3ffffc0033003302091f800010) else (if Nat.ble i 86 then 0x0 else 0x8000000000000000000000000000))) else (if Nat.ble i 91 then 0x0 else (if Nat.ble i 93 then 0x0 else (if Nat.ble i 94 then 0x0 else 0x950c100000000011000800000000))))) else (if Nat.ble i 111 then 0x0 else (if Nat.ble i 119 then (if Nat.ble i 115 then (if Nat.ble i 113 then (if Nat.ble i 112 then 0x10000000000000000000000000 else 0x0) else 0x0) else (if Nat.ble i 117 then 0x0 else (if Nat.ble i 118 then 0x0 else 0xc330800000110000000010000000))) else (if Nat.ble i 123 then 0x0 else (if Nat.ble i 125 then 0x0 else (if Nat.ble i 126 then 0x0 else 0x100000000000000000000000000))))))) else (if Nat.ble i 191 then (if Nat.ble i 159 then (if Nat.ble i 143 then (if Nat.ble i 135 then (if Nat.ble i 131 then (if Nat.ble i 129 then (if Nat.ble i 128 then 0x40000000000000000040000000 else 0x0) else 0x0) else 0x0) else (if Nat.ble i 139 then (if Nat.ble i 137 then (if Nat.ble i 136 then 0xc0000000110c045400e0000040 else 0x0) else (if Nat.ble i 138 then 0x800000000000000 else 0x0)) else (if Nat.ble i 141 then (if Nat.ble i 140 then 0x4000000000000 else 0x0) else (if Nat.ble i 142 then 0x0 else 0x400000000000000)))) else 0x0) else (if Nat.ble i 175 then (if Nat.ble i 167 then (if Nat.ble i 163 then (if Nat.ble i 161 then (if Nat.ble i 160 then 0xc000000c440011103240000200 else 0x0) else (if Nat.ble i 162 then 0x8000000000000000000 else 0x0)) else 0x0) else (if Nat.ble i 171 then (if Nat.ble i 169 then (if Nat.ble i 168 then 0xc0000000000000100000000000 else 0x0) else (if Nat.ble i 170 then 0xc00003deffccbff4b6e08c66c2 else 0x80000000000000000000)) else (if Nat.ble i 173 then 0x0 else (if Nat.ble i 174 then 0x80000000000000 else 0x2800004bc200000004000)))) else (if Nat.ble i 183 then (if Nat.ble i 179 then (if Nat.ble i 177 then (if Nat.ble i 176 then 0x400000000000000000 else 0x0) else (if Nat.ble i 178 then 0x0 else 0x4000000000000000000)) else 0x0) else (if Nat.ble i 187 then (if Nat.ble i 185 then 0x0 else (if Nat.ble i 186 then 0x2000000000000000000 else 0x286f08000000000080000)) else (if Nat.ble i 189 then 0x0 else (if Nat.ble i 190 then 0x0 else 0x200000000000000000000)))))) else (if Nat.ble i 223 then (if Nat.ble i 207 then (if Nat.ble i 199 then (if Nat.ble i 195 then (if Nat.ble i 193 then (if Nat.ble i 192 then 0xc0062800001100058240000800 else 0x0) else 0x0) else (if Nat.ble i 197 then (if Nat.ble i 196 then 0x40000000000000000000000 else 0x0) else 0x0)) else (if Nat.ble i 203 then (if Nat.ble i 201 then (if Nat.ble i 200 then 0xc0000000000000040000000000 else 0x0) else 0x0) else (if Nat.ble i 205 then (if Nat.ble i 204 then 0xcc6f7c00337fccd5a6e31198c4 else 0x400000000000000000000000) else (if Nat.ble i 206 then 0x800000000000 else 0x8400000003c48800000010000)))) else (if Nat.ble i 215 then (if Nat.ble i 211 then (if Nat.ble i 209 then (if Nat.ble i 208 then 0x2000000000000000000000 else 0x0) else 0x0) else (if Nat.ble i 213 then (if Nat.ble i 212 then 0x0 else 0x20000000000000000000000) else 0x0)) else (if Nat.ble i 219 then 0x0 else (if Nat.ble i 221 then (if Nat.ble i 220 then 0x10000000000000000000000 else 0x8436400300000000002000000) else (if Nat.ble i 222 then 0x0 else 0x8000000000000000000000000))))) else (if Nat.ble i 239 then (if Nat.ble i 231 then (if Nat.ble i 227 then (if Nat.ble i 225 then (if Nat.ble i 224 then 0xc0000000000000000200000000 else 0x0) else 0x0) else 0x0) else (if Nat.ble i 235 then (if Nat.ble i 233 then 0x0 else (if Nat.ble i 234 then 0xc0000000000000008000000000 else 0x0)) else (if Nat.ble i 237 then (if Nat.ble i 236 then 0xc0000000000000002000000000 else 0x0) else (if Nat.ble i 238 then 0xc000000022408880a620000080 else 0x8000000000000)))) else (if Nat.ble i 247 then (if Nat.ble i 243 then (if Nat.ble i 241 then (if Nat.ble i 240 then 0xf30ff81fcc333315b6cc621e08 else 0x2000000000000000000000000) else (if Nat.ble i 242 then 0x80000000000000000 else 0x2200000d883000000000400000)) else (if Nat.ble i 245 then (if Nat.ble i 244 then 0x1000000000000000000000 else 0x2206d000000030000008000000) else (if Nat.ble i 246 then 0x0 else 0x20000000000000000000000000))) else (if Nat.ble i 251 then (if Nat.ble i 249 then (if Nat.ble i 248 then 0xc0000000000000000080000000 else 0x0) else (if Nat.ble i 250 then 0xc0000012880022049480000400 else 0x800000000000000000)) else (if Nat.ble i 253 then (if Nat.ble i 252 then 0xc0095000002200112480001000 else 0x4000000000000000000000) else (if Nat.ble i 254 then 0x80000000000000000400000000 else 0xffffffffffffffffffffffffffff))))))))
def obs3ent (i: Nat): ObsEntry:= (if Nat.ble i 8 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then ⟨[0,3,5,9],0x80000000000000000400000000⟩ else ⟨[0,3,9],0xc0000012880022049480000400⟩) else (if Nat.ble i 2 then ⟨[0,5,9],0xc0095000002200112480001000⟩ else ⟨[0,7,11],0xc00953deffeebff5b6e08c76c2⟩)) else (if Nat.ble i 5 then (if Nat.ble i 4 then ⟨[1,2,8],0x6a00700000000022020000000000⟩ else ⟨[1,2,11],0x2206d000000030000008000000⟩) else (if Nat.ble i 6 then ⟨[1,6],0xff3fffffffffb3330a491ffc0030⟩ else (if Nat.ble i 7 then ⟨[1,10],0xff3fffffe0337fffea491f83e110⟩ else ⟨[2,7],0xcc6f7c00337fccd5a6e31198c4⟩)))) else (if Nat.ble i 12 then (if Nat.ble i 10 then (if Nat.ble i 9 then ⟨[2,7,11,12],0xc0000000000000100000000000⟩ else ⟨[2,11,12],0xd100001f440311103240200200⟩) else (if Nat.ble i 11 then ⟨[2,11,14],0x11000013440300000000200000⟩ else ⟨[3,4,9],0xfff38003ffffb3220cd5907c0420⟩)) else (if Nat.ble i 14 then (if Nat.ble i 13 then ⟨[3,6,8,15],0x8000000000000000000⟩ else ⟨[3,6,10,13],0x8000000000000000000000000000⟩) else (if Nat.ble i 15 then ⟨[4,7,10,13],0xc0000000000000040000000000⟩ else (if Nat.ble i 16 then ⟨[4,10,13],0xd10fa800001103058244000800⟩ else ⟨[6,10,15],0xc0062800001100058240000800⟩)))))
def obs3: ObsModel:= ⟨s3,112,obs3col,obs3ent,18⟩
theorem obs3colsb0: (((List.range 112).drop 0).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb12: (((List.range 112).drop 12).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb24: (((List.range 112).drop 24).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb36: (((List.range 112).drop 36).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb48: (((List.range 112).drop 48).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb60: (((List.range 112).drop 60).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb72: (((List.range 112).drop 72).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb84: (((List.range 112).drop 84).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb96: (((List.range 112).drop 96).take 12).all obs3.colOK = true:= by decide +kernel
theorem obs3colsb108: ((List.range 112).drop 108).all obs3.colOK = true:= by decide +kernel
theorem obs3cols: (List.range 112).all obs3.colOK = true:= (eY4 (List.range 112) obs3.colOK 12 obs3colsb0 (eY2 (List.range 112) obs3.colOK 12 12 obs3colsb12 (eY2 (List.range 112) obs3.colOK 24 12 obs3colsb24 (eY2 (List.range 112) obs3.colOK 36 12 obs3colsb36 (eY2 (List.range 112) obs3.colOK 48 12 obs3colsb48 (eY2 (List.range 112) obs3.colOK 60 12 obs3colsb60 (eY2 (List.range 112) obs3.colOK 72 12 obs3colsb72 (eY2 (List.range 112) obs3.colOK 84 12 obs3colsb84 (eY2 (List.range 112) obs3.colOK 96 12 obs3colsb96 obs3colsb108)))))))))
theorem obs3entsb0: (((List.range 18).drop 0).take 4).all obs3.entOK = true:= by decide +kernel
theorem obs3entsb4: (((List.range 18).drop 4).take 4).all obs3.entOK = true:= by decide +kernel
theorem obs3entsb8: (((List.range 18).drop 8).take 4).all obs3.entOK = true:= by decide +kernel
theorem obs3entsb12: (((List.range 18).drop 12).take 4).all obs3.entOK = true:= by decide +kernel
theorem obs3entsb16: ((List.range 18).drop 16).all obs3.entOK = true:= by decide +kernel
theorem obs3ents: (List.range 18).all obs3.entOK = true:= (eY4 (List.range 18) obs3.entOK 4 obs3entsb0 (eY2 (List.range 18) obs3.entOK 4 4 obs3entsb4 (eY2 (List.range 18) obs3.entOK 8 4 obs3entsb8 (eY2 (List.range 18) obs3.entOK 12 4 obs3entsb12 obs3entsb16))))
def k3d2: ObsKit:= ⟨obs3,[1,2,3],0x1ffffffffffe,2⟩
theorem k3d2run: fTry s3 k3d2.ok 2 [1,2,3] = true:= by decide +kernel
theorem k3d2valid: KitValid k3d2:= by
  constructor
  · intro i hi; exact List.all_eq_true.mp s3oks i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs3cols i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs3ents i (List.mem_range.mpr hi)
  · have h: k3d2.init.all k3d2.ok = true:= by decide +kernel
    exact List.all_eq_true.mp h
  · decide +kernel
  · exact k3d2run
def k3d3: ObsKit:= ⟨obs3,[1,2,3],0xfffffffffffffffffffffffffffe,3⟩
theorem k3d3run: fTry s3 k3d3.ok 3 [1,2,3] = true:= by decide +kernel
theorem k3d3valid: KitValid k3d3:= by
  constructor
  · intro i hi; exact List.all_eq_true.mp s3oks i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs3cols i (List.mem_range.mpr hi)
  · intro i hi; exact List.all_eq_true.mp obs3ents i (List.mem_range.mpr hi)
  · have h: k3d3.init.all k3d3.ok = true:= by decide +kernel
    exact List.all_eq_true.mp h
  · decide +kernel
  · exact k3d3run
structure Zone where
  d: Nat
  xs: Ns
  b: Nat
  lower: SRef xs d b
  pos: tarF &&& d ≠ 0
  neg: tarF &&& d ≠ d
  masked: ∀ x ∈ xs, x &&& d = x

def Zone.flat (c: Zone) (w: W): Bool:= let v:= w.tt &&& c.d; v == 0 || v == c.d

def Zone.go (c: Zone): Ws → Nat → Bool
  | [],f => f = 0
  | a::r,f => stT (a.tt &&& c.d) fun v =>
    if v == 0 || v == c.d then c.go r (f-1)
    else c.xs.contains v && c.go r f

theorem Zone.go_spec (c: Zone) (ws: Ws) (f: Nat) (hg: c.go ws f = true) :
    f ≤ (ws.filter c.flat).length ∧ ∀ w ∈ ws, avl c.d (avM c.xs c.d) (w.tt &&& c.d):= by
  induction ws generalizing f with
  | nil => simpa [Zone.go] using hg
  | cons a r ih =>
    simp only [Zone.go,stT_eq] at hg
    split at hg
    · rename_i h; have h1: c.flat a = true:= h
      obtain ⟨le,hr⟩:= ih _ hg
      constructor
      · simp [List.filter_cons,h1]; omega
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · rcases Bool.or_eq_true_iff.mp h with h|h; exact Or.inl (beq_iff_eq.mp h); exact Or.inr (Or.inl (beq_iff_eq.mp h))
        · exact hr _ hw
    · rename_i h; have h1: c.flat a = false:= Bool.eq_false_iff.mpr h
      obtain ⟨mem,hg'⟩:= Bool.and_eq_true_iff.mp hg
      obtain ⟨le,hr⟩:= ih _ hg'
      constructor
      · simpa [List.filter_cons,h1] using le
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · have hm:= List.contains_iff_mem.mp mem
          have hh: w.tt &&& c.d ≠ 0 ∧ w.tt &&& c.d ≠ c.d:= by simpa using h
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hm,c.masked _ hm⟩),hh⟩))
        · exact hr _ hw

theorem Zone.kill (c: Zone) {p: Params} {k: Nat} {s: St} (hc: CtxO p)
    (dom: c.d &&& p.m = c.d) (v: c.go s.ws (k-c.b) = true) (h: Psbl p k s): False:= by
  obtain ⟨zs,hl,hn,_,_,hp⟩:= h
  have hh:= c.go_spec _ _ v
  have ef: ((s.ws.filter c.flat).map W.tt).toFinset = (s.ws.map W.tt).toFinset.filter (fun x => isFlatOn c.d x = true):= by
    ext x; simp only [List.mem_toFinset,List.mem_map,List.mem_filter,Finset.mem_filter]
    have ex (w: W): c.flat w = true ↔ isFlatOn c.d w.tt = true:= by simp [Zone.flat,isFlatOn]
    constructor
    · rintro ⟨w,⟨hw,hf⟩,rfl⟩; exact ⟨⟨w,hw,rfl⟩,(ex _).mp hf⟩
    · rintro ⟨⟨w,hw,rfl⟩,hf⟩; exact ⟨w,⟨hw,(ex _).mpr hf⟩,rfl⟩
  have nd:= hn.sublist (List.Sublist.map W.tt (List.filter_sublist (p:=c.flat) (l:=s.ws)))
  apply closeCut c.lower _ zs (hc.ht ▸ eY12 hp) hl
  refine ⟨dom,c.pos,c.neg,hh.2,?_⟩
  rw [← ef,List.toFinset_card_of_nodup nd,List.length_map]; omega

def runWith (p: Params) (rej: Nat → Nat → Nat → Ws → Bool): Nat → Nat → Nat → Ws → Bool:=
  Nat.rec (motive:= fun _ => Nat → Nat → Ws → Bool)
    (fun _ _ ws => isGoalW p.t ws)
    (fun k prev => match k with
      | 0 => fun _ _ ws => reach1W p.t p.q ws
      | 1 => fun _ _ ws => reach2W p.m p.t p.q ws
      | k+2 => fun last z ws => if rej (k+3) last z ws then false else stepF p.m p.t p.sp p.g (k+2) prev last z ws)

theorem eY77 (p: Params) (ctx: CtxO p) (rej: Nat → Nat → Nat → Ws → Bool)
    (valid: ∀ k s, rej k s.ls s.pz s.ws = true → ¬Psbl p k s) (k: Nat) (s: St) (h: Psbl p k s) :
    runWith p rej k s.ls s.pz s.ws = true:= by
  induction k generalizing s with
  | zero => have hf:= h.fallback ctx; simpa [Params.bad,eF,runWith] using hf
  | succ k ih =>
    match k with
    | 0 => have hf:= h.fallback ctx; simpa [Params.bad,eF,runWith] using hf
    | 1 => have hf:= h.fallback ctx; simpa [Params.bad,eF,runWith] using hf
    | k+2 =>
      have hn: rej (k+3) s.ls s.pz s.ws = false:= Bool.eq_false_iff.mpr (fun z => valid _ _ z h)
      change (if rej (k+3) s.ls s.pz s.ws then false else stepF _ _ _ _ _ _ _ _ _) = true
      rw [hn,if_neg (by decide: ¬false = true),eY132]
      by_cases hg: isGoalW p.t s.ws = true
      · simp [hg]
      · obtain ⟨z,hz,hp⟩:= h.child ctx (Bool.eq_false_iff.mpr hg)
        exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨z,hz,ih z hp⟩))

structure ZoneData where
  d: Nat
  xs: Ns
  b: Nat

def ZoneData.ok (z: ZoneData): Bool:=
  let t:= tarF &&& z.d
  !(t == 0) && !(t == z.d) && (z.xs.all fun x => x &&& z.d == x) &&
    evalMix z.xs z.d t (z.d ^^^ t) (2 ^ (mkPairs z.d t (List.range NM)).length - 1) 0 0 z.b [] []

def ZoneData.seal (z: ZoneData) (h: z.ok = true): Zone:= by
  obtain ⟨⟨⟨p,q⟩,s⟩,v⟩:= by simpa only [ZoneData.ok,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,List.all_eq_true,beq_iff_eq] using h
  exact ⟨z.d,z.xs,z.b,mixNode (ls:=[]) (cs:=[]) (by simp) (by simp) v,p,q,s⟩

def stateKey (k last z : Nat) (ws : Ws) : Nat :=
  let h := match ws with
    | _::w::v::_ => w.tt*0x85ebca6b + v.tt*0xc2b2ae35
    | _ => 0
  stT (last*0x9e3779b1 + z*0x27d4eb2d + k*0x165667b1 + h) fun n =>
  stT ((n ^^^ (n >>> 23) ^^^ (n >>> 47)) &&& 0xffffffff) fun a =>
  stT (a*0x7feb352d) fun b => (b ^^^ (b >>> 21)) &&& 0xffffffff

inductive ChoiceCut where
  | zone (c: Zone)
  | observe (o: ObsKit) (ev: NPs) (ok: KitValid o)

def ChoiceCut.probe: ChoiceCut → Params → Nat → Ws → Bool
  | .zone a,p,k,ws => a.d &&& p.m == a.d && a.go ws (k-a.b)
  | .observe o e _,p,k,ws => o.check p.m p.t k ws e

theorem ChoiceCut.sound (c: ChoiceCut) (p: Params) (ctx: CtxO p) (k: Nat) (s: St)
    (ok: c.probe p k s.ws = true): ¬Psbl p k s:= by
  cases c with
  | zone a => obtain ⟨hd,hg⟩:= Bool.and_eq_true_iff.mp ok; exact a.kill ctx (beq_iff_eq.mp hd) hg
  | observe o e v =>
    rintro ⟨zs,hl,hn,_,_,hp⟩
    exact o.reject v ok hn hl (eY12 hp)

structure Roster where
  entry: Nat → ChoiceCut
  slot: Nat → Nat

def Roster.use (c: Roster) (p: Params) (k last z: Nat) (ws: Ws): Bool:=
  if Nat.ble k 3 then false else
    let i:= c.slot (stateKey k last z ws)
    if i == 0 then false else (c.entry (i-1)).probe p k ws

theorem Roster.valid (c: Roster) (p: Params) (ctx: CtxO p) (k: Nat) (s: St)
    (h: c.use p k s.ls s.pz s.ws = true): ¬Psbl p k s:= by
  simp only [Roster.use] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact ChoiceCut.sound _ _ ctx _ _ h

theorem checkedStep (p: Params) (c: Roster) (k: Nat) (s: St) (ctx: CtxO p)
    (hg: isGoalW p.t s.ws = false)
    (hh: (kidsL p.m p.sp p.g (k+2) s).all (fun u => !runWith p (c.use p) (k+2) u.ls u.pz u.ws) = true) :
    ¬Psbl p (k+3) s:= by
  intro h; obtain ⟨u,hu,hp⟩:= h.child ctx hg
  have h1:= List.all_eq_true.mp hh u hu
  rw [eY77 p ctx _ (c.valid p ctx) _ _ hp] at h1; contradiction

def ixMoves : Nat → Nat → NPs
  | 0,_ => []
  | n+1,x => (x &&& 63,(x >>> 6) &&& 63) :: ixMoves n (x >>> 12)

def zipZone (old : Zone) (d b : Nat) (xs : Ns) (cnt moves : Nat)
    (ok : let f := fastWord (ixMoves cnt moves)
      f d = old.d ∧ f (tarF &&& d) = tarF &&& old.d ∧ sameItems (avList (xs.map f) old.d) (avList old.xs old.d) = true ∧
      tarF &&& d ≠ 0 ∧ tarF &&& d ≠ d ∧ xs.all (fun x => x &&& d == x) = true ∧ b ≤ old.b) : Zone := by
  obtain ⟨hm,ht,hs,h0,h1,hx,hb⟩ := ok
  refine ⟨d,xs,b,?_,h0,h1,fun x hi => beq_iff_eq.mp (List.all_eq_true.mp hx x hi)⟩
  apply permSubRefuteBy (ixMoves cnt moves) (by rwa [← eY32]) (by rwa [← eY32]) _ (fun h => old.lower (eY62 h hb))
  rw [eY125,← eY32 _ d,hm,← eY64,← eY64,← funext (eY32 (ixMoves cnt moves))]
  exact eY76 hs

def zipBack (z : Zone) (d b n h : Nat) := zipZone z d b (z.xs.map (fastWord (ixMoves n h).reverse)) n h
def zp (d b : Nat) (xs : Ns) (v : (ZoneData.mk d xs b).ok = true) : Zone := ZoneData.seal _ v
abbrev zak (d b : Nat) (xs : Ns) := ChoiceCut.zone ∘ zp d b xs
abbrev zab (z : Zone) (d b : Nat) (xs : Ns) (n v : Nat) := ChoiceCut.zone ∘ zipZone z d b xs n v

abbrev zzN0 : Nat := 17179870208
abbrev zzN1 : Nat := 67125248
abbrev zzN2 : Nat := 1064960
abbrev zzN3 : Nat := 2621440
abbrev zzN4 : Nat := 524416
abbrev zzN5 : Nat := 4296016128
abbrev zzN6 : Nat := 532608
abbrev zzN7 : Nat := 143360
abbrev zzN8 : Nat := 1073745984
abbrev zzN9 : Nat := 1065216
abbrev zzN10 : Nat := 8589967368
abbrev zzN15 : Nat := 268436480
abbrev zzN16 : Nat := 4294967556
abbrev zzN17 : Nat := 21474837760
abbrev zzN18 : Nat := 4294967552
abbrev zzN19 : Nat := 25769805312
abbrev zzN20 : Nat := 19327352832
abbrev zzN22 : Nat := 8589967872
abbrev zzN30 : Nat := 18253612096
abbrev zzN41 : Nat := 21474836480
abbrev zzN42 : Nat := 25769803776
abbrev zzN45 : Nat := 19327353923
def qB := zp 195 3 [3,65,192] (by decide +kernel)
def qAv := ChoiceCut.zone qB
def qDW := zab qB 195 3 [3,130,192] 2 0x1c0046 (by decide +kernel)
def zc2 := zab qB 1105 3 [17,65,1088] 2 0x1ca044 (by decide +kernel)
def qSN := zab qB 20485 3 [5,4097,20480] 3 0x1ce04218c (by decide +kernel)
def qVI := zab qB 20485 3 [5,16388,20480] 4 0x1c000e04c182 (by decide +kernel)
def qRe := zab qB 24960 3 [384,8320,24576] 4 0x1ce00e04818d (by decide +kernel)
def qAf := zab qB 24960 3 [384,16640,24576] 3 0xe04d188 (by decide +kernel)
def qRG := zab qB 83200 3 [1280,66560,81920] 4 0x1ce00a048190 (by decide +kernel)
def qRK := zab qB 83200 3 [1280,16640,81920] 4 0x1ca00e050188 (by decide +kernel)
def zc3 := zab qB 83200 3 [1280,16640,66560] 4 0x1ce00a050188 (by decide +kernel)
def qBx := zab qB 786624 3 [192,262208,zzN4] 3 0x1d2012053 (by decide +kernel)
def qVD := zab qB 786624 3 [192,zzN4,786432] 4 0x1d2012046193 (by decide +kernel)
def qWM := zab qB 786624 3 [192,262208,786432] 2 0x12053 (by decide +kernel)
def qDD := zab qB 1331200 3 [20480,266240,zzN2] 4 0x1d200e05418c (by decide +kernel)
def qVG := zab qB 1331200 3 [20480,zzN2,1310720] 4 0x1d200e04c194 (by decide +kernel)
def qCg := zab qB 2622080 3 [640,zzN4,2097664] 4 0x1d5015053189 (by decide +kernel)
def qBs := zab qB 2622080 3 [640,zzN4,zzN3] 4 0x1d5015049193 (by decide +kernel)
def qBv := zab qB 3194880 3 [49152,zzN2,3145728] 4 0x1d500e04f194 (by decide +kernel)
def qRo := zab qB 3194880 3 [49152,zzN2,2129920] 4 0x1d500e05418f (by decide +kernel)
def qQF := zab qB 4457536 3 [1088,262208,4195328] 3 0x1d200a056 (by decide +kernel)
def qUs := zab qB 4457536 3 [1088,4195328,4456448] 4 0x1d200a046196 (by decide +kernel)
def qCh := zab qB 6292992 3 [1536,2097664,4195328] 4 0x1d500a056189 (by decide +kernel)
def qBw := zab qB 83906560 3 [20480,16781312,zzN1] 4 0x1d800e05a18c (by decide +kernel)
def qVJ := zab qB 83906560 3 [20480,zzN1,83886080] 4 0x1d800e04c19a (by decide +kernel)
def qAt := zab qB 100687872 3 [24576,33562624,zzN1] 4 0x1d900e05a18d (by decide +kernel)
def qUe := zab qB 100687872 3 [24576,zzN1,100663296] 4 0x1d900e04d19a (by decide +kernel)
def qDU := zab qB 201375744 3 [49152,zzN1,134250496] 4 0x1db00e05a18f (by decide +kernel)
def qDB := zab qB 285213760 3 [1088,16777280,zzN15] 3 0x1d800a05c (by decide +kernel)
def qUr := zab qB 285213760 3 [1088,zzN15,285212672] 4 0x1d800a04619c (by decide +kernel)
def qUp := zab qB 402654720 3 [1536,zzN15,402653184] 4 0x1db00a04919c (by decide +kernel)
def qUw := zab qB 402654720 3 [1536,134218240,zzN15] 4 0x1db00a05c189 (by decide +kernel)
def zc0 := zab qB zzN30 3 [1088,1073741888,zzN0] 3 0x1de00a062 (by decide +kernel)
def zc1 := zab qB zzN17 3 [1280,zzN18,zzN41] 4 0x1ca020062188 (by decide +kernel)
def qBy := zab qB zzN17 3 [1280,zzN18,zzN0] 4 0x1e000a062188 (by decide +kernel)
def qCr := zab qB zzN19 3 [1536,zzN0,zzN42] 4 0x1e100a0491a2 (by decide +kernel)
def qOx := zab qB zzN19 3 [1536,8589935104,zzN0] 4 0x1e100a062189 (by decide +kernel)
def zc4 := zak 18253632832 5 [1344,16640,20480,zzN8,1073763648] (by decide +kernel)
def qb := zp 83906560 3 [16384,20480,16781312] (by decide +kernel)
def qVg := ChoiceCut.zone qb
def qNd := zab qb 2148016256 3 [128,8320,2147491840] 4 0x61f38769330d (by decide +kernel)
def qNt := zab qb 2150105096 3 [zzN3,2147483648,2148007936] 4 0x61539f683313 (by decide +kernel)
def qWf := zab qb zzN30 3 [1088,1073741824,1073741888] 4 0x60a39e6a2306 (by decide +kernel)
def qWb := zab qb 19327352835 3 [1,3,2147483650] 4 0x61f3806a2301 (by decide +kernel)
def qCj := zab qb 19327353858 3 [1024,zzN0,zzN20] 4 0x61f38a681322 (by decide +kernel)
def qOS := zab qb 19327362048 3 [1024,zzN0,zzN20] 4 0x61f38a68d322 (by decide +kernel)
def qOc := zab qb 19327878144 3 [1024,zzN0,zzN20] 4 0x61f38a693322 (by decide +kernel)
def qNh := zab qb 19327893504 3 [16384,17179885568,zzN20] 3 0x61f693322 (by decide +kernel)
def zc5 := zab qb 21474836485 3 [1,5,4294967300] 4 0x6203806a2302 (by decide +kernel)
def qWe := zab qb 21474836864 3 [128,384,zzN18] 4 0x6203876a2308 (by decide +kernel)
def qQW := zab qb zzN17 3 [1024,1280,zzN18] 4 0x62038a6a2308 (by decide +kernel)
def qNb := zab qb 21475886080 3 [1024,zzN0,zzN41] 4 0x62038a694322 (by decide +kernel)
def qA := zp 45 3 [5,9] (by decide +kernel)
def qQP := ChoiceCut.zone qA
def qDc := zab qA 195 3 [130,192] 4 0x1400070810c6 (by decide +kernel)
def qWT := zab qA 449 3 [65,257] 3 0x1470860c8 (by decide +kernel)
def qWS := zab qA 705 3 [65,513] 3 0x1470860c9 (by decide +kernel)
def qCw := zab qA 1105 3 [1040,1088] 4 0x14000a0840c6 (by decide +kernel)
def qSH := zab qA 20485 3 [16388,20480] 3 0x14000e0cc (by decide +kernel)
def qRH := zab qA 24960 3 [16640,24576] 4 0x14700e0880cd (by decide +kernel)
def qVv := zab qA 24960 3 [384,8320] 4 0x14e0070880cd (by decide +kernel)
def qPo := zab qA 184320 3 [20480,49152] 4 0x15100e08c0cf (by decide +kernel)
def qWR := zab qA 262592 3 [262208,262400] 4 0x1470120860c8 (by decide +kernel)
def qRh := zab qA 786624 3 [262208,786432] 4 0x1470120860d3 (by decide +kernel)
def qRi := zab qA 1331200 3 [266240,1310720] 4 0x14e01208c0d4 (by decide +kernel)
def qRq := zab qA 1573024 3 [zzN4,1048704] 3 0x70930d4 (by decide +kernel)
def qRs := zab qA 1589280 3 [540672,zzN2] 3 0xe0930d4 (by decide +kernel)
def qWQ := zab qA 2098048 3 [2097408,2097664] 4 0x1470150880c9 (by decide +kernel)
def qNq := zab qA 2130560 3 [640,32896] 4 0x1550070890cf (by decide +kernel)
def qNr := zab qA 2131456 3 [1536,33792] 4 0x15500a0890cf (by decide +kernel)
def qNo := zab qA 2146816 3 [16896,49152] 4 0x15500e0890cf (by decide +kernel)
def qTf := zab qA 2265088 3 [2101248,2129920] 4 0x15101508c0cf (by decide +kernel)
def qQG := zab qA 7341056 3 [1049600,4195328] 4 0x15500a0940d6 (by decide +kernel)
def qVq := zab qA 16797760 3 [16448,20480] 4 0x15800e0860cc (by decide +kernel)
def qVx := zab qA 33562754 3 [130,8320] 4 0x1590070810cd (by decide +kernel)
def qVr := zab qA 33579010 3 [16386,24576] 4 0x15900e0810cd (by decide +kernel)
def qVl := zab qA 34078850 3 [130,zzN4] 4 0x1590070810d3 (by decide +kernel)
def qVp := zab qA 34103296 3 [24576,540672] 4 0x15900e08d0d3 (by decide +kernel)
def qRJ := zab qA 83906560 3 [16781312,83886080] 4 0x14e01808c0da (by decide +kernel)
def qVn := zab qA 134266888 3 [16392,49152] 4 0x15b00e0830cf (by decide +kernel)
def qVk := zab qA 134267392 3 [16896,49152] 4 0x15b00e0890cf (by decide +kernel)
def qRI := zab qA 285213760 3 [16777280,285212672] 4 0x14a0180860dc (by decide +kernel)
def qWv := zab qA 1073747008 3 [1088,5120] 4 0x15e00a0860cc (by decide +kernel)
def qWi := zab qA 2147483715 3 [3,65] 3 0x15f0810c6 (by decide +kernel)
def qWj := zab qA 2147508480 3 [16640,24576] 4 0x15f00e0880cd (by decide +kernel)
def qQn := zab qA 2151153664 3 [2148007936,2148532224] 4 0x15501f0930d4 (by decide +kernel)
def qNS := zab qA 4294968580 3 [1028,1280] 3 0x16000a0c8 (by decide +kernel)
def qQc := zab qA 8590001664 3 [1536,66560] 4 0x16100a0890d0 (by decide +kernel)
def qNk := zab qA 8592065024 3 [8589935104,8589967360] 4 0x1550210890cf (by decide +kernel)
def zc6 := zab qA zzN30 3 [1073741888,18253611008] 4 0x14a01e0860e2 (by decide +kernel)
def qQO := zab qA zzN17 3 [zzN18,zzN41] 4 0x14a0200880e2 (by decide +kernel)
def zc7 := zab qA zzN17 3 [1280,zzN0] 4 0x16000a0880e2 (by decide +kernel)
def qPv := zab qA 25769805056 3 [1280,zzN0] 4 0x16100a0880e2 (by decide +kernel)
def qNf := zab qA zzN19 3 [1536,zzN0] 4 0x16100a0890e2 (by decide +kernel)
def qQd := zab qA zzN19 3 [8589935104,zzN42] 4 0x14a0210890e2 (by decide +kernel)
def qDh := zp 6293016 4 [1536,4195344,4195856,6291456,6292992,6293008] (by decide +kernel)
def zc8 := ChoiceCut.zone qDh
def qNR := zab qDh 25769805336 4 [1536,17179870224,17179870736,zzN42,zzN19,25769805328] 2 0x5615a2 (by decide +kernel)
def zc9 := zak 2622090 4 [640,524418,524930,zzN3] (by decide +kernel)
def qAJ := zp 43 3 [1,9,41] (by decide +kernel)
def qTl := ChoiceCut.zone qAJ
def qTm := zab qAJ 45 3 [1,9,41] 1 0x42 (by decide +kernel)
def qNa := zab qAJ 2150105096 3 [2147483648,2148007936,2150105088] 4 0x15501f0430d3 (by decide +kernel)
def qRU := zab qAJ 2157445120 3 [2147483648,2148007936,2156396544] 4 0x15701f0540d3 (by decide +kernel)
def qRa := zab qAJ 4304928768 3 [4294967296,4296015872,4304404480] 4 0x1570200530d4 (by decide +kernel)
def qOE := zab qAJ 27917287432 3 [2147483648,zzN20,27917287424] 4 0x16101f0430e2 (by decide +kernel)
def qF := zp 455 4 [65,130,448] (by decide +kernel)
def qVo := ChoiceCut.zone qF
def qUI := zab qF 715 4 [65,130,704] 2 0x83209 (by decide +kernel)
def qUN := zab qF 715 4 [11,65,130] 4 0x7089046203 (by decide +kernel)
def qDP := zab qF 28679 4 [4097,16388,28672] 4 0x1ce08120d18c (by decide +kernel)
def qDR := zab qF 28679 4 [7,4097,16388] 6 0xe1ce08d04c20c18d (by decide +kernel)
def qVL := zab qF 29120 4 [8320,16640,28672] 6 0x71ce08604820c18d (by decide +kernel)
def qUJ := zab qF 53261 4 [4097,16388,53248] 5 0x1ce08304320f18c (by decide +kernel)
def qUR := zab qF 58240 4 [8320,16640,57344] 6 0x71ce08904820f18d (by decide +kernel)
def qUV := zab qF 58240 4 [896,8320,16640] 5 0xe08f04d209189 (by decide +kernel)
def qWr := zab qF 86037 4 [4097,16388,86016] 5 0x1ce08404421018c (by decide +kernel)
def qWs := zab qF 86037 4 [21,4097,16388] 6 0xe1ce09004c204190 (by decide +kernel)
def qRZ := zab qF 116480 4 [1792,16640,66560] 6 0xe1ca08f050209189 (by decide +kernel)
def qBq := zab qF 1597824 4 [384,24576,zzN9] 6 0x71ce09304d214194 (by decide +kernel)
def qBr := zab qF 1597824 4 [384,24576,zzN6] 5 0xe09404821318d (by decide +kernel)
def qVz := zab qF 1835456 4 [448,262208,zzN4] 3 0x12094053 (by decide +kernel)
def qWV := zab qF 1863680 4 [266240,zzN2,1835008] 6 0xe1d208d04c213194 (by decide +kernel)
def qOu := zab qF 2622090 4 [640,2097672,zzN3] 6 0x71d5081053203189 (by decide +kernel)
def qWO := zab qF 3194890 4 [49152,2129928,3145728] 6 0xe1d508105420318f (by decide +kernel)
def qTa := zab qF 3194892 4 [49152,2129928,3145728] 5 0xe1d505420318f (by decide +kernel)
def qNY := zab qF 3727360 4 [57344,zzN2,2129920] 6 0x151ce09305420d18f (by decide +kernel)
def qNm := zab qF 5326080 4 [1280,81920,4260864] 6 0xe1ca094048216190 (by decide +kernel)
def qQz := zab qF 335627520 4 [1280,81920,268502016] 6 0xe1ca09a04821c190 (by decide +kernel)
def qDC := zab qF 335627520 4 [1280,81920,67125504] 6 0xa1ce09c05021a19a (by decide +kernel)
def qOj := zab qF 25769805336 4 [1536,8589935112,zzN42] 6 0xa1e1084062203189 (by decide +kernel)
def qPF := zak 19327354498 4 [1664,2147483778,zzN0,zzN20] (by decide +kernel)
def qCi := zp 27919910400 5 [1536,2148007936,8592032256,27917288448] (by decide +kernel)
def qNZ := ChoiceCut.zone qCi
def qPQ := zab qCi 30064821504 5 [49152,4294984960,zzN0,30064771072] 6 0x5617ce8604cf262888 (by decide +kernel)
def qC := zp 1105 3 [65,1088] (by decide +kernel)
def qDe := ChoiceCut.zone qC
def qRF := zab qC 9856 3 [8320,9216] 3 0x710918d (by decide +kernel)
def qUm := zab qC 20485 3 [5,16388] 3 0x28e10c182 (by decide +kernel)
def qDY := zab qC 20485 3 [4097,20480] 3 0x28e10218c (by decide +kernel)
def qRr := zab qC 24960 3 [384,16640] 4 0x728e10d188 (by decide +kernel)
def qDF := zab qC 24960 3 [8320,24576] 4 0x728e10818d (by decide +kernel)
def qRQ := zab qC 67200 3 [65664,66560] 3 0x7109190 (by decide +kernel)
def qWJ := zab qC 83200 3 [1280,16640] 4 0xa28e110188 (by decide +kernel)
def qPl := zab qC 83456 3 [66560,81920] 4 0xa28e109190 (by decide +kernel)
def qNi := zab qC 541056 3 [384,16640] 4 0x728e113188 (by decide +kernel)
def qRl := zab qC 786624 3 [zzN4,786432] 4 0x7292106193 (by decide +kernel)
def qNl := zab qC 1073280 3 [8320,24576] 4 0x728e11418d (by decide +kernel)
def qRj := zab qC 1331200 3 [zzN2,1310720] 4 0xe29210c194 (by decide +kernel)
def qWN := zab qC 1331200 3 [20480,266240] 4 0xe29211418c (by decide +kernel)
def qWW := zab qC 2916352 3 [294912,2129920] 4 0x1229511318f (by decide +kernel)
def qDf := zab qC 3194880 3 [49152,2129920] 4 0xe29511418f (by decide +kernel)
def qNj := zab qC 4211968 3 [1280,16640] 4 0xa28e116188 (by decide +kernel)
def qVj := zab qC 67129345 3 [4097,20480] 3 0x28e11a18c (by decide +kernel)
def qVi := zab qC 67133568 3 [8320,24576] 4 0x728e11a18d (by decide +kernel)
def qVm := zab qC 67391488 3 [20480,266240] 4 0xe29211a18c (by decide +kernel)
def qVK := zab qC 83906560 3 [20480,16781312] 4 0xe29811a18c (by decide +kernel)
def qUf := zab qC 100687872 3 [24576,33562624] 4 0xe29911a18d (by decide +kernel)
def qUM := zab qC 201375744 3 [zzN1,201326592] 4 0xe29b10f19a (by decide +kernel)
def qUt := zab qC 285213760 3 [1088,16777280] 3 0xa29811c (by decide +kernel)
def qNn := zab qC 2148008576 3 [640,2147484160] 4 0x729f113189 (by decide +kernel)
def qWm := zab qC 17179870273 3 [65,1088] 1 0x122 (by decide +kernel)
def qWn := zab qC 17179886848 3 [1280,16640] 4 0xa28e122188 (by decide +kernel)
def qQa := zab qC zzN30 3 [zzN0,18253611008] 4 0xa29e1061a2 (by decide +kernel)
def qQb := zab qC zzN17 3 [zzN0,zzN41] 4 0xa2a01081a2 (by decide +kernel)
def qNp := zab qC 21475901440 3 [17179885568,zzN41] 4 0xe2a01141a2 (by decide +kernel)
def qQN := zab qC zzN19 3 [zzN0,zzN42] 4 0xa2a11091a2 (by decide +kernel)
def qa := zp 35409920 5 [20480,zzN2,1851392,34078720] (by decide +kernel)
def qVM := ChoiceCut.zone qa
def qUO := zab qa 37273600 5 [49152,zzN2,3686400,34078720] 2 0x49530f (by decide +kernel)
def qUP := zab qa 103309312 5 [24576,zzN3,34103296,zzN1] 4 0x65549531a50d (by decide +kernel)
def qUx := zab qa 134218841 5 [1040,1049,1088,134217736] 6 0x65b48038a3064c3504 (by decide +kernel)
def qVH := zab qa 201347081 5 [9,20480,zzN1,134238216] 5 0x64049b31a4c351a (by decide +kernel)
def qWD := zab qa 201376384 5 [640,49152,zzN1,134267392] 5 0x64749b31a4c950f (by decide +kernel)
def qUi := zab qa 301990979 5 [3,65,zzN15,301989891] 6 0x64a48a3803064dc501 (by decide +kernel)
def qUk := zab qa 301990979 5 [3,1088,zzN15,301990914] 6 0x64048038a3064c151c (by decide +kernel)
def qUv := zab qa 402654281 5 [9,1088,134218824,zzN15] 6 0x64049b38a31c4c3506 (by decide +kernel)
def qUG := zab qa zzN45 5 [3,65,zzN0,19327352835] 6 0x64a49f3803064e2501 (by decide +kernel)
def qWL := zab qa zzN45 5 [3,1088,zzN0,19327353858] 6 0x64049f38a3064c1522 (by decide +kernel)
def qWI := zab qa 19327378688 5 [1280,24576,zzN0,19327362048] 6 0x64e49f38a3084cd522 (by decide +kernel)
def qQR := zab qa 19329975808 5 [1536,zzN3,zzN0,19327878144] 5 0x65549f38a309522 (by decide +kernel)
def qAL := zp 218152960 4 [16826368,zzN1,134266880] (by decide +kernel)
def qVw := ChoiceCut.zone qAL
def qWA := zab qAL 234930176 4 [33603584,zzN1,134266880] 1 0x619 (by decide +kernel)
def qQf := zab qAL 18253614144 4 [3136,1073742912,zzN0] 5 0x60b6de38a6a23c6 (by decide +kernel)
def qQe := zab qAL 21474839808 4 [3328,4294968576,zzN0] 5 0x60b6e038a6a23c8 (by decide +kernel)
def qQS := zab qAL 25769807360 4 [3584,8589936128,zzN0] 5 0x60b6e138a6a23c9 (by decide +kernel)
def qQv := zab qAL 25771902464 4 [1536,17181967360,25769804800] 5 0x6156e138a6893e2 (by decide +kernel)
def qRk := zak 19327362688 5 [1664,zzN0,zzN20,19327361152] (by decide +kernel)
def qh := zp 235 5 [65,73,130,192] (by decide +kernel)
def qTJ := ChoiceCut.zone qh
def qUX := zab qh 134742665 5 [640,524289,524297,zzN4] 3 0x15b049193 (by decide +kernel)
def qUh := zab qh 301990083 5 [3,65,192,268435648] 3 0x1591c00dc (by decide +kernel)
def qUg := zab qh 301990979 5 [65,67,1088,zzN15] 4 0x1591ca05c0dc (by decide +kernel)
def qQY := zab qh 18253747264 5 [1088,1073741888,zzN8,zzN0] 5 0x1511ca01e0620cc (by decide +kernel)
def qTZ := zab qh 19327353027 5 [3,65,192,17179869376] 3 0x15f1c00e2 (by decide +kernel)
def qTD := zab qh zzN45 5 [65,67,1088,zzN0] 4 0x15f1ca0620e2 (by decide +kernel)
def qTO := zab qh 19327377792 5 [384,16640,24576,17179869568] 6 0x15f1ce00e04d0e2188 (by decide +kernel)
def qSY := zab qh 19327378688 5 [1280,16640,24832,zzN0] 6 0x15f1ca00e0620cd188 (by decide +kernel)
def qAg := zp 2099785 4 [9,65,2097152,2097672] (by decide +kernel)
def qSi := ChoiceCut.zone qAg
def qSy := zab qAg 2265097 4 [9,4097,2097152,2129928] 3 0x2d118c24f (by decide +kernel)
def qWB := zab qAg 33554883 4 [3,65,128,448] 5 0x2d95471812480c1 (by decide +kernel)
def qVt := zab qAg 137888384 4 [640,zzN4,2097152,3670016] 5 0x2db0071892540d3 (by decide +kernel)
def qTk := zab qAg 2147512323 4 [3,4097,16384,28672] 5 0x2df54e18124d0cc (by decide +kernel)
def qTv := zak 19327378688 5 [1280,16640,24576,2147508480,zzN0,19327377408] (by decide +kernel)
def qDV := zp 1073771968 5 [1472,16640,29696,zzN8,1073763776] (by decide +kernel)
def qUQ := ChoiceCut.zone qDV
def qWK := zab qDV 4294968775 5 [65,1031,1472,zzN16,4294968773] 5 0x7a0380341206302 (by decide +kernel)
def qAh := zp 301990979 5 [65,1088,zzN15,301990976] (by decide +kernel)
def qUn := ChoiceCut.zone qAh
def qUo := zab qAh 301990979 5 [3,65,1088,33554499] 2 0xa05c (by decide +kernel)
def qVP := zab qAh zzN45 5 [65,1088,zzN0,19327353920] 2 0x65f722 (by decide +kernel)
def qVa := zab qAh zzN45 5 [3,65,1088,2147483715] 4 0xa65f062722 (by decide +kernel)
def qUb := zab qAh 19327378688 5 [1280,16640,zzN0,19327354112] 5 0xe65f04d722188 (by decide +kernel)
def qc := zp 167804939 3 [11,33587202,134250504] (by decide +kernel)
def qVR := ChoiceCut.zone qc
def qDX := zab qc 168296459 3 [11,34078722,134742024] 1 0x3d3 (by decide +kernel)
def qUz := zab qc 436207627 3 [11,301989890,402653192] 1 0x3dc (by decide +kernel)
def qRf := zab qc 3221893120 3 [zzN7,1074270208,2148016128] 6 0x1165e6df04c0cd3d3 (by decide +kernel)
def qQT := zab qc 4294969669 3 [69,2368,zzN16] 5 0x64b6e00460c23c8 (by decide +kernel)
def qWG := zab qc 5368709572 3 [448,1073741892,zzN16] 6 0x765e6e00460c83c2 (by decide +kernel)
def qVF := zab qc 5368713664 3 [448,zzN8,4294971648] 6 0x765e6e00460c83cc (by decide +kernel)
def qPk := zab qc 5369760064 3 [2368,1074790464,zzN5] 6 0xb65e6e00460c83d4 (by decide +kernel)
def qRm := zab qc 6452412672 3 [9961472,2148008192,zzN5] 6 0x1765f6e00530d43c8 (by decide +kernel)
def qRd := zab qc 6452420608 3 [9961472,2148016128,4296024064] 6 0x1765f6e00530d43cd (by decide +kernel)
def qQZ := zab qc 8589937225 3 [73,2624,8589935112] 4 0x64b6e10463c9 (by decide +kernel)
def qQH := zab qc 12884937472 3 [2816,4295000320,zzN22] 5 0xb6606e10480c9 (by decide +kernel)
def qAe := zp 218176 4 [1088,17472,20544,66560] (by decide +kernel)
def qQg := ChoiceCut.zone qAe
def qQh := zab qAe 247040 4 [1280,17664,49408,66560] 2 0x30f188 (by decide +kernel)
def qRg := zab qAe 4304929152 4 [384,zzN4,4294967680,zzN5] 6 0x4572873a0413314188 (by decide +kernel)
def qPV := zab qAe 8590102537 4 [9,4097,135169,167936] 6 0x4612803a140330f18f (by decide +kernel)
def qWH := zab qAe 19327353027 4 [3,65,193,17179869376] 5 0x45f280387401322 (by decide +kernel)
def qWP := zak 16834 4 [448,16448,16640] (by decide +kernel)
def qWU := zak 786626 4 [192,262210,786496] (by decide +kernel)
def qAG := zp 22853 4 [5,2368,4161,16644,20480,20740] (by decide +kernel)
def qSK := ChoiceCut.zone qAG
def qRx := zab qAG 24998 4 [38,384,8322,16644,24576,24836] 5 0x2c500718130d088 (by decide +kernel)
def qSI := zab qAG 143555 4 [3,192,4161,8322,8386,zzN7] 5 0x2d138718c08120d (by decide +kernel)
def qRy := zab qAG 1333568 4 [2368,20480,266304,zzN9,1310720,1314880] 5 0xe392188314094 (by decide +kernel)
def qSU := zab qAG 9986432 4 [384,24576,zzN6,532864,zzN9,9961472] 7 0x2d700e38719430808d213 (by decide +kernel)
def qWX := zab qAG 2147512327 4 [7,4097,16388,28672,28676,2147491842] 4 0x2df18130220d (by decide +kernel)
def qCC := zp 399680 3 [2368,133376,135168,135424,262144,264512,266304,397312,397376] (by decide +kernel)
def qSz := ChoiceCut.zone qCC
def qTU := zab qCC 2099754 3 [42,2082,2560,2562,2097152,2097194,2097672,2099712,2099720] 6 0x2c5445495201309183 (by decide +kernel)
def qWY := zab qCC 3221254146 3 [16384,28672,1073745920,1073745922,1073762304,1073770496,2147491842,2147508226,3221225474] 5 0x2df45e48e20118d (by decide +kernel)
def qAi := zp 101478400 5 [28672,790528,815104,34086912,zzN1] (by decide +kernel)
def qVd := ChoiceCut.zone qAi
def qVc := zab qAi 103342080 5 [57344,2654208,34086912,34136064,zzN1] 4 0x65549534f30f (by decide +kernel)
def qWa := zab qAi 18253632832 5 [1344,20736,21824,zzN8,zzN0] 7 0x65e48e38a6a24cc346308 (by decide +kernel)
def qWZ := zab qAi 21474837829 5 [69,1344,1349,zzN16,zzN0] 7 0x66048038a6a24c2348306 (by decide +kernel)
def qQB := zab qAi 25769854720 5 [1792,49408,50944,zzN22,zzN0] 7 0x66148e38a6a24cf349308 (by decide +kernel)
def qD := zp 195 3 [3,65,131] (by decide +kernel)
def qOW := ChoiceCut.zone qD
def qWq := zab qD 195 3 [130,192,193] 2 0x1c0181 (by decide +kernel)
def qOh := zab qD 1105 3 [17,65,1041] 2 0x1ca044 (by decide +kernel)
def qTn := zab qD 20516 3 [16388,16420,20480] 4 0x1c500e18c042 (by decide +kernel)
def qOX := zab qD 24960 3 [16640,24576,24704] 3 0xe18804d (by decide +kernel)
def qWh := zab qD 24960 3 [384,8320,16768] 4 0x1ce00e18d048 (by decide +kernel)
def qTb := zab qD 26880 3 [16640,18688,24576] 4 0x1cb00e18d048 (by decide +kernel)
def qOb := zab qD 83200 3 [16640,17664,81920] 4 0x1ca00e190048 (by decide +kernel)
def qOf := zab qD 83200 3 [16640,81920,82944] 4 0x1ca00e188050 (by decide +kernel)
def qTh := zab qD 139648 3 [384,8320,139392] 4 0x1d101118804d (by decide +kernel)
def qOR := zab qD 786624 3 [262208,786432,786560] 2 0x12053 (by decide +kernel)
def qNg := zab qD 2622080 3 [640,zzN4,2097792] 4 0x1d5015193049 (by decide +kernel)
def qSd := zab qD 2624000 3 [2097664,2099712,zzN3] 4 0x1cb015193049 (by decide +kernel)
def qNX := zab qD 3194880 3 [49152,zzN2,2146304] 4 0x1d500e19404f (by decide +kernel)
def qSa := zab qD 3309568 3 [2129920,2260992,3145728] 4 0x1d101519404f (by decide +kernel)
def qOg := zab qD 4457536 3 [262208,4456448,4457472] 3 0x1ca012056 (by decide +kernel)
def qTS := zab qD 8913088 3 [192,zzN4,8913024] 3 0x1d7017053 (by decide +kernel)
def qTR := zab qD 9457664 3 [20480,zzN2,9453568] 4 0x1d700e18c054 (by decide +kernel)
def qTj := zab qD 9486336 3 [49152,zzN2,9453568] 4 0x1d700e18f054 (by decide +kernel)
def qVf := zab qD 16797700 3 [16388,20480,16797696] 4 0x1d800e18204c (by decide +kernel)
def qVy := zab qD 17846272 3 [20480,zzN2,16797696] 4 0x1d800e19404c (by decide +kernel)
def qVW := zab qD 33579264 3 [16640,24576,33579008] 4 0x1d900e18804d (by decide +kernel)
def qVb := zab qD 83906560 3 [20480,16797696,zzN1] 4 0x1d800e19a04c (by decide +kernel)
def qDa := zab qD 100687872 3 [24576,33579008,zzN1] 4 0x1d900e19a04d (by decide +kernel)
def qVe := zab qD 135315456 3 [49152,zzN2,134266880] 4 0x1db00e19404f (by decide +kernel)
def qVX := zab qD 201375744 3 [49152,zzN1,134266880] 4 0x1db00e19a04f (by decide +kernel)
def qUu := zab qD 301990976 3 [1088,zzN15,301990912] 3 0x1d900a05c (by decide +kernel)
def qDg := zab qD zzN30 3 [1088,1073742912,zzN0] 4 0x1de00a1a2062 (by decide +kernel)
def qCE := zab qD zzN17 3 [1280,4294968576,zzN0] 4 0x1e000a1a2048 (by decide +kernel)
def qOZ := zab qD zzN19 3 [1536,8589936128,zzN0] 4 0x1e100a1a2049 (by decide +kernel)
def qAw := zp 22884 4 [36,2368,4196,16644,20480,20516,20772] (by decide +kernel)
def qSJ := ChoiceCut.zone qAw
def qSM := zab qAw 143586 4 [34,192,226,4194,8322,8418,zzN7] 5 0x2d138718c20d081 (by decide +kernel)
def qSA := zab qAw 1448256 4 [2368,135168,266304,1184000,1310720,1445888,1445952] 5 0x392151188314094 (by decide +kernel)
def qWc := zab qAw 3221254150 4 [16388,28672,1073745920,1073745926,1073762308,1073770500,2147491842] 5 0x2df15e18120d302 (by decide +kernel)
def qWd := zak 4294967751 4 [7,65,448,450,451,4294967296,4294967301,4294967303,zzN16] (by decide +kernel)
def qDd := zp 2678912 3 [57344,zzN6,2129920,zzN3] (by decide +kernel)
def qVu := ChoiceCut.zone qDd
def qWg := zab qDd 1073763648 3 [1344,16640,20480,zzN8] 6 0x54e38a1de3c84cc346 (by decide +kernel)
def qAz := zp 33574919 5 [16388,20480,33554434,33558528] (by decide +kernel)
def qVT := ChoiceCut.zone qAz
def qUY := zab qAz 103333888 5 [49152,zzN3,zzN1,69206016] 5 0x1965508f05331a (by decide +kernel)
def qWk := zab qAz 18253632768 5 [1280,16640,20480,zzN0] 5 0x1e64a08c062308 (by decide +kernel)
def qWl := zab qAz 21474837573 5 [5,65,1088,zzN0] 5 0x203a064a062306 (by decide +kernel)
def qDb := zp 201379849 5 [9,4097,53248,67162112,134250504] (by decide +kernel)
def qVY := ChoiceCut.zone qDb
def qWo := zab qDb 18253632832 5 [1344,16640,20480,zzN8,17179870528] 7 0xe6de38a0cc6a23083c6 (by decide +kernel)
def qWp := zak 18253616192 4 [1088,zzN8,17179870272,zzN30] (by decide +kernel)
def qAy := zp 134217931 4 [11,130,194,134217736] (by decide +kernel)
def qUy := ChoiceCut.zone qAy
def qUq := zab qAy 436207627 4 [11,33554434,134217736,301989890] 2 0x1d919c (by decide +kernel)
def qWu := zab qAy zzN45 4 [67,1088,2147483650,17179870272] 5 0x6df1ca0c11a2062 (by decide +kernel)
def qWt := zab qAy 19327378688 4 [1280,24832,2147491840,17179870464] 6 0x6df00e1ca0cd1a2048 (by decide +kernel)
def qNW := zak 30067965952 5 [49152,4296032256,8592064512,17179869184,30064771072] (by decide +kernel)
def qNc := zak 21482178304 5 [1792,zzN5,17184064512,21476934144] (by decide +kernel)
def qNe := zak 21480080640 4 [1280,zzN5,17184064768,zzN41] (by decide +kernel)
def qNs := zak 31138566157 6 [13,53248,1073745921,4294983684,zzN10,31138512896] (by decide +kernel)
def qNu := zak 3461133 5 [13,53248,1064964,2129928,3411969] (by decide +kernel)
def qCk := zp 20401095891 6 [19,1073743041,2147483778,17179870224,20401094656] (by decide +kernel)
def qNv := ChoiceCut.zone qCk
def qNy := zab qCk 27924104832 6 [6815744,2148008064,8592033408,17184064512,27917287424] 5 0x7a1015189053116 (by decide +kernel)
def qNw := zak 815552 5 [448,16640,28672,266304,532928,786432] (by decide +kernel)
def qCl := zp 2671488 5 [896,49408,zzN4,2130432,zzN3] (by decide +kernel)
def qNx := ChoiceCut.zone qCl
def qWC := zab qCl 117993472 4 [28672,17305600,34086912,zzN1,83886080] 7 0x3991d95584da20d3da24c (by decide +kernel)
def qNz := zak 2883785 5 [192,262209,zzN4,2097161,2883584] (by decide +kernel)
def qCm := zp 2883657 4 [9,262209,2097160,2097224,2883584,2883592,2883649] (by decide +kernel)
def qOA := ChoiceCut.zone qCm
def qOI := zab qCm 3411977 4 [9,266241,2097160,2101256,3407872,3407880,3411969] 2 0x18c4d4 (by decide +kernel)
def qCn := zp 2150413 4 [13,4097,53252,2097152,2129928] (by decide +kernel)
def qOB := ChoiceCut.zone qCn
def qOo := zab qCn 8590051072 4 [1792,66560,114944,8589934592,zzN22] 5 0x56100a0c9310088 (by decide +kernel)
def qAr := zp 2883785 5 [9,192,262209,2097160,2883712] (by decide +kernel)
def qOD := ChoiceCut.zone qAr
def qOC := zab qAr 3428361 5 [9,20480,266241,2097160,3424256] 3 0x1ce18c4d4 (by decide +kernel)
def qOQ := zab qAr 3428361 5 [9,282625,zzN2,2097160,3407872] 4 0x151ce1944cc (by decide +kernel)
def qOG := zab qAr 6554697 5 [9,1088,262209,2097160,6554624] 2 0x1ca4d6 (by decide +kernel)
def qOF := zak 1397824 5 [1088,66624,86016,266304,zzN2,1310720] (by decide +kernel)
def qOH := zak 3194893 4 [13,1097732,2129928,3145729] (by decide +kernel)
def qCp := zp 23622321538 5 [1408,2147483778,zzN18,23622320128,23622320258,23622321154] (by decide +kernel)
def qON := ChoiceCut.zone qCp
def qOJ := zab qCp 27917297280 5 [1664,2147491968,8589935104,27917287424,27917295744,27917296640] 3 0x82120904d (by decide +kernel)
def qCq := zp 20401094851 5 [3,1073741889,2147483778,20401094656] (by decide +kernel)
def qOP := ChoiceCut.zone qCq
def qOK := zab qCq 20401095874 5 [1216,2147483778,zzN0,20401094656] 3 0x1de00a062 (by decide +kernel)
def qOL := zak 3728000 5 [640,57344,zzN6,zzN2,3703296] (by decide +kernel)
def qCo := zp 3194893 4 [13,1097732,2129928,3145728] (by decide +kernel)
def qOM := ChoiceCut.zone qCo
def qOd := zab qCo 25769854720 4 [49408,zzN22,17179870976,zzN42] 7 0xe56138a0cf5220883c9 (by decide +kernel)
def qOO := zak 23622345984 5 [1280,2147508224,4294984960,zzN0,23622320128] (by decide +kernel)
def qOT := zak 3411977 4 [266241,1048585,2097160,3407872] (by decide +kernel)
def qAu := zp 83908928 4 [2368,20480,16781376,67125504,83886080] (by decide +kernel)
def qRE := ChoiceCut.zone qAu
def qVs := zab qAu 117993472 4 [28672,16781312,34086912,zzN1,84410368] 4 0x2d939821318d (by decide +kernel)
def qQy := zab qAu 872498432 4 [1280,81920,67125504,268502016,872415232] 7 0x2dd38a60a69021c31c190 (by decide +kernel)
def qOU := zab qAu 8589992832 4 [896,8320,16640,57344,zzN22] 7 0x2e138760768820930d18f (by decide +kernel)
def qz := zp 3221225667 4 [192,1073741888,1073741889,3221225472] (by decide +kernel)
def qOV := ChoiceCut.zone qz
def qOe := zab qz 5368729605 4 [20480,1073745920,1073745921,5368709120] 4 0x7e01ce04218c (by decide +kernel)
def qOY := zab qz 5370040320 4 [20480,1073745920,1074008064,5368709120] 5 0x7e01ce01205418c (by decide +kernel)
def qOn := zab qz 6442475904 4 [384,zzN18,4294983936,6442450944] 4 0xe7a004d188 (by decide +kernel)
def qOm := zab qz 12888096768 4 [3145728,4296015872,4296032256,12884901888] 6 0x7e11d500e7a004f194 (by decide +kernel)
def qOk := zab qz 23622321536 4 [384,1408,2147483776,zzN18] 5 0x1e000a7a0062188 (by decide +kernel)
def qOl := zab qz 23622321536 4 [2147483776,zzN0,zzN20,23622320128] 6 0x7c71ca02078a0481a2 (by decide +kernel)
def qOa := zak 23622395264 5 [2147491968,4294968704,17179943936,23622320128] (by decide +kernel)
def qOi := zak 19327444224 4 [16640,90112,2147491840,17179936000,zzN20] (by decide +kernel)
def qOr := zak 8589983788 3 [44,16388,16420,49152,49156,8589934632,zzN10,8589967400,8589983744] (by decide +kernel)
def qOs := zak 56908324160 6 [3392,zzN8,zzN18,4294971648,zzN0] (by decide +kernel)
def qAs := zp 55834578276 6 [100,3392,zzN16,zzN0] (by decide +kernel)
def qPC := ChoiceCut.zone qAs
def qOt := zab qAs 55844015424 6 [3392,9437248,zzN5,zzN0] 2 0x157094 (by decide +kernel)
def qOy := zab qAs 55844015872 6 [3840,9437696,zzN5,zzN0] 3 0x157094189 (by decide +kernel)
def qOw := zab qAs 60129709824 6 [3840,164096,zzN22,zzN0] 5 0x15182108f188209 (by decide +kernel)
def qOv := zak 8590102537 3 [9,4097,4105,135169,167936,zzN10,8590098432,8590098440,8590102528] (by decide +kernel)
def qOz := zak 21474838820 4 [36,2304,4294967332,zzN16,4294967588,4294969604,17179871264,17179871488,21474838788] (by decide +kernel)
def qCu := zp 18253831488 6 [3392,16640,19776,217088,zzN8,17179935744] (by decide +kernel)
def qPe := ChoiceCut.zone qCu
def qPA := zab qCu 25770053376 6 [3840,16640,20224,245760,zzN22,17179935744] 3 0x7a130f189 (by decide +kernel)
def qBt := zp 8589938265 6 [1040,1113,3648,8589935112] (by decide +kernel)
def qPJ := ChoiceCut.zone qBt
def qPB := zab qBt 30064807680 6 [3840,zzN22,zzN0,21474870528] 4 0x201220cf188 (by decide +kernel)
def qPc := zab qBt 30065823488 6 [3840,zzN5,zzN0,25770853888] 6 0x8600202481220d4188 (by decide +kernel)
def qPD := zak 12885950508 3 [44,4294967332,4296015876,4296015908,8589934600,8589934632,8590983176,12884901932,12885950464] (by decide +kernel)
def qPE := zak 1073764672 3 [2368,16384,16640,18752,20480,20736,1073741824,zzN8,1073762304] (by decide +kernel)
def qn := zp 162241 6 [2496,4161,8320,16640,159872] (by decide +kernel)
def qSt := ChoiceCut.zone qn
def qSu := zab qn 162241 6 [4161,8320,16640,18880,159744] 4 0x2d138720d18c (by decide +kernel)
def qQC := zab qn 1073962304 6 [3392,16640,66560,218112,zzN8] 3 0x1e1ca350 (by decide +kernel)
def qPM := zab qn 4308864320 6 [3392,262208,4195328,13894656,zzN5] 7 0x204573921ca206356314 (by decide +kernel)
def qPb := zab qn 4310699776 6 [3840,2097664,4195328,15729664,zzN5] 8 0x204573951ca209189356314 (by decide +kernel)
def qPN := zab qn 8589938297 6 [65,1040,1081,3648,8589935112] 8 0x214453a11ca206189344303 (by decide +kernel)
def qPG := zab qn 8590184192 6 [3840,16640,66560,246784,zzN22] 5 0x211ca18935030f (by decide +kernel)
def qPh := zab qn 21474839909 6 [65,3392,zzN16,zzN0,17179870245] 7 0x204453a01ca206362302 (by decide +kernel)
def qCs := zp 18253747264 4 [1088,135168,zzN8,1073747008,1073877056,zzN0,17179870272,17180005376,18253616192] (by decide +kernel)
def qPH := ChoiceCut.zone qCs
def qPd := zab qCs 25769805352 4 [40,1536,8589935112,8589935144,8589936136,zzN0,17179870248,17179870720,25769805320] 4 0x4457a1189303 (by decide +kernel)
def qCt := zp 8589983789 5 [1,45,16388,49152,8589967369] (by decide +kernel)
def qPI := ChoiceCut.zone qCt
def qPt := zab qCt 8592080940 5 [16388,49152,2097152,2097196,8592064520] 1 0x15 (by decide +kernel)
def qPK := zak 60129545832 6 [40,104,3648,8589935112,zzN0] (by decide +kernel)
def qCz := zp 21877 6 [1344,1360,1397,4161,16644,20480] (by decide +kernel)
def qQM := ChoiceCut.zone qCz
def qPL := zab qCz 3393280 6 [1792,67328,247552,zzN9,2130432,3145728] 8 0x39515101531408f110209189 (by decide +kernel)
def qPO := zak 25770052920 7 [56,3384,16640,249088,zzN10,17179935760] (by decide +kernel)
def qBu := zp 22548581696 5 [3392,zzN0,zzN30,zzN17] (by decide +kernel)
def qPX := ChoiceCut.zone qBu
def qPP := zab qBu 26843549248 5 [3648,zzN0,zzN30,zzN19] 2 0x821209 (by decide +kernel)
def qPW := zab qBu 30064774912 5 [3840,zzN0,zzN17,zzN19] 4 0x7a0821188209 (by decide +kernel)
def qPR := zak 4308600064 4 [1280,4195584,13632512,zzN5] (by decide +kernel)
def qg := zp 3410240 4 [2368,262208,2099520,3145984] (by decide +kernel)
def qQE := ChoiceCut.zone qg
def qUU := zab qg 34340871 4 [7,786432,34078722,34078723] 5 0x5402d9502193201 (by decide +kernel)
def qRX := zab qg 2148413440 4 [zzN7,266240,2147627008,2148016128] 5 0x55f2d151318c20d (by decide +kernel)
def qRV := zab qg 4296280384 4 [2368,262208,4294969664,zzN5] 1 0x560 (by decide +kernel)
def qPx := zab qg 4298113068 4 [44,2097160,4294967340,4296015876] 5 0x4955602c5183202 (by decide +kernel)
def qPS := zab qg 8589983788 4 [44,49152,zzN10,8589967400] 6 0x48e5452e150218f203 (by decide +kernel)
def qPq := zab qg 8589983788 4 [44,16388,8589934636,zzN10] 6 0x48e5612c550f182203 (by decide +kernel)
def qPT := zab qg 8590102537 4 [4097,167936,zzN10,8590102528] 6 0x4805612d150318c20f (by decide +kernel)
def qPU := zab qg 8590102537 4 [9,167936,zzN10,8590098440] 6 0x4805512e150c18320f (by decide +kernel)
def qAH := zp 22853 5 [2368,16644,18692,20480] (by decide +kernel)
def qTK := ChoiceCut.zone qAH
def qRM := zab qAH 83908928 5 [2368,20480,67125504,67127552] 2 0x1809a (by decide +kernel)
def qUZ := zab qAH 201384576 5 [8832,57344,57472,zzN1] 6 0x1b2c731a18908f20d (by decide +kernel)
def qPn := zab qAH 18253812800 5 [1088,200704,17179935744,17180066816] 6 0x1e2d138a3060a2210 (by decide +kernel)
def qPY := zab qAH 21488469248 5 [1280,13631488,17184064512,17192453120] 7 0x202d738a3081940a2216 (by decide +kernel)
def qPg := zab qAH 25769805368 5 [56,1536,17179870224,17179870256] 7 0x212c538a3091830a2204 (by decide +kernel)
def qCv := zp 4304405556 5 [1024,1076,9438224,4296015876] (by decide +kernel)
def qPm := ChoiceCut.zone qCv
def qPZ := zab qCv 8590099512 5 [1024,1080,164880,zzN10] 4 0x8215d108350f (by decide +kernel)
def qPa := zak 8590118925 6 [13,16388,20485,184320,zzN10] (by decide +kernel)
def qPf := zak 21477986048 6 [3840,2097664,3145728,zzN5,4298115840] (by decide +kernel)
def qDG := zp 929984 4 [192,zzN7,266304,zzN6,532672,786432,790720] (by decide +kernel)
def qRv := ChoiceCut.zone qDG
def qPi := zab qDG 6293048 4 [56,1536,2097672,4195344,4195856,6291456,6293000] 7 0x4454951ca3443031894d6 (by decide +kernel)
def qAd := zp 5368711492 4 [1073741892,zzN16,5368709124] (by decide +kernel)
def qPz := ChoiceCut.zone qAd
def qPj := zab qAd 5369760064 4 [1074790464,zzN5,5369757696] 1 0x94 (by decide +kernel)
def qPs := zab qAd 12884934700 4 [4295000068,zzN10,12884934656] 6 0x2c57a082118220308f (by decide +kernel)
def qPw := zab qAd 12884934700 4 [44,8589934632,zzN10] 6 0x2e078582118220f083 (by decide +kernel)
def qPu := zab qAd 12885953280 4 [zzN5,8590983680,12885950464] 5 0x7a0821188209094 (by decide +kernel)
def qCx := zp 8590169721 7 [1600,1657,4161,5697,66576,233472,8589967880] (by decide +kernel)
def qQD := ChoiceCut.zone qCx
def qPp := zab qCx 8590182204 7 [60,1792,16644,18180,66576,247552,8589967880] 6 0x44500e4043c3302188 (by decide +kernel)
def qPr := zak 4300211252 5 [1076,4195344,5243904,4296015876] (by decide +kernel)
def qPy := zak 8589987853 4 [13,53252,8589938697,zzN10] (by decide +kernel)
def qQA := zak 55834578277 6 [37,65,3392,3393,zzN16,zzN0] (by decide +kernel)
def qQI := zak 60129545728 4 [3584,42949675520,51539610624] (by decide +kernel)
def qQJ := zak 8590102585 5 [57,4097,167936,zzN10,8590102569] (by decide +kernel)
def qCy := zp 89205 6 [53,3136,3189,4161,16388,66576] (by decide +kernel)
def qQK := ChoiceCut.zone qCy
def qSe := zab qCy 162183 6 [2432,4097,8322,16644,159744,162176] 7 0x38028715140130218810d (by decide +kernel)
def qQL := zak 21474987268 6 [3328,4294983940,zzN0,17180017664,17180017668] (by decide +kernel)
def qQQ := zak 1398080 5 [1344,87360,266304,zzN9,1377600] (by decide +kernel)
def qQU := zak 18253614161 5 [17,1024,3153,1073741889,17179870224] (by decide +kernel)
def qDA := zp 3657 4 [65,1033,1544,3648] (by decide +kernel)
def qQX := ChoiceCut.zone qDA
def qQV := zab qDA 23872 4 [3392,5184,16640,21504] 4 0xe0cc188248 (by decide +kernel)
def qQu := zak 872498432 5 [1280,83200,67125504,67191040,268502016] (by decide +kernel)
def qQw := zak 16922688 3 [2112,10304,141312,zzN7,16777216,16779328,16781376,16912384,16920576] (by decide +kernel)
def qQx := zak 872499456 4 [2304,81920,84224,67125504,268503296,872415232] (by decide +kernel)
def qRA := zak 889410560 6 [1024,217088,16781312,zzN1,268502016,268653568] (by decide +kernel)
def qo := zp 2622120 5 [640,zzN4,2097672,2622080] (by decide +kernel)
def qTB := ChoiceCut.zone qo
def qSx := zab qo 3194920 5 [49152,zzN2,2129928,3194880] 3 0x1ce4d424f (by decide +kernel)
def qRb := zab qo 8937856 5 [16640,24576,24960,zzN6] 6 0x1571ce54e0d34c824d (by decide +kernel)
def qRc := zab qo 9462144 5 [384,8320,24960,zzN9] 5 0x15754e0d44cd248 (by decide +kernel)
def qRC := zab qo 83908672 5 [20480,16781376,zzN1,83906560] 6 0x14b1ce5580c64da24c (by decide +kernel)
def qUL := zab qo 134217931 5 [11,130,192,195] 4 0x15b5404c6241 (by decide +kernel)
def qRB := zab qo 285348928 5 [1088,16781376,zzN15,285213760] 6 0x1511ca5580cc4dc246 (by decide +kernel)
def qRL := zab qo 805389568 5 [16640,81920,83200,268502016] 6 0x15d1ce54a0dc4c8250 (by decide +kernel)
def qRD := zak 83908928 4 [2368,20480,16781376,67129600,83886080] (by decide +kernel)
def qRP := zak 1073885376 3 [192,8320,8384,zzN7,143488,1073741824,1073742016,zzN8,1073885184] (by decide +kernel)
def qBz := zp 16806 4 [384,386,16384,16644,16768,16772] (by decide +kernel)
def qSk := ChoiceCut.zone qBz
def qRR := zab qBz 2157584384 4 [139264,1187840,2147483648,2147622912,2148016128,2148147200] 6 0x15739f1d105409320d (by decide +kernel)
def qRY := zab qBz 4304931072 4 [2304,526592,4294967296,4294969600,zzN5,4296018176] 5 0x1573a01cb053094 (by decide +kernel)
def qRS := zak 2157469696 4 [24576,zzN2,9453568,2147483648,2147508224,2148016128,2148032512] (by decide +kernel)
def qDE := zp 2156396736 4 [192,2147483712,2148008064] (by decide +kernel)
def qRW := ChoiceCut.zone qDE
def qRT := zab qDE 4304424960 4 [20480,4294971392,4296032256] 4 0x1ce7e018c4d4 (by decide +kernel)
def qRp := zak 9986432 5 [24576,24960,532864,zzN9] (by decide +kernel)
def qAI := zp 22853 4 [5,2368,4161,20485,20740] (by decide +kernel)
def qTP := ChoiceCut.zone qAI
def qSg := zab qAI 24998 4 [38,384,8322,24836,24960] 5 0x2c500718120230d (by decide +kernel)
def qTg := zab qAI 24998 4 [38,8578,16644,24576,24960] 7 0x2c500e38718220108d301 (by decide +kernel)
def qTC := zab qAI 143555 4 [3,195,4161,8386,zzN7] 5 0x2d138718c20d081 (by decide +kernel)
def qTY := zab qAI 2622122 4 [42,524930,2097672,zzN3,2622080] 7 0x2c5015387183201093309 (by decide +kernel)
def qRt := zab qAI 9986432 4 [384,24960,zzN6,1073408,9961472] 6 0x2d700719321409430d (by decide +kernel)
def qRu := zak 16806 3 [38,130,162,384,386,16384,16644,16768,16772] (by decide +kernel)
def qRw := zak 1329472 3 [2368,16384,18688,18752,262208,zzN9,1310720,1310784,1327360] (by decide +kernel)
def qDH := zp 2622122 4 [32,42,640,524418,524930,2097672,zzN3] (by decide +kernel)
def qRz := ChoiceCut.zone qDH
def qSC := zab qDH 3194924 4 [32,44,49152,1064964,1097732,2129928,3145728] 4 0x1ce24f4d4042 (by decide +kernel)
def qSB := zak 162247 7 [2496,4161,8322,16644,159744] (by decide +kernel)
def qDI := zp 24998 4 [38,384,8578,16644,16676,24576,24962] (by decide +kernel)
def qSD := ChoiceCut.zone qDI
def qSS := zab qDI 9986432 4 [384,24576,zzN6,1073408,1073536,8921216,9961472] 5 0x157387093348054 (by decide +kernel)
def qCA := zp 2622122 4 [42,640,524418,2097672,2097706,2097800,2621960,2622080,2622088] (by decide +kernel)
def qSr := ChoiceCut.zone qCA
def qSE := zab qCA 2794112 4 [640,172032,zzN6,2130432,2130560,2269696,2622080,2654720,2654848] 3 0x15104d0cf (by decide +kernel)
def qSL := zab qCA 3194924 4 [44,49152,1064964,2129928,2129964,2146312,3178504,3194880,3194888] 4 0x1ce0424d424f (by decide +kernel)
def qDJ := zp 1997248 6 [2496,159744,162240,266304,zzN6,zzN9,1835008] (by decide +kernel)
def qSF := ChoiceCut.zone qDJ
def qSl := zab qDJ 3861376 6 [2944,188416,191360,zzN6,zzN9,2130432,3670016] 3 0x49518930f (by decide +kernel)
def qDN := zp 2099785 3 [9,65,73,2624,2097152,2097161,2097217,2097225,2097672] (by decide +kernel)
def qSZ := ChoiceCut.zone qDN
def qSG := zab qDN 2265097 3 [9,4097,4105,167936,2097152,2097161,2101249,2101257,2129928] 3 0x2d124f18c (by decide +kernel)
def qSO := zak 2796032 4 [2560,172032,535040,2130432,2271744,zzN3,2632192] (by decide +kernel)
def qDK := zp 9056448 4 [192,131072,zzN7,zzN6,8912896,8917056,8917184] (by decide +kernel)
def qSP := ChoiceCut.zone qDK
def qTL := zab qDK 9460032 4 [2048,2368,20480,zzN9,9437184,9441344,9457728] 5 0x44b1ce34818c4d4 (by decide +kernel)
def qDL := zp 24966 4 [6,384,16644,24576,24960,24962,24964] (by decide +kernel)
def qSQ := ChoiceCut.zone qDL
def qSR := zab qDL 24966 4 [6,384,8322,24576,24960,24962,24964] 3 0x1ce042348 (by decide +kernel)
def qST := zak 10102784 3 [2048,139264,141312,534528,1187840,1189888,9568256,9961472,9963520] (by decide +kernel)
def qDQ := zp 2794112 4 [640,172032,zzN6,2130432,2269824,zzN3,2654720] (by decide +kernel)
def qSj := ChoiceCut.zone qDQ
def qSV := zab qDQ 3197696 4 [2816,49152,zzN9,2130432,2149120,3145728,3179008] 5 0x44b1ce4d434824f (by decide +kernel)
def qDM := zp 18788 3 [36,100,2368,16384,16420,16644,16676,18724,18752] (by decide +kernel)
def qSW := ChoiceCut.zone qDM
def qSc := zab qDM 143522 3 [34,128,162,4130,8322,8354,139426,zzN7,143488] 5 0x2d138718c08120d (by decide +kernel)
def qDO := zp 2622090 4 [8,10,640,524418,zzN3,2622080] (by decide +kernel)
def qSb := ChoiceCut.zone qDO
def qSX := zab qDO 3194892 4 [8,12,49152,1064964,3145728,3194880] 4 0x1ce04224f4d4 (by decide +kernel)
def qSf := zak 9056384 3 [128,139392,zzN7,143488,zzN6,8912896,8913024,8916992,8921216] (by decide +kernel)
def qSh := zak 20525 5 [4097,4105,16388,20480,20485] (by decide +kernel)
def qSm := zak 18919 6 [65,130,167,2496,16384,16644] (by decide +kernel)
def qCB := zp 929984 5 [192,139392,zzN7,zzN6] (by decide +kernel)
def qSw := ChoiceCut.zone qCB
def qSq := zab qCB 1333568 5 [2368,264256,266304,1310720] 7 0x48e44b1ce1943084c8354 (by decide +kernel)
def qSn := zab qCB 2622122 5 [42,2097192,2097672,zzN3] 7 0x4874451d51933014c9343 (by decide +kernel)
def qAA := zp 22853 4 [5,2368,4161,20740,20741] (by decide +kernel)
def qTA := ChoiceCut.zone qAA
def qTG := zab qAA 22853 4 [2368,4165,16644,20480,20549] 3 0xe18808c (by decide +kernel)
def qTM := zab qAA 24998 4 [38,384,8322,24836,24964] 5 0x2c500718108830d (by decide +kernel)
def qTN := zab qAA 143555 4 [192,4163,4291,8322,zzN7] 7 0x2d100738718d08d20c301 (by decide +kernel)
def qTQ := zab qAA 143555 4 [3,4161,8386,8387,zzN7] 5 0x2d138718c08120d (by decide +kernel)
def qTE := zab qAA 2622122 4 [42,524930,2097672,zzN3,2622082] 7 0x2c5015387183093201309 (by decide +kernel)
def qSo := zab qAA 9986432 4 [24576,532864,549248,zzN9,9961472] 7 0x2d700e38719408d213313 (by decide +kernel)
def qAx := zp 22853 4 [2368,4161,4165,16644,20480] (by decide +kernel)
def qTV := ChoiceCut.zone qAx
def qTi := zab qAx 24998 4 [38,8322,8578,16644,24576] 5 0x2c500720230d181 (by decide +kernel)
def qTX := zab qAx 143555 4 [192,4161,4163,8322,zzN7] 5 0x2d138720d081306 (by decide +kernel)
def qSp := zab qAx 3197696 4 [2816,zzN9,1097984,2130432,3145728] 6 0x39501520908f314189 (by decide +kernel)
def qDT := zp 24998 4 [38,8578,16644,24576,24706] (by decide +kernel)
def qTT := ChoiceCut.zone qDT
def qSs := zab qDT 2794112 4 [172032,533120,2130432,zzN3,2629760] 6 0x15139508f209353053 (by decide +kernel)
def qSv := zak 2097834 4 [42,130,162,640,642,2097194] (by decide +kernel)
def qTF := zak 2146348 3 [44,16388,16428,49152,49156,2097152,2097196,2129928,2146312] (by decide +kernel)
def qDS := zp 2099816 4 [2624,2097256,2097672,2099776] (by decide +kernel)
def qTI := ChoiceCut.zone qDS
def qTH := zab qDS 2265128 4 [167936,2101288,2129928,2265088] 3 0x2d124f18c (by decide +kernel)
def qTW := zak 16806 3 [38,386,16644,16770] (by decide +kernel)
def qTc := zak 2097386 5 [130,192,194,2097160,2097216] (by decide +kernel)
def qTd := zak 162245 6 [5,2496,4161,8320,16644,159809] (by decide +kernel)
def qTe := zak 158149 6 [5,65,2497,8320,16644,155648] (by decide +kernel)
def qUH := zak 134742667 6 [11,640,524289,524418] (by decide +kernel)
def qUK := zak 134275968 5 [8320,16640,25472,57344,58240] (by decide +kernel)
def qAK := zp 37249024 5 [24576,zzN2,3162112,3686400] (by decide +kernel)
def qUW := ChoiceCut.zone qAK
def qVO := zab qAK 83906752 5 [20480,20608,20672,zzN1] 5 0x65854735a4c650c (by decide +kernel)
def qVS := zab qAK 101474304 5 [24576,zzN1,67387392,67911680] 2 0x55251a (by decide +kernel)
def qUd := zab qAK 136364044 5 [16388,49152,2113540,2113548] 4 0x65b34f4c3502 (by decide +kernel)
def qUa := zab qAK 201347081 5 [20480,20481,20489,zzN1] 5 0x65b54035a4c350c (by decide +kernel)
def qUS := zab qAK 201351808 5 [24576,24704,25216,zzN1] 5 0x65b54735a4c951a (by decide +kernel)
def qUT := zak 136839816 5 [640,zzN4,zzN3,136839808] (by decide +kernel)
def qUc := zak 16777415 4 [1,7,130,194] (by decide +kernel)
def qCD := zp 100688256 5 [384,24960,67125504] (by decide +kernel)
def qUj := ChoiceCut.zone qCD
def qUl := zab qCD 117469184 5 [28672,16781312,83906560] 3 0x1d868d20c (by decide +kernel)
def qVQ := zab qCD 117469184 5 [28672,33562624,100687872] 5 0x6581d868c34c20c (by decide +kernel)
def qDZ := zp 33555667 5 [1043,1216,1232,33554562] (by decide +kernel)
def qVA := ChoiceCut.zone qDZ
def qVB := zab qDZ 38536384 5 [1216,4195520,4981760,34078848] 3 0x12053116 (by decide +kernel)
def qVE := zak 134238221 5 [16388,16397,20480,20493,134217736] (by decide +kernel)
def qVN := zak 100687875 5 [3,24576,33579010,67108865,zzN1] (by decide +kernel)
def qVU := zak 117469248 5 [28672,33562624,zzN1,100687936] (by decide +kernel)
def qVV := zak 34341059 5 [195,786624,34078850] (by decide +kernel)
def qVZ := zak 218157064 5 [53248,16781320,zzN1,134250504] (by decide +kernel)
def qVh := zak 134270989 4 [13,16388,53248,134221837,134250504] (by decide +kernel)
def qNT: ChoiceCut:= .observe k2d3 [(0,8256),(5,34847),(2,674)] k2d3valid
def qNU: ChoiceCut:= .observe k2d3 [(1,414),(3,17058)] k2d3valid
def qNV: ChoiceCut:= .observe k2d3 [(1,57888),(3,66210)] k2d3valid
def qOp: ChoiceCut:= .observe k3d3 [(14,1573313),(4,124898)] k3d3valid
def qOq: ChoiceCut:= .observe k3d3 [(14,2154957),(4,133090)] k3d3valid
def qQi: ChoiceCut:= .observe k2d3 [(0,34080),(5,25310),(4,674)] k2d3valid
def qQj: ChoiceCut:= .observe k2d3 [(0,25374),(5,33504),(4,674)] k2d3valid
def qQk: ChoiceCut:= .observe k3d3 [(17,25310),(7,674),(3,34080)] k3d3valid
def qQl: ChoiceCut:= .observe k2d3 [(0,61984),(5,38987),(2,674)] k2d3valid
def qQm: ChoiceCut:= .observe k3d3 [(17,33504),(7,674),(3,25374)] k3d3valid
def qQo: ChoiceCut:= .observe k2d3 [(0,32928),(5,25310),(4,674)] k2d3valid
def qQp: ChoiceCut:= .observe k2d3 [(0,12702),(5,38987),(2,674)] k2d3valid
def qQq: ChoiceCut:= .observe k2d3 [(0,34080),(5,37601),(4,674)] k2d3valid
def qQr: ChoiceCut:= .observe k3d3 [(17,34827),(6,674),(3,82334)] k3d3valid
def qQs: ChoiceCut:= .observe k2d3 [(0,8606),(5,34827),(2,674)] k2d3valid
def qQt: ChoiceCut:= .observe k3d3 [(17,37601),(7,674),(3,34080)] k3d3valid
def qRN: ChoiceCut:= .observe k3d3 [(13,1671900),(1,50193)] k3d3valid
def qRO: ChoiceCut:= .observe k2d3 [(0,25433),(5,50705),(2,922)] k2d3valid
def qRn: ChoiceCut:= .observe k3d3 [(5,54348),(11,128215)] k3d3valid
def qTo: ChoiceCut:= .observe k3d2 [(0,5030295),(16,53713)] k3d2valid
def qTp: ChoiceCut:= .observe k3d2 [(9,3703627),(1,8261)] k3d2valid
def qTq: ChoiceCut:= .observe k3d2 [(0,2437195),(10,86213)] k3d2valid
def qTr: ChoiceCut:= .observe k3d2 [(9,1888785),(1,4229)] k3d2valid
def qTs: ChoiceCut:= .observe k3d2 [(0,1626187),(16,49169)] k3d2valid
def qTt: ChoiceCut:= .observe k3d2 [(0,3178641),(16,24587)] k3d2valid
def qTu: ChoiceCut:= .observe k3d2 [(15,1572939),(2,50001)] k3d2valid
def qTw: ChoiceCut:= .observe k3d2 [(0,2150475),(10,57477)] k3d2valid
def qTx: ChoiceCut:= .observe k3d2 [(9,3678981),(1,33163)] k3d2valid
def qTy: ChoiceCut:= .observe k3d2 [(0,3440785),(10,28741)] k3d2valid
def qTz: ChoiceCut:= .observe k3d2 [(15,291205),(2,54033)] k3d2valid
def qUA: ChoiceCut:= .observe k3d2 [(15,3145873),(2,25099)] k3d2valid
def qUB: ChoiceCut:= .observe k3d2 [(1,12357),(10,86603),(8,1223)] k3d2valid
def qUC: ChoiceCut:= .observe k3d2 [(12,13446),(10,86603),(8,1223)] k3d2valid
def qUD: ChoiceCut:= .observe k3d2 [(15,1647819),(2,50001)] k3d2valid
def qUE: ChoiceCut:= .observe k3d2 [(0,311685),(16,53713)] k3d2valid
def qUF: ChoiceCut:= .observe k3d2 [(1,25099),(10,785),(8,142)] k3d2valid
def qVC: ChoiceCut:= .observe k2d3 [(0,4288),(5,79451),(4,454)] k2d3valid
def qWE: ChoiceCut:= .observe k2d3 [(1,29529),(3,33690)] k2d3valid
def qWF: ChoiceCut:= .observe k2d3 [(6,57480),(0,12891)] k2d3valid

def qDx (i: Nat): ChoiceCut:= (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then zc0 else zc1) else (if Nat.ble i 2 then zc2 else zc3)) else (if Nat.ble i 5 then (if Nat.ble i 4 then zc4 else zc5) else (if Nat.ble i 6 then zc6 else zc7)))
def qDw (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x105079716686231c40c8d3400a0f2628f27123400900c88204e00e9132006160000022240078e18009a9009c5950029d1b1c309972e440152a4850f224c70e149048f183899a4c20d802430029540060f1054788185800e4e21e8c12485472854d8e16744881c48590142c58818008001e2858000000081e00b0f003c9130038000009070b2a348891c586001a3451a229888d104c6803e28aa1002c01a242098e3c40e142c31211324858d16005881ecd4001a8c5151600692262c68c10447193a55209180048e2e4c494100000042385980040023803840d1c004180000e12 else 0x3491a000080044c4d1a1634aaa1c2c500423c78b2a4c40e0000038)) >>> ((i &&& 255)*7)) &&& 0x7f
def qDu (i: Nat): Nat:=
  let j:= i >>> 8
  ((0xe0080002c72d220010300b10203004a0011000801000060030420050c630200601614100510a1c40001000000001400400c014030008400020728a1000002820400010000000001410810024400001c9080042001002040082180002040080) >>> ((i &&& 255)*6)) &&& 0x3f
def qDv (key: Nat): Nat:=
  stT key fun h =>
  let d:= qDu ((h >>> 17) &&& 127)
  let v:= qDw ((h + d*((h >>> 8) ||| 1)) % 287)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qAB: Roster:= ⟨qDx,qDv⟩
def qET (i: Nat): ChoiceCut:= (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 0 then zc8 else (if Nat.ble i 1 then zc9 else qNR)) else (if Nat.ble i 3 then qNa else (if Nat.ble i 4 then qCj else qNt))) else (if Nat.ble i 8 then (if Nat.ble i 6 then qOE else (if Nat.ble i 7 then qBs else qCr)) else (if Nat.ble i 9 then qOj else (if Nat.ble i 10 then qOu else qPF))))
def qES (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x125c011120058f003c41dc6b4b001cb21397a0228020b8cca10d69003a78f2464ec000325048010845089a21a10b05ca8e962c59700759b300208165480c80ac7c49842f40502a02f221c00f164e68e0a0094008149cc208a4458f5e4cda45b94d566a5538a224aa1d0001eab109a28a5e00880383cb0a5c0060b268d7a0307a90018c4fa888008802f0e291bc2c0202624ab60100d8e3c2cfbf000000000544801a28e8d148272066844a6169901a1e2452c3b3c00d3c0001c383c41018840001ac0b80009800000885ba008442e0035e9b383050f00fcd9d222800d1a21109 else 0x140038a801e652bb202e3a83a49b803e2d31d1cddb8c1a4d4883cb932774340101a2cb115288f932f0053114a8eb94e60ba64401b9c0185d984490e1f26cc000002060018d8f131e22e980001e8b765c8a4283e0003200ab6511dc80000078000280000034e085070025382da3192017c0)) >>> ((i &&& 255)*7)) &&& 0x7f
def qEQ (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x2204280188408000041000214005020c0070610b890c3c497080020302402430e502000000682060820044107830404004061010900049870e0010e14040032200007060410702240040c1010606184830c10080100c0001a44100020848000002870000081061058404001860408080) >>> ((i &&& 255)*7)) &&& 0x7f
def qER (key: Nat): Nat:=
  stT key fun h =>
  let d:= qEQ ((h >>> 17) &&& 127)
  let v:= qES ((h + d*((h >>> 8) ||| 1)) % 385)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qAC: Roster:= ⟨qET,qER⟩
def qEq (i: Nat): ChoiceCut:= (if Nat.ble i 6 then (if Nat.ble i 2 then (if Nat.ble i 0 then qCr else (if Nat.ble i 1 then qBs else qPQ)) else (if Nat.ble i 4 then (if Nat.ble i 3 then qBv else qPl) else (if Nat.ble i 5 then qPv else qQG))) else (if Nat.ble i 10 then (if Nat.ble i 8 then (if Nat.ble i 7 then qQR else qQc) else (if Nat.ble i 9 then qQn else qQv)) else (if Nat.ble i 12 then (if Nat.ble i 11 then qRF else qRQ) else (if Nat.ble i 13 then qRZ else qRk))))
def qEp (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x480001e0096f0800346288420d7618600008e2b26e8a204ca00d868001f4d962c752d5302060a1602c3f1e3461f8260015147c0090001c802b0bdb068004ad2c26e0a882c4d03a2c53a1a75180ac3c94c12a19fe) >>> ((i &&& 255)*7)) &&& 0x7f
def qEn (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x1d141102a104800040500000010e300c0118820) >>> ((i &&& 255)*5)) &&& 0x1f
def qEo (key: Nat): Nat:=
  stT key fun h =>
  let d:= qEn ((h >>> 17) &&& 31)
  let v:= qEp ((h + d*((h >>> 8) ||| 1)) % 97)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qp: Roster:= ⟨qEq,qEo⟩
def qFP (i: Nat): ChoiceCut:= (if Nat.ble i 13 then (if Nat.ble i 6 then (if Nat.ble i 2 then (if Nat.ble i 0 then qAf else (if Nat.ble i 1 then qAv else qBy)) else (if Nat.ble i 4 then (if Nat.ble i 3 then zc0 else qSY) else (if Nat.ble i 5 then qDP else qDR))) else (if Nat.ble i 9 then (if Nat.ble i 7 then qTD else (if Nat.ble i 8 then qTO else qTZ)) else (if Nat.ble i 11 then (if Nat.ble i 10 then qTk else qTv) else (if Nat.ble i 12 then qUG else qUQ)))) else (if Nat.ble i 20 then (if Nat.ble i 16 then (if Nat.ble i 14 then qUb else (if Nat.ble i 15 then qUm else qDY)) else (if Nat.ble i 18 then (if Nat.ble i 17 then qVF else qVP) else (if Nat.ble i 19 then qVa else qDc))) else (if Nat.ble i 24 then (if Nat.ble i 22 then (if Nat.ble i 21 then qVv else qWG) else (if Nat.ble i 23 then qWH else qWI)) else (if Nat.ble i 26 then (if Nat.ble i 25 then qWJ else qDe) else (if Nat.ble i 27 then qWK else qWL)))))
def qFO (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x260019e2616b30151600002800a6149a1c0019001000480013ed4414270e660032351015143a000d6360b6005000650d1d0b00006b15681c1164160c23004e27165326000a0ece214b124c4c0017187e000044172300dd0e001c27520067661c09131600a23f440026670018000060136200ce510000607c00100b08003d262508ca4d2011530f10001e1b14002c0a29232e0a79e9603715167b64480d0b0f0a230a1800000fda1c0a0b004d37174e1c00111a000013170e000a1018111e090a0e20122a3a79000b1100201f08008b6b000030001f00cd332664169f2038404a3fa0000ba20a3d1400bd00820813392900154a0822126b16092cc8080e211632 else (if Nat.ble j 1 then 0x26ae1a76003beb250f635c003b0d17394b6c0e1e003853381411150f08c032002200301c190008176127000e08000036151419000053091400eb131b17a7486414003bac3c0008500f000009160031413f314b992c09002e0a7a10116d00ea21720e0013eb290047009e120e000008001f0011731fb0005654000b0909201630122d0c1a171f3618303c481b552300003f0b34d51100ce58085a631120961f260d0023101423435113000a0a7d0011181600a1e41c1e0d6a8a160e114f0f00511a000e0916000919100014150c6700390e094a081a68001815113073250a00000ad524570b221e26821e090e0d0010ec002b6d1e986c0c70000d0a0808186117 else 0x126789000f2354e6c80022240e0e1e002011102a659856000a3238eb2431478667099e760c0f7b554e386ec3100c006156006219a11d66ca0ba731140a201e0bcb0d70210f22004800180e460032371317))) >>> ((i &&& 255)*8)) &&& 0xff
def qFM (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x80018f20d808420001081c34800d10d61001800a4030040628e1b00c2528065980600142c0b80213000001c2d4808a08200100308c03488a008086024400000008040000002802000d643004408001184000152300c21300000108000020204213002030c00080200040118400180030a405024090800120041001021000001802104c2000200082200004088201001d094010000310003104210904208040) >>> ((i &&& 255)*5)) &&& 0x1f
def qFN (key: Nat): Nat:=
  stT key fun h =>
  let d:= qFM ((h >>> 17) &&& 255)
  let v:= qFO ((h + d*((h >>> 8) ||| 1)) % 593)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qq: Roster:= ⟨qFP,qFN⟩
def qFn (i: Nat): ChoiceCut:= (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then qAv else qWM) else (if Nat.ble i 2 then qAf else qDR)) else (if Nat.ble i 5 then (if Nat.ble i 4 then qDf else qWN) else (if Nat.ble i 6 then qWO else qWP))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then qWQ else qWR) else (if Nat.ble i 10 then qDY else qWS)) else (if Nat.ble i 13 then (if Nat.ble i 12 then qWT else qWU) else (if Nat.ble i 14 then qWV else qWW))))
def qFm (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x611735373b4a004d00170014745300540011677b12650000004c085b002c34003f001628143b0b1c2451007c480c002117000c000056124d163b162c474d82000f1385371314131e0e51150b0017731e004c10756f140b091379097e151c120a) >>> ((i &&& 255)*8)) &&& 0xff
def qFk (i: Nat): Nat:=
  let j:= i >>> 8
  ((0xdb42000800000467008040023014247018401c01) >>> ((i &&& 255)*5)) &&& 0x1f
def qFl (key: Nat): Nat:=
  stT key fun h =>
  let d:= qFk ((h >>> 17) &&& 31)
  let v:= qFm ((h + d*((h >>> 8) ||| 1)) % 97)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qr: Roster:= ⟨qFn,qFl⟩
def qGO (i: Nat): ChoiceCut:= (if Nat.ble i 15 then (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then qWX else qWY) else (if Nat.ble i 2 then qBy else qWZ)) else (if Nat.ble i 5 then (if Nat.ble i 4 then qWa else qWb) else (if Nat.ble i 6 then qDg else qWc))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then qCE else qWd) else (if Nat.ble i 10 then qWe else qWf)) else (if Nat.ble i 13 then (if Nat.ble i 12 then qWg else qWh) else (if Nat.ble i 14 then qWi else qWj)))) else (if Nat.ble i 23 then (if Nat.ble i 19 then (if Nat.ble i 17 then (if Nat.ble i 16 then qWk else qWl) else (if Nat.ble i 18 then qWm else qWn)) else (if Nat.ble i 21 then (if Nat.ble i 20 then qWo else qWp) else (if Nat.ble i 22 then qWq else qWr))) else (if Nat.ble i 27 then (if Nat.ble i 25 then (if Nat.ble i 24 then qWs else qWt) else (if Nat.ble i 26 then qWu else qWv)) else (if Nat.ble i 29 then (if Nat.ble i 28 then qNS else qNT) else (if Nat.ble i 30 then qNU else qNV)))))
def qGN (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x6400ad2d8e800370d8f9de0014038382a0e834340004040184009a7496300b0cc28222b06c1057119182800058301cf105198181600030000e0002da2420c2d03c000a8f4ba32060281eaa0007830333b080b00000000764421028663d1b9115c000d10c3c3c370481a53318000037060fc000c690b0002c3587c00570008864190784c3e0809ab4003128ae83842080b8281d1b90480430b3387897310281cbf0b1881e0f0702ccc000003818583004000fb6bb14143e159c1542f2e028940c17800000d00000000800098aa00040a0005055001e6001402c1e3818844002f0010c2c122302940342091498160784c7441180001e44242d4700007050240d00128003c0d8281a270780000090e838a80d7a1fc001c000f062f2180280032 else (if Nat.ble j 1 then 0x36000000b0004208259801c3437024102e1f1989e080493d8400059f83209288cc8e4018069ae002e00000572184c883f2a9794e3f060f56c47050000041060ec1c001a0c41a2f1c98c4a750902d580026134000d0d894001300120263100000241a238b800000797000271d070b6cd438b82c160015cdc770ebd604130a8d5ea002f1640000178006e002209830005e00026d90ab9c3e3936840680a368003e0d0a3643e2e418c000001735c304828800320b00040263709034201f178388a420dad0ace1000b0180c0783800470003dea30048e00000520441a1b0b94084336a8801c5a000bc289f0492812620887c703d2100000250da30a400000d41c620c15474232d89c243c00180002c148f800160011c004508ad01e0a158902400 else 0x2db0ba048256a19000b8348e8180052002b9b9ee450007c8219000c520650906d320e291c452002083c183d000e964390021034132887c7e1d1a10c80330003016ee0f148220800000802028184161504185ee4c))) >>> ((i &&& 255)*9)) &&& 0x1ff
def qGL (i: Nat): Nat:=
  let j:= i >>> 8
  ((0xc02450082170378c23200042254099000134e600281004e224c41000620394d001b68000c0016033c052914319446290e300400208201006410001300208140009e420800500109000a100401010022000000020104602040000580000802206000420008a01000000005118e73080800c470016048022000611018210020100011000008801080004006000400204801800419c201812610c000800008080) >>> ((i &&& 255)*5)) &&& 0x1f
def qGM (key: Nat): Nat:=
  stT key fun h =>
  let d:= qGL ((h >>> 17) &&& 255)
  let v:= qGN ((h + d*((h >>> 8) ||| 1)) % 587)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qt: Roster:= ⟨qGO,qGM⟩
def qGp (i: Nat): ChoiceCut:= (if Nat.ble i 12 then (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 0 then qCg else (if Nat.ble i 1 then qNW else qCh)) else (if Nat.ble i 3 then qNX else (if Nat.ble i 4 then qNY else qNZ))) else (if Nat.ble i 8 then (if Nat.ble i 6 then qNb else (if Nat.ble i 7 then qNc else qDf)) else (if Nat.ble i 10 then (if Nat.ble i 9 then qNd else qNe) else (if Nat.ble i 11 then qNf else qNg)))) else (if Nat.ble i 18 then (if Nat.ble i 15 then (if Nat.ble i 13 then qNh else (if Nat.ble i 14 then qNi else qNj)) else (if Nat.ble i 16 then qNk else (if Nat.ble i 17 then qNl else qNm))) else (if Nat.ble i 21 then (if Nat.ble i 19 then qNn else (if Nat.ble i 20 then qNo else qNp)) else (if Nat.ble i 23 then (if Nat.ble i 22 then qBq else qNq) else (if Nat.ble i 24 then qNr else qBr)))))
def qGo (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x9e001c7033000c554c1225083a15760a131600383a431b1b00b30a00c400335b263a36130000114c65101c1f00004ab9165b0f1c410000171019541300001e6a0c169a00451f100b00270e000000170c815e670aa51b00549b138910080019000e5b4700a7ce2f151836181a79c1351b21651f230042281aa71450001d001515a951001a6a4e0044003a001d0b100a000a0e000c001f89000910462000006f0f31130000b346480034355a73d71b4741126f3542001b003423225b000b0813430e1b00230941374376cb0037923c0912463600323638461a130b1e3519aa2040313456000d4c37) >>> ((i &&& 255)*8)) &&& 0xff
def qGm (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x186f09fa101a0028014103da1aa04284610a8340048008803308c70800c0d43f18402634e5184e1) >>> ((i &&& 255)*5)) &&& 0x1f
def qGn (key: Nat): Nat:=
  stT key fun h =>
  let d:= qGm ((h >>> 17) &&& 63)
  let v:= qGo ((h + d*((h >>> 8) ||| 1)) % 231)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qu: Roster:= ⟨qGp,qGn⟩
def qHS (i: Nat): ChoiceCut:= (if Nat.ble i 24 then (if Nat.ble i 11 then (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 0 then qNs else (if Nat.ble i 1 then qNu else qNv)) else (if Nat.ble i 3 then qNw else (if Nat.ble i 4 then qNx else qNy))) else (if Nat.ble i 8 then (if Nat.ble i 6 then qNz else (if Nat.ble i 7 then qOA else qOB)) else (if Nat.ble i 9 then qOC else (if Nat.ble i 10 then qOD else qOF)))) else (if Nat.ble i 17 then (if Nat.ble i 14 then (if Nat.ble i 12 then qOG else (if Nat.ble i 13 then qOH else qOI)) else (if Nat.ble i 15 then qOJ else (if Nat.ble i 16 then qOK else qOL))) else (if Nat.ble i 20 then (if Nat.ble i 18 then qOM else (if Nat.ble i 19 then qON else qOO)) else (if Nat.ble i 22 then (if Nat.ble i 21 then qOP else qOQ) else (if Nat.ble i 23 then qDg else qCj))))) else (if Nat.ble i 37 then (if Nat.ble i 30 then (if Nat.ble i 27 then (if Nat.ble i 25 then qOR else (if Nat.ble i 26 then qOS else qOT)) else (if Nat.ble i 28 then qOU else (if Nat.ble i 29 then qOV else qOW))) else (if Nat.ble i 33 then (if Nat.ble i 31 then qOX else (if Nat.ble i 32 then qOY else qOZ)) else (if Nat.ble i 35 then (if Nat.ble i 34 then qOa else qOb) else (if Nat.ble i 36 then qCE else qOc)))) else (if Nat.ble i 43 then (if Nat.ble i 40 then (if Nat.ble i 38 then qOd else (if Nat.ble i 39 then qOe else qOf)) else (if Nat.ble i 41 then qOg else (if Nat.ble i 42 then qOh else qOi))) else (if Nat.ble i 46 then (if Nat.ble i 44 then qOk else (if Nat.ble i 45 then qOl else qOm)) else (if Nat.ble i 48 then (if Nat.ble i 47 then qOn else qOo) else (if Nat.ble i 49 then qOp else qOq))))))
def qHR (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x23a0093960008842904f0d4ce53b1800744009800d04f0021ca2591e058119e15aa4ac441415001183da540065249fc127c00000ca95100fdc4003d02d421100054005f18b545f0d000a46e5f13040006b7e4a13400390840042000395e954f00020b9a40ad202d0012650002b424c06c4b0003c0034bd0a400218f045550065c90413e13c00000044054605e4045875328e0002a32ae82708001f17ac1112e9a119090b0ec2e13884a4333a000f54829d94842225800585b729b4b78a080b8531228a0950000038a7e0a0012cba004d89c4b6854984a8000b099fe2408d7d9f0d398ec005511cd49062201a87a16489986600c69582a003d00130001016c20210b2f42a6a38c64d6001c8a08200193b022260be3c722100000e215210810223 else (if Nat.ble j 1 then 0x5d8007a6f3d801c04e001452c263480000f71e8007e214e0009a7a179231e3f363d92891105153c2b0b8861ae31f3d270243b8ac14002b8b000343f94896e4c3884c05c00185f02933000000f1419892651b0844753140000119b815e7624c8cf4af46148012e5e8080088cc36376442130801ec2f251ed2c22a29e80000000e176610035c4659092e4463d002700000690004a0c00104d9998188422f62c89d7294530b800d10585896524b408e800000031c2d250005e441e18c2f752128000fb34384c90b0991000653f885771c0038426240588c018d04a48b60011a4426612e8944e2300000838600270c2740a00078002f800ae103917cfc0000188fa283c1942c00c2054253b388b07a004e8407c673c24cf22e49188d600bf9749808 else 0x16316000017d2908c007a280e92e290b058aa910908416a975938b26f320fcf0128d080002233578000022ad458ba00000008a000ae4a286e18d386a18934000000038004f251b80147070ec12001f9687aa3408b0445b002589000bd3400044319542c17))) >>> ((i &&& 255)*9)) &&& 0x1ff
def qHP (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x3d8448000510801084198561294a0a09c509d442006d40048080000240348000200a0094637bc061d02039801004002816202009004240042030c251900400407198200004001c001880f00c21000200040120847201a00044000801198400800208001310a40002300081004230000200024094602902508000004000006808c20008602040100061000a201c2a09886000000240100400000000904711080) >>> ((i &&& 255)*5)) &&& 0x1f
def qHQ (key: Nat): Nat:=
  stT key fun h =>
  let d:= qHP ((h >>> 17) &&& 255)
  let v:= qHR ((h + d*((h >>> 8) ||| 1)) % 601)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qd: Roster:= ⟨qHS,qHQ⟩
def qIJ (i: Nat): ChoiceCut:= (if Nat.ble i 52 then (if Nat.ble i 25 then (if Nat.ble i 12 then (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 0 then qOr else (if Nat.ble i 1 then qOs else qBy)) else (if Nat.ble i 3 then qOt else (if Nat.ble i 4 then qOv else qOw))) else (if Nat.ble i 8 then (if Nat.ble i 6 then qOx else (if Nat.ble i 7 then qOy else zc0)) else (if Nat.ble i 10 then (if Nat.ble i 9 then qOz else qPA) else (if Nat.ble i 11 then qPB else qPC)))) else (if Nat.ble i 18 then (if Nat.ble i 15 then (if Nat.ble i 13 then qPD else (if Nat.ble i 14 then qPE else qPG)) else (if Nat.ble i 16 then qPH else (if Nat.ble i 17 then qPI else qPJ))) else (if Nat.ble i 21 then (if Nat.ble i 19 then qPK else (if Nat.ble i 20 then qPL else qPM)) else (if Nat.ble i 23 then (if Nat.ble i 22 then qPN else qPO) else (if Nat.ble i 24 then qPP else qPR))))) else (if Nat.ble i 38 then (if Nat.ble i 31 then (if Nat.ble i 28 then (if Nat.ble i 26 then qPS else (if Nat.ble i 27 then qPT else qPU)) else (if Nat.ble i 29 then qPV else (if Nat.ble i 30 then qPW else qPX))) else (if Nat.ble i 34 then (if Nat.ble i 32 then qPY else (if Nat.ble i 33 then qPZ else qPa)) else (if Nat.ble i 36 then (if Nat.ble i 35 then qPb else qPc) else (if Nat.ble i 37 then qPd else qPe)))) else (if Nat.ble i 45 then (if Nat.ble i 41 then (if Nat.ble i 39 then qPf else (if Nat.ble i 40 then qPg else zc3)) else (if Nat.ble i 43 then (if Nat.ble i 42 then qPh else qPi) else (if Nat.ble i 44 then qPj else qCh))) else (if Nat.ble i 48 then (if Nat.ble i 46 then qPk else (if Nat.ble i 47 then qPm else qPn)) else (if Nat.ble i 50 then (if Nat.ble i 49 then qPo else qPp) else (if Nat.ble i 51 then qCw else qPq)))))) else (if Nat.ble i 78 then (if Nat.ble i 65 then (if Nat.ble i 58 then (if Nat.ble i 55 then (if Nat.ble i 53 then qPr else (if Nat.ble i 54 then qPs else qPt)) else (if Nat.ble i 56 then qPu else (if Nat.ble i 57 then qPw else qPx))) else (if Nat.ble i 61 then (if Nat.ble i 59 then qPy else (if Nat.ble i 60 then qPz else qQA)) else (if Nat.ble i 63 then (if Nat.ble i 62 then qQB else qQC) else (if Nat.ble i 64 then qQD else qQE)))) else (if Nat.ble i 71 then (if Nat.ble i 68 then (if Nat.ble i 66 then qQF else (if Nat.ble i 67 then qQH else qQI)) else (if Nat.ble i 69 then qQJ else (if Nat.ble i 70 then qQK else qQL))) else (if Nat.ble i 74 then (if Nat.ble i 72 then qQM else (if Nat.ble i 73 then qQN else qQO)) else (if Nat.ble i 76 then (if Nat.ble i 75 then qQP else qQQ) else (if Nat.ble i 77 then qQS else qQT))))) else (if Nat.ble i 91 then (if Nat.ble i 84 then (if Nat.ble i 81 then (if Nat.ble i 79 then qQU else (if Nat.ble i 80 then qQV else qCE)) else (if Nat.ble i 82 then qQW else (if Nat.ble i 83 then qQX else qQY))) else (if Nat.ble i 87 then (if Nat.ble i 85 then qQZ else (if Nat.ble i 86 then qDe else qQa)) else (if Nat.ble i 89 then (if Nat.ble i 88 then qQb else qQd) else (if Nat.ble i 90 then zc6 else qQe)))) else (if Nat.ble i 98 then (if Nat.ble i 94 then (if Nat.ble i 92 then qQf else (if Nat.ble i 93 then qQg else qQh)) else (if Nat.ble i 96 then (if Nat.ble i 95 then qQi else qQj) else (if Nat.ble i 97 then qQk else qQl))) else (if Nat.ble i 101 then (if Nat.ble i 99 then qQm else (if Nat.ble i 100 then qQo else qQp)) else (if Nat.ble i 103 then (if Nat.ble i 102 then qQq else qQr) else (if Nat.ble i 104 then qQs else qQt)))))))
def qII (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 6 then (if Nat.ble j 2 then (if Nat.ble j 0 then 0xc18000006b0019103800000081197a2760007018450000002e668000346c0002a0e9d5530230f04f158090000000048078382507cb3c000001dc00b281000000842800000032128500683f0fc3c13caf4703420000aa8008b04c1d079c0d7700109080422a020360a904c000009738c3602c0d162c30f9a8355d86e01b092b615742268a1361c5514000700002000350ef3aa0d002000c40c135a42f4670f8001344619400128002342a16167c28001464c0e0300904b2884c77c363cf070e4380b8a00e808025420002a14489208008002d230820f4723e81237340068510366e9193102c297a547070001941f0234207c355196e1c00f0016000042a78002440a60c1807cf24e81a0000c000120006404f0833c4707c000f4300fc4000062000d671022254770e0bb000d807a0c4045014917000001cc3a0005a06400000e4 else (if Nat.ble j 1 then 0x3b1e71380050b0b1a80012c3e047560643e020584cc305a47100029291bd944460230f154110a4000b81a3e0e40f8121181c000571ec190dc1c1247608c0053ca800115034520022e0002b2cc000f8a81496b021c2400fa04f0b1506e06b3781c001bc00d58000004007cf30007717c1a57555764364128753cc347400718000407c0640913c3e258091ac950011935400030000f80d0383c234231600d2481a0b80039837624ad12c003d00019a890286429c1c44400064e2c073f238006b4004414d428b8001225f43f0e8430683a0995f5f9aebf5b9000522d17500090130b84b8a553039282ab02e330032f100190480a02ce2000001280042c4209449c2172164eb07c36060430000002c002940015877c108107cac78a271f80f0000f3900d0e47d064560945a0005612c497a132cf4354c000038000bc000c84d10c1b else 0x641413500056cedcc4240692302800078b5238f5000e100018ca038368892dc807443b0803b125e6000007c43d05800001350fc002345e67161098350a02b3b16c1541b134590754acb814c180002c9b0001407060705413ec3813d020361a150634143a3653f1a8084bc6fa0a09ced420000c508f22e05711c18464cd0000d00017000b245c190000004c0002c0011c0024c1c121d262c4c0ec0e000a5038000fc4b0a415768543ac430ed810dc290001f0209b0790a07028081d77f4291b4003b8000000f4b800084868a0fc03842301a603eab200003f04b0272e000000a8000007b0f85f5c41b19800000a71dd210000e0001115e1dcd5671199c3b071128523540f152ba4813e0f8000facc1407402c00000b3001b47703bbbc1406c4c168ad0001819d8e120392cc1f0003a00000351b65094403566000e91fb0a02047)) else (if Nat.ble j 4 then (if Nat.ble j 3 then 0xe4290b55c0641e6900002915000183644a28c0010f0e0f816168483de0f82887839f22194f0000f19c000fca8c3c00164600282c12b3d0face0490e65c1e158002dd440747d00000001110ca2a23cf612ad92764c5d81a0004f0015f748082485893800148001c5090030a800ce2d4009a9c802419371a4c145705d0895c173a84f0b4280001d0030e02800260000008c2cc0b000000b80002818cb4b47e800134b67473900143428f407ca0145280032c1203b6241607c4907c5e07d6f120110542e001af000d724446374660500f3ad455d098073060b016661456102b5ac1e07c13000570000a000e90e1620002c0dc45ab71e0b40043dfe1c0b50edda7f4a30001203c23094091c50f1504817ce402c3842c1f5d0460b00006c39174362a0000c810098000740e5440a42c1100072158130001a38c1604c4f000891d042 else 0x90000ec286d0530000f06f0e001c90001000059d0c3442c00000510000e188525401f4483c0008812811ce48410839100154a81b14c2700057037356382d5c81c001f307b400a83c6a430001224b818030001341c1c40042dbe4e44d0e440080552847120031000180eed6148001600b15d4213020836090e5da00257ce1853c408234370f44dcecb90005528811711a0c2000000e21281a000001741862c0007c09c70220c00003839078fa1242d0f4543b94e2d832bd8b27a80006cf700112504a2080196640d1bcd70f2a70f163000831620321c182300b000652208b06d2700000a15c8069d20300d034891983d5440e1218e002182a1600381f0ac0c1482703f026e43c000b221097071202bc0053000331700f8000cc0bc286c80c00060490280039c3b73f447c817128a083c730014736d140b8089280040400c2487) else (if Nat.ble j 5 then 0xbcee058000ec0042c00000ed03400028145b85d0e151001c6760be168002b81102000000000680000049001d61332f0800014c8732492414fc00000124360800a40ad8938001d8000004c030d352451440000005c4580000000001310643410800254000000003c110282c7d5cf0c465064005158039a02974446f84a37c0047c001281812c0002f411710cd287a000004d84f0c198068402841900000351250482a670000bc17381f6089c927d8c0fcbd688110241d1ff0b0f80a1240d0fc1a368000288600024164400b01c00000af94b838325680002c00128002e00000064000001b84093c5e0000a139fbb13424791fb0000078001d8481d482024890384f0034100000000dc0002d060e10001906434000259cc00d30381142f1c4542380041c541240b03ca26e40d0001a000005482bab876140a345c001a9d625800 else 0x30000640022dbe00018030002ed0e0f80e0e87d6fc000c00f000001780c14000228540f0322a8e30a5a50b40b0003b04c8a0001fa04550000c00162084822ec00000000a00a930b428800700450ac00c18000750e25c0e000660001c15b2f0790f164e30e00000074269772a88c0615709c1807c360ee0d06a0800199c648a1fd311d8d08980f597000e0002d8991cc0e1c147af480928499a856398001073f080121fc450a18e3790e10d8604c0006c31000551258923c0092c396f2ca85c6fce1465832c0005c00168000830a8783ac2e6400c00300288120ec13324006646b1903b1383532c001dc6b18c0004000000401640009c3e0384404c2a02400034ae39c511741c05c00000e90f1610b457924007763f0384935c001352c0b5344845850c2f08cd83ff0a3f1201322e0b00033443000b03c06704cf50300003041))) else (if Nat.ble j 10 then (if Nat.ble j 8 then (if Nat.ble j 7 then 0x14c380e40003c510623fc0c443b9cb0f51b1240082cd6054001c9130a1270440029c005383b1401b0345e00011b60091300c1243b49c371b446000009b01b0fc2a0f14e0031bcb8d028e4a118142844cc384f0281103c0002cf8d181815c480000e7e0d90008700278000e8c3b3a2b4adc3c18000001483406c94d04391257b06c2e135e58dc28035110594807ce5038340d98b1680013c000006b000000f4551640005c0802c5913c87025850bf0907d3d02c0046dd72ad210004f6348f0001b0001f721762140000018c0456476325c40a0630f2142b0003d2d4260002e54c264a9560f00a43810238545d03b00078000142b8282580053c2c06d4164eaf1443f1c04b2e42129cdd001781608265c3d038000440c000622047a068001240b64c490201239d9e02c1d1dd51138004e1b70761c0f4fe6f428ca9050bb0204400 else 0xc281c000192c45754c680e22226d1c1853c1995f0bc4e0f4913ccdf038001301a92e333a281835040642c290003cc00034550003d001301d81a0e4234881b0a83d170d15340d04c5b0008115c1d0000e3d48f0548e4103d104000644ca4c3e09c1a27c000c80c05c0a0c4001cc00000007e0141ca810007a121ac06c9d6680f0000c5684b1c0001a80e7103e1401c7dc1600020280540000b003202e03b0a70a519644bc2b9f0480a4090e4120240060c004b8000000b0301a0745c07856139b30e449c484b028bdcfcdd34de5154289864c5381d0004d124380240f8e00016c000e04b0fa34cf8000012e000d2000000000002c801459d135e1000000b04b0e01f2581d5b05c0a9d238c000b4d051ecf9dc00d04180005d6fc0b0f04e0d1401781d1b4c00004e000d522c2c2982f5850b3d47fca4bf000005c4ea0008b0282d) else (if Nat.ble j 9 then 0x4982c038b80f41312058156726889710440a7dbe0001e16c0002c610401a07c2c130001c0542540a0c40c0f43a0b458001494d05904c008e8174c0191202c6d80080c004640055c0082e0f36741204b456c121b400caaaa02cb60a6d28341b0e408160350000045c0c0708f230d1034ba6100b12000250840280042834000270e095078ab07c001542d7c9253240003c1d20e3900023b9c849403a040000a4003f0560ac1a030e70e8560f71e1a05dcd009120281261c0030113012c3c0acf009158709250d6cc725b4d90001b1fc22002e30730614838cdc0b240001b8082a4094d06658013000f9155651680c000eb0d4e38300013c71c471e39e340021014c0c1444e0004f024ba0000e421bd001160e164000004404e000267f4004100027c008688b000541115f0e50d0e24c0784a12000ca8001100b37d4a289cbc660c else 0x74b816c09618de020354dc1b0000000147c3c4d3a044000000e41c030b042c1e03c4920c0087428175920570406e09000a41b04a0ee3706c0f0dead1f33d3fc330321e000910309613962000680edfe265611d8000003b0001b0411f0f1d30282a06c5c06e98000002a5b30001a03013001e32897602ce1028195342a17e9474c3e0003f000005342b0000048c0d072870b88607cae0244a00000c98e3029e50580002013000650ec2e5a00b000f018400364002a05c00000228000486d03c00000391fc000253b1144d4fc003b5db0003d06c840b70a7e00a9dd61120005ac20000003183b031f31e00a67c0c7596609800000172ec0025d830f649974001290d24c371340e0005b3d53b0747a0e4183e4003b20f11d29000571b87800038134000773c0b000c6ce90003307c43000100681e0841d6481e0f03f1ed9514432)) else (if Nat.ble j 12 then (if Nat.ble j 11 then 0xc2000d0046000160803c0700007c341e0000ec541e98f00000034000266229c0000000178620c80008400104001c9f722565080709dc00111e5001a05080dc642f0c74713800001d334d53334770d4001e01a16467574360008220a500a03c028ca001a712c0004c3e51ddc03c94058510c400cb1560ec4f0003d526b5198221d03440036cc6668bf0b0007d00025224340650307c00320bc4cc1408840544094601e499ec0d267114480000c0ec00040a4000182cc3e21c0800287001ac164340f84812b006b4170a41900103000000b0000344812c96c03090004f708002c82b0e8520640000000cb87b12c000c48004c2221c2b0008c000831580c00008000ed1cc7814c940b0eb124102502a9ac00001570b48229c2a131019d0000020a0304f2b019020405b4370a42f0380004c00190156f00000254cb6970603b0008a else 0x1fc100614102851140000b4770f228744510001e1d481cf8644a800168fb96c3928c00114a551813164000740f20c082312f000524fc3b024322780023051054120d41103ca00c40045c1d0bc000a4c044907c30253f8000483d0001d0f800c0d8d34c7c480d7028003c47c038000253ac101e0000065c1c2a00b000a4028ee0f4540f4da0e93339000000000ad49023505ec750bd815103f000000003d024711fc4d05339a101b1bd250b0f46a972ce8dcaa4002c40e0fc00028e6170bcccc4b0014403c3d13455c04a3c1c001bc1112b060b447102f76e73a3248f11099994190008f54c00000c812ce5000130e81702c001604b3f04ec740a0010c0007b124a50ac9406c0d90563000432ff0c95c8e42c1802866440cb0007c5682a461fd6f8000b08a05600ca41a001ee028cfc299d1f5086f40a074a4d11440002c02c1b) else (if Nat.ble j 13 then 0x5d8000013dce02b7b40bc0ce2cf5406cc0004800001650e41c12144c341ad0d1f564531104a0000a0682dce0510b40b00307000490014000000000400e00004c820c25c0e800cb84bd3cfb0714504c390001500051320004640a158586e48c0284c0016006d99c2c1a00039044980003907c00370c90001e0215502c38001ea66442448250b4280441b57203ce01e3ec14001ed800b32ec0a0a0ce124002cc080cc00bf44c07c95028590607200000618eb4f8b4030230f40000306000000c41406091258bec483d470000004e07c00121203583ec910f0004a0032822b32234d81d448134830a8000770f090002e3000b00e13e7f4892223920c1800000a50444c131670b0131f05500166000a2c313757f040030d0f8190002a00021000099a19c00335a1c430b59b048f72100d2180d0b95e000b37d80e000380001700000 else 0x4b238490683a0a8372f43b00034000d6034130f01e0728c1b8000a4000005d0f40b000000004c3d71910800c541c03c0e0bc003c82b000131d18b000ef284b70004500154000db424093a8140200c354610004c001dc0d44f0b00014cfd2067f1e80a0f800c140006ce23683f001460770e1f575b8705824627375000000c3812094560dc1a33c1a29b3e0003521dfd32c770263b000fd06def0a04a6ac2183d061200e04c9e7e00912d2b62c0000000000171dc2e6fc560b01ecd000b405e23c17130320ec50050ec12c3f80491))))) >>> ((i &&& 255)*10)) &&& 0x3ff
def qIG (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 1 then (if Nat.ble j 0 then 0x10c48506004000004007020244003002861c04080050600104000c080040419808100010400080020440c0400086021008a000c306042c00300244041e40000081c001081818100082080e000063000001064c70610641061404305100000a0204084060010402081000208108120800300000040204483022428804000091e1018302000010c0010b0404082000000500201830220000081c000060c2810c08000021c0080200008082c780121c405100000602000910614000000c0830608204001c500001008600002810000085020c00e000400206000810e30009 else 0x1e1c3010e3c1a92000000081c0100808306126858d040830024048880e000011a1c2020030a013c101044e1478300042860e0c10006100870400705043008004002020a082050020085000820012503030c000001a180800038d01000030102100030600a810010600020c013182400302004000610b81060008000003810050107026410104008191a303083200100020808210543860c4c300000000200081030a0ca8a02006090e0c0002628386020c28e040008712000030a101000028000043848600044020c34181000028304381002214001082c10200001070004489) else (if Nat.ble j 2 then 0x8082970c082890e4c1010a04203080c4000e0c0820c0838130142030004809000c202341c18208cc1811c083070208083064c02a0010101120441b102c18902186010e0c90e000cf01003818500002061a18c01321c185000c3830208002183038508000040a0008e04001050448240082098b3a00600160000f06000040410487760400028505800e30204260848000209811e0c0010c103810e00780040400c2258005142c2810424081005058000506002a5c01100182811e1868006281855a343052e2c90d0c0418404182020a39607060010004381870e108802a10505 else 0x850a041c1c0031ca4000021c3901a284012e540050050087365430d06a468018140045a3c085005c104105248c00189045400c9a02101a41820a10341078c12007000c158001e000892630e070048c067a14101041808000006853e0840216013b71230004000c10116a5284044100c04281002210e0018680913c00006157c306180018402007840a0820f0e406d1040c0000020009042d4aa2e0080a58708af020000442242090e0080220180871e34281080c1122e607822c100072a1803d0a5002400002012010502180c00c1610182021148902083002c18c050068485))) >>> ((i &&& 255)*7)) &&& 0x7f
def qIH (key: Nat): Nat:=
  stT key fun h =>
  let d:= qIG ((h >>> 17) &&& 1023)
  let v:= qII ((h + d*((h >>> 8) ||| 1)) % 3749)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qe: Roster:= ⟨qIJ,qIH⟩
def qIj (i: Nat): ChoiceCut:= (if Nat.ble i 10 then (if Nat.ble i 4 then (if Nat.ble i 1 then (if Nat.ble i 0 then qBw else qDB) else (if Nat.ble i 2 then qQu else (if Nat.ble i 3 then qAt else qQw))) else (if Nat.ble i 7 then (if Nat.ble i 5 then qQx else (if Nat.ble i 6 then qQy else qQz)) else (if Nat.ble i 8 then qDC else (if Nat.ble i 9 then qRA else qRB)))) else (if Nat.ble i 16 then (if Nat.ble i 13 then (if Nat.ble i 11 then qRC else (if Nat.ble i 12 then qRD else qRE)) else (if Nat.ble i 14 then qRG else (if Nat.ble i 15 then qRH else qRI))) else (if Nat.ble i 19 then (if Nat.ble i 17 then qRJ else (if Nat.ble i 18 then qRK else qRL)) else (if Nat.ble i 20 then qRM else (if Nat.ble i 21 then qRN else qRO)))))
def qIi (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x626a00671fa62957131213ab1309b3bc120f111b0f11af092318000bb00057121a4d544800136e162713be642800b3092b26150b084c340a0a170b1625001a09b7130000277f79245f00000062005763000a0c0a09be3d08007b0b1b31b00f11570f170f00000024000b4a2957849764b11056b911602a000912ae5534ba9f2300b1000024110c0f005600554b11166c0f0a170e0000120e000a00890000164b0cba0f230e2eba0b35000a11485633136016210e104e36272b1000302d0e33360d004f1ab2000b091110470014005d003c31000000b8520b0f17aa0c123e53500000212a5c26096c00000cb20000540000640921120c1c1708080a0e0d55100f else (if Nat.ble j 1 then 0x580eb0472c1200704a210d00000a3e0019160b125220130036000000002457b182550911170000a5533272201255100000001a7909520008b80f37bf1110000fb317bc00420d0026505e005d475e19320c3e00b6726663591f1b2a270942004fb6001355002339001000ba12bb45300c31460008331500000817090000258762b300a4bf000eb10011562c00100e485f4c94150bb33bb30a0b000016195a000fb1000a442529bb000f62485a004050504424a1180000b7640000170922003bba100c2e62500a14170c0e0e0a257f1c186e273128bfa42c0c17263821242b1600b15fb100610b0cbf002a6b10530020001500be892109114c3144145327009b else 0xcba0b0b0ebc68303d3d0c5c19115b0f0a080dba0db8a70817151447908f150b0b250a0e00602e1100124100160c0017000a0014550015be2915002120bd5a5b0e0000b82450004a091c0013a0101c64009f39081427b9590f52b8620b0000ae0a1e171122120d33263a470c0f60b1211500b10b1117095e15240b0d5f4747000fa90b00))) >>> ((i &&& 255)*8)) &&& 0xff
def qIg (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x801820400030803400031c004c0070940840020400014000030023031e31400813400000840c30c01000070010000480432020c108304310000420b0401040402c00010003c50400850c208004004104118000000500100368004000400000900208310104000518000014514000f0c000200008114004014220000d1001c00c00010412820410000070c718120204000108014004004414100508004104210100104000008c0000010000840420001400000850010800c0003040100043004) >>> ((i &&& 255)*6)) &&& 0x3f
def qIh (key: Nat): Nat:=
  stT key fun h =>
  let d:= qIg ((h >>> 17) &&& 255)
  let v:= qIi ((h + d*((h >>> 8) ||| 1)) % 645)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qv: Roster:= ⟨qIj,qIh⟩
def qJH (i: Nat): ChoiceCut:= (if Nat.ble i 12 then (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 0 then qRP else (if Nat.ble i 1 then qDD else qBx)) else (if Nat.ble i 3 then qRR else (if Nat.ble i 4 then qRS else qRT))) else (if Nat.ble i 8 then (if Nat.ble i 6 then qRU else (if Nat.ble i 7 then qRV else qRW)) else (if Nat.ble i 10 then (if Nat.ble i 9 then qRX else qBq) else (if Nat.ble i 11 then qBr else qRY)))) else (if Nat.ble i 19 then (if Nat.ble i 15 then (if Nat.ble i 13 then qRa else (if Nat.ble i 14 then qRb else qRc)) else (if Nat.ble i 17 then (if Nat.ble i 16 then qRd else qRe) else (if Nat.ble i 18 then qAf else qRf))) else (if Nat.ble i 22 then (if Nat.ble i 20 then qRg else (if Nat.ble i 21 then qRh else qRi)) else (if Nat.ble i 24 then (if Nat.ble i 23 then qRj else qRl) else (if Nat.ble i 25 then qRm else qRn)))))
def qJG (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x116251522b81101710271033007e1600001e107a6d221e18132e31084e273d1d89701147434d181f2b20451f7800109f340c00603c5b0011230e5d2116184771182929000059004a7ec4007b00147f00249e13822d1800cd10120000246e0000310040a91c4400194c818400391d0a0a00310b1a2000101e17142800002719c628000b001f003600152c4b29230027001f1f6d1a2b622015496b1411546f0000a6008a19423200ad32003700006e17624b4b6a13131e850024002f1637413c12007e1700221e0b2fc2111823baa917111000361bd1131d7d29a5a032591211407c16007e2c162b53001f66408a15481300b4391e4622166b004a1c1e59631e00 else (if Nat.ble j 1 then 0x183100113f00190094130000140b1b5208de57290025470f0e2e4a11514c272d0031111b65003b6c14b33e320c00001c13252db85e0c002a00002c695b27293b1f14001e0016259100166c292d5600166f46211e7457ae8000489e13003f866a3100001721131c00272a35bb4b152f14210d4a6b24426e73001228363e693411001e8100162f5400002fc81a100031001b1b1f005d00d72c22501a95177ecb25121a15006a291572891214306d1300002b4586571d302b00000e20291a1600001660161a002018233200d41f491f80682b1824006d002c1f22628f762d232100137a19161516132c17550f452d00626a585000291b831b1d113cb4001131332e else 0x141f092b00305939))) >>> ((i &&& 255)*8)) &&& 0xff
def qJE (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x18684c590cf99df400cb7420472050680681087030854080100c20832ca5a300450614214000b4466c80c30c04870d118009225a00d2425520af0461460443020c70cec43080200044001209a421421002801c110264ae820c5306104040008) >>> ((i &&& 255)*6)) &&& 0x3f
def qJF (key: Nat): Nat:=
  stT key fun h =>
  let d:= qJE ((h >>> 17) &&& 127)
  let v:= qJG ((h + d*((h >>> 8) ||| 1)) % 521)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qw: Roster:= ⟨qJH,qJF⟩
def qJf (i: Nat): ChoiceCut:= (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 0 then qDD else (if Nat.ble i 1 then qCg else qBx)) else (if Nat.ble i 3 then qRo else (if Nat.ble i 4 then qBr else qBq))) else (if Nat.ble i 8 then (if Nat.ble i 6 then qRp else (if Nat.ble i 7 then qRq else qRr)) else (if Nat.ble i 9 then qDF else (if Nat.ble i 10 then qRs else qRt))))
def qJe (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x5e3801700280232c30f8e007880938500354e3db949c80824005070e107c0181f913802400fa52860f22467d38f15204302c8495612000161a3528a36b8c09000000000013001c008242c2451064580284c70b0a1ef06b7003041324648b98a94a624a4ca11144c00ba92709546480242e24f8d20a40361cc47b1420000f2c012191e4c7806c0002e3c80497165492600cc00d300050e46540243e00aa40058025263868014590090000b522c7d0803f584000001311ca58e153a412082824f0000500222c00a171e8401722b098c1a640001e000232cb0c942001c23485ca0a else 0x94893265121b0078f2416506002869200007e426004d08a264488c1e7c6931e5088b2ee078b4200e192a0099b167e111320109a247041d16406274e98a004e2c6208240aa9006c435207ca5c28792202c48a8024345802a2d116000001e00717221658ca638007260045580c098aa044697882474b0012c8f910040023)) >>> ((i &&& 255)*7)) &&& 0x7f
def qJc (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x3041181083031c01003030940031411021800450002050440030000061420420000021821c16400000400870410021890482814401808c20400821804c00010c30802c010206704704300514714000138048600014700818200304b0070c60c1) >>> ((i &&& 255)*6)) &&& 0x3f
def qJd (key: Nat): Nat:=
  stT key fun h =>
  let d:= qJc ((h >>> 17) &&& 127)
  let v:= qJe ((h + d*((h >>> 8) ||| 1)) % 399)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qi: Roster:= ⟨qJf,qJd⟩
def qKw (i: Nat): ChoiceCut:= (if Nat.ble i 55 then (if Nat.ble i 27 then (if Nat.ble i 13 then (if Nat.ble i 6 then (if Nat.ble i 2 then (if Nat.ble i 0 then qRu else (if Nat.ble i 1 then qRv else qRw)) else (if Nat.ble i 4 then (if Nat.ble i 3 then qRx else qRy) else (if Nat.ble i 5 then qRz else qSA))) else (if Nat.ble i 9 then (if Nat.ble i 7 then qSB else (if Nat.ble i 8 then qSC else qSD)) else (if Nat.ble i 11 then (if Nat.ble i 10 then qSE else qSF) else (if Nat.ble i 12 then qSG else qSH)))) else (if Nat.ble i 20 then (if Nat.ble i 16 then (if Nat.ble i 14 then qSI else (if Nat.ble i 15 then qDc else qSJ)) else (if Nat.ble i 18 then (if Nat.ble i 17 then qSK else qSL) else (if Nat.ble i 19 then qSM else qSN))) else (if Nat.ble i 23 then (if Nat.ble i 21 then qSO else (if Nat.ble i 22 then qSP else qSQ)) else (if Nat.ble i 25 then (if Nat.ble i 24 then qSR else qSS) else (if Nat.ble i 26 then qST else qSU))))) else (if Nat.ble i 41 then (if Nat.ble i 34 then (if Nat.ble i 30 then (if Nat.ble i 28 then qAv else (if Nat.ble i 29 then qSV else qSW)) else (if Nat.ble i 32 then (if Nat.ble i 31 then qSX else qSZ) else (if Nat.ble i 33 then qSa else qSb))) else (if Nat.ble i 37 then (if Nat.ble i 35 then qSc else (if Nat.ble i 36 then qSd else qSe)) else (if Nat.ble i 39 then (if Nat.ble i 38 then qSf else qSg) else (if Nat.ble i 40 then qSh else qSi)))) else (if Nat.ble i 48 then (if Nat.ble i 44 then (if Nat.ble i 42 then qSj else (if Nat.ble i 43 then qSk else qSl)) else (if Nat.ble i 46 then (if Nat.ble i 45 then qSm else qSn) else (if Nat.ble i 47 then qSo else qSp))) else (if Nat.ble i 51 then (if Nat.ble i 49 then qSq else (if Nat.ble i 50 then qSr else qSs)) else (if Nat.ble i 53 then (if Nat.ble i 52 then qSt else qSu) else (if Nat.ble i 54 then qSv else qSw)))))) else (if Nat.ble i 83 then (if Nat.ble i 69 then (if Nat.ble i 62 then (if Nat.ble i 58 then (if Nat.ble i 56 then qSx else (if Nat.ble i 57 then qSy else qSz)) else (if Nat.ble i 60 then (if Nat.ble i 59 then qTA else qTB) else (if Nat.ble i 61 then qTC else qTE))) else (if Nat.ble i 65 then (if Nat.ble i 63 then qTF else (if Nat.ble i 64 then qTG else qTH)) else (if Nat.ble i 67 then (if Nat.ble i 66 then qTI else qTJ) else (if Nat.ble i 68 then qTK else qTL)))) else (if Nat.ble i 76 then (if Nat.ble i 72 then (if Nat.ble i 70 then qTM else (if Nat.ble i 71 then qTN else qTP)) else (if Nat.ble i 74 then (if Nat.ble i 73 then qTQ else qTR) else (if Nat.ble i 75 then qTS else qTT))) else (if Nat.ble i 79 then (if Nat.ble i 77 then qTU else (if Nat.ble i 78 then qTV else qTW)) else (if Nat.ble i 81 then (if Nat.ble i 80 then qTX else qTY) else (if Nat.ble i 82 then qTa else qTb))))) else (if Nat.ble i 97 then (if Nat.ble i 90 then (if Nat.ble i 86 then (if Nat.ble i 84 then qTc else (if Nat.ble i 85 then qTd else qTe)) else (if Nat.ble i 88 then (if Nat.ble i 87 then qTf else qTg) else (if Nat.ble i 89 then qTh else qTi))) else (if Nat.ble i 93 then (if Nat.ble i 91 then qTj else (if Nat.ble i 92 then qTl else qTm)) else (if Nat.ble i 95 then (if Nat.ble i 94 then qTn else qTo) else (if Nat.ble i 96 then qTp else qTq)))) else (if Nat.ble i 104 then (if Nat.ble i 100 then (if Nat.ble i 98 then qTr else (if Nat.ble i 99 then qTs else qTt)) else (if Nat.ble i 102 then (if Nat.ble i 101 then qTu else qTw) else (if Nat.ble i 103 then qTx else qTy))) else (if Nat.ble i 107 then (if Nat.ble i 105 then qTz else (if Nat.ble i 106 then qUA else qUB)) else (if Nat.ble i 109 then (if Nat.ble i 108 then qUC else qUD) else (if Nat.ble i 110 then qUE else qUF)))))))
def qKv (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 12 then (if Nat.ble j 5 then (if Nat.ble j 2 then (if Nat.ble j 0 then 0x8278111b4611a0001c87c4951917d0659c130244a0d4000846e034140889f6fc00051f40513004cd22d1a92b2410302b034fa2c8000c0a98c48c100002695e050545fc0002c090745b4180c3e000250200200015413051323d00c8e099001b203c005800000012000006a8e0070081581207009048002f4000016e38dcc3409e0001409c7c3cc0c0001931c0e0cc0000174000f15a42e33eec0000032800054151a4002280002c00d3a38044000506ddd439000162a4f0024bc08c6f00112000750a90e1ec7c818575640a1d84e2b0961641205501054f27342825498055620200a1ac6a5302434c2607cec0510e139ba1d000205da070121b0de0005231033000000008f0f050001b9068da06c36000112353942aad00042588000cc3cc05d01ac2c92c7815c2d2ac680015526aa71bc001540b02c0006400720000005f else (if Nat.ble j 1 then 0xac3552000000100980d0d000000a013ca6030472a4000281000027044ab000ce6dcb50309e2ac0053077228903a00f024256a84a78e694983355c9d021e3035340580900013000ee4a01c2b023002e527c20000001642b0b400138000302006055000007a8fd000482e8080f40008c003e425268001a8007b41703119001b589045020a00280a3783b3d0f142c0003a0000015002b709c271b865b1091058c85982f0000b1dc000442200009494002dc24054080001703800438620295652c8a028a903cdc0003e0001716c00001370d40006057584172ac002e820048a10a00e0005b1a0f3000101a0b78bc7610814000510019f000000b8006700d8f4cc1740a05d4b000df3b8000d01f06a4809428518b5204754806b00072001072b81d91ce41ac2927ede1cc000011d8954e53c0e080e1000a203c9c03d5c4a00019009 else 0xf00b0a43839ac8140090c48707836170e20004f0c000080dd2481b0544b07000258120003b0fc17000250a8ab09800058000906e00066550b8038003540020c5600000000f21f00e020190c536000370000e0dc002c40000037094a5000a46f8140fc0006cb9590370cc5b0e8b0229e3270000a4002e814120110002e096b12dc6b172ba000001919d0006c05c002a8100b4870004b03c7c020551fb080d026505161a136000c8390002286b0dca2051424849319c960280e35400000231bc280001b000140283e2306884a9547811000160003809047785a1b3c337bcb6038668d8671d486000122a42706e1c57013364ea3a0d506400030110943525c800908c1b8ba02800190001cb7300000241b5054700a0470fcd80003f0010b65821001480005000029028151dc4f0f80026c11044484e036000a1000160500918cdc)) else (if Nat.ble j 3 then 0x7c4077c7a0986f36c2c3c1e90ba771c5eb3f4271ec24366601284b0fa5b9f40000019155030011e000130601853c5e479d007c1607c53000004dcef02c10408640710c0281b354480a41105c39c9c1a224770001b080800006e5d44e02c0002c8200032054740d450090f74640002c2719008084e32240d0a40f3280c8905f2a8330bc0019cd70dc6b0680c0009609824548b10bf283b59d04010090103640000010080a0770004403e000b8834d20005708851180783797546d730000016cac0480054800420125b4001946c0d4f976800942f171430090120c49e18c2144c220982e001870f409a6ca623000001090000c1a50f0ec6203823020000008d0e000834251d05c04c00058f60441a1c606531bc91c576cc680005e13482026620adec0000c09e96af4330480b1f2b4302170542603c190002855149034271a6a6 else (if Nat.ble j 4 then 0x9c1e3fc0004c0009c31000773800005414000007144312835228000000014c00674e6194530ac3d02b03af4e0170e60008e0000b08c35360b40ec008b4380005daec0a0003eaa47d034345986e5d02b0004f00245388152f8000f97e1005d000008fc0e0003a13c5e058ed834000406d0eac3d70e030c000340041c6d0501326c3139cb61c4c95f0230b49a40a02588c70283c000092007c0bc330de350021413c0b0643e0f40054021000bc434004800e1b9ac15c1c0ed64930000a4b814dbe000151296379c1103c00000193d4bd215660254e0002517a970f41404c1805c0030c00418201a01989db200000098500005b00219000b704ca2351e02089c56c000b4250287e1840002486364c00006a03c002702f0001095059394083ac14000002e146000000b026000000247b000210490d2862f044c4240d60f829638fe else 0xf8b0280cb4fc1009ccf034000c9910000f24628075c953800199d2074220a01105c264f5230002f495fa12c292c000000983840b461643f86d0b000680573806f0cc000c0703dcb3540a400084378170a8df154002801205c772609f0002c0020009030234830242a08b7e0019d0ac260b01008cfa310330002c2588d37c00b08140496b05c0004c2700064580863f44f0a98a000000014e7685e094b20002c0b8b007c4e2a0009b4720c81f3b82a03425168820007d1b014234391a8000d4291e800002c9048362ec007484b12094158505b400ab0990002b148000002e2080d001bf6042a0b05a0005a0a0793046106c5b04800000ac0f1682c0e60982520c5a00000000680e13909cd70004e7c41607c424fc00730d2178000a4212c83b1ccef5d89e0001502000100ec1f81f43413030000003a02c0a3b4000718d))) else (if Nat.ble j 8 then (if Nat.ble j 6 then 0x576b2934d6052571dc002bc3134c5d0604f1385b43409169700a40015c170001712c1f1400e000803049a038124885b35c260fc3e02c0c72400000c705c171501e064c814498290280a00ea28870e0082e482024b10a1cf00026860480d65e001be284b409a0d1204805c5804c0d72ccd240120006d00025000f47600c080001786e3006e21d58082140580013c406202c000390005a0280038000024153a44a0c06b198003767f1c81c00018002730440f3ac001f41800024038df5304c064660985558c4435c4818000284130259b00136000da03c4a09c1f078340dc0000015044790502e030aa818511041602c250343d6e45d04c7d1ec9e054250008414c001948b02d222905639c161ec0c0f00f33c0008c09033610492f000593900e1d1685881304c270200008c11001a2046540e451044150ac0a0d4670a44705c00 else (if Nat.ble j 7 then 0xa000000db4189003cbd094bc0488919826088b6040801a88e0a5af020675742b0002d0002f08a3b030670440003897038710ac53065c7030bb0003a9b1fe001ec001190000a05000309d10fcb20256c7187d000216f83e04400578e70a879000003c96e000ee175169b01b0002c0946a09d5697c5b02cbe000fe0942f190bd001271dc16000003400e040d2070243800d1204f0370d31c00001b31441005d3f9607e5784b0001e7f0000003009559038b4000000a42015c004082404a770d8001a0190e51c288570000006692184000006419c1f02d10104a103c112f5763d43a000120b5490c44c0240fa68270006e1f81503855190571c0100541302ccdbcc21000f100018355c9000000d4151ec00090e006c100240002c4e1a00c02db205c5e04c0c16d0e0010c2908f2d000034175541d0389012c000001e14c5b1e813 else 0x9c4ba3d8e89c25084bf00000000370000b050b3000131482f230f11586a1e8571f9dd0001229c21124121361d0e87b25597055ca8b99c4180003cd658d070691c000000284b08c0052053398e4acc000d41e3b9c767c0057c134540a0d01d52976088000286b040547d400680610c471084007ec0f53b093a43215c102d40d0003940490052ac048001b00c774d62800b310202541e0400019c1d9a54200127000082742e0000016437024c4134210dc291dc861e4c10f8005340a0b84e0881504027c340b0940005c1d028550450184831a41dc05d7571d5702848ac01438d241480b0440d0004b000b2001080406b130000f5a0049fc0000a0842817ab21a94904983334d00412d2a40005cbb08e5710c5e0d8b20c8ed000005e0bd000c6034685b0131ac492e42f001fb0018646048054a2000b131a7102dbe000a867c13)) else (if Nat.ble j 10 then (if Nat.ble j 9 then 0xb80e1dc00780182b46c3800bca43318a1054c3f04c0e048007401d1f06e0d10e0b1670009411437150096bd715b0d10880003c511640076668aa18c3003b06a4b22859002d408800130f143c22000000000c0887d8c8b664c4d049ad0015a0b04947c16190850451c5e8b431a430000041000060480a52900000000131b8253780b464193d8320c4820bca52ac2c068276f4990e5793604f044100000c00115038003b80faa4000008a15c0e12400000201182c0f05f0018c4f0001955d098346d00b0a4223a4231942829c1016c0f1e5320ac202640a0583d0d80004854078000b43c0017b058001b1080dc4d030b00003759c00000195a8091c86217c00040000022800022878ba10c002a8000cc890d41b04c0b19cbf5381f02c16048140387007849001470d4ba0000008c703e4250006b4283804c260bd5f084604ac29 else 0xcb02b0003d0f22c0290002c000027409021000322f867624975a0380f4172b000039851f86b170ba9b40e17c660245331c00001da4582a0401613df358cf3126498388c0245d0010d848700b0308640a03800460dd6f8241f80015c490583ad99b817d6f20cc816e6d0d1be03c0d084120600b030b62000014400195fe2d80040808000cb000001782d1504d1043d030140f84b13da3000000390e0602a0d400b54730000909c00c3800094001540849831058721c848034ae14ca90519d08884089920286f0d07a4900008800000fe15cae05a082499b40c381542f0000e4c0001b81a2ac0d000001746d5bda0095ac04880040559c4ea04c5118c000b4228f40904420628d81e137002130a80027863050001f4fc28c2d0a048034160016c150570483d578350014a1788312c331f1d80b426144931ccbb000087340048c63) else (if Nat.ble j 11 then 0x9c86602c2c10c00000091bcdb27481300004d0b504509634000500008c877ac202304f000941647b6782c1719424c1d8a887000e2171551140d0003d26a4a2e4e702039000001bc0809d25044000eaa8060000495f1fcb914c001c1d83c00009c083800c5b00009c001785e270171b41207494184651544d3d15d1f99b168fc451060d0101a84102c214c835345df0005b398b00743c058002e4700000c08c8c099710680003c262e47627dd30d4fd1c000060790c0871f80d000851a9891f18d0ceaf0e17d50c56000160302a0016a29c0e0bc97020361e2c3178004101702c0a17aac51ab80bc11168ed001b9084221fc000741832c001e8002262377c000000b024000002953000164112b5950f49c3f4ce0006b26433039ff0702a02e2319c692f02d0f911002330d8d51ac174e8100006d310a7038000fc245a8ba214a6 else 0x27460000210c022468512f4000002d000f10000021cf20480016800acc2004c00000d3000870d4f4000000400f042ba0a8910012186c000002b2384a17800310270e5761856d0000876deb12c006f47204400438f6a50a7b1c00000000545204c0d3c4269200c000dd0a80804c240442204c0a000000a01a0d43d038640c0000985873023134000e08d0a02142450000930a4340342f0000024467000231b410001c627e9e11c0e25c3ab841322c00278000fc780a4a30985a07056000ca1b81105c160001300000464134602e39d09000786901416416000a62090e000f039c10001a603400000d64ac0005c2708022180f80a01f0403e001f202346000000791c0001a16e22000547ac00394263b043000989253c0011b2c874a74fb02400040df029ed4a49e038130a0000000002dc01610e8b4f662c3c000cac940006c00)))) else (if Nat.ble j 19 then (if Nat.ble j 15 then (if Nat.ble j 13 then 0x2b0540bd940d25c3e3993204c2800018410000a80004d66238220009a2a81a02451000000002a086dc0001b0b4bb000003bc833484b265332c8000289037d070c8460b86900011000dd15eab0cc0e1b016080540901a0007e64ca60583f461996804d0ac34000220cd9b740001305a568a106b60000000542859084120253901c06c7e7802e16c002ec0037a72002d8000250c8315d42a000430c03c19876000003e9d00290b0c4d034855132020341f7a10853400000004c421039cd07d2b1b000000130002c1486e0f0002606b16c38098150909509d254ec5004c000a40046c6d044520f19c0f88008c5d2340005c002c0740e4770c14b458a3079d815013062bd1b8ad478ca0e8101a82d0e5cc9415c660220b8441e8ff2c0bd20d0f0005414c0b1e008170530204b8f81802410264f910c3b460b21bc002244f2bc17 else (if Nat.ble j 14 then 0xb4004d40008502350000d82436c004862703c000f02612d91001b56e5ed32c2f0450a04800000000c0380a43514d7913c201f8130000a038b87fd0c060574846c0ac3100027374620b8001bc0c3bc16418003d048188850003b2b4001dcee2b12a0b80003d4e2a8bf1c85a0001404c000004d0be880580e0a52c2240d000002dc00000261a4210014841c00024243a448025c7898000268a0005a0a4a10002aa507907cc8060a8078cd1f062000227ee171ac0c001cf6c0cc06570258100ccee0500f05c000383b0281736c6d0903312c13000230d073144000010702c7f03034450c9a40260311d0023e02cd1024819fe947dc000384c00000000150b8170507c4f6670e9614f81c2ba370008e000d1000e03256b544000006202c000002a0000004c54c640007000465250d8292dc3f1f00e188591742400000344260549c else 0xc42100016000001248e13c110483d301c11f0001900008c001a40f0007a8c4213b6ae00028248462886d02c577f0000ac4700026250ef0a02d1b8e07fc005562c0c0640c9b313c2b1d05000073aac35420160008b0a000001720980a044e15ec76000320f8000003b29dac0d80a23c0eaa51a4fc000f80d0240c00010000001383e66db968c4b0248225c00000093a048274000ccdf040000004202d74320200006609428700189d50416ce62fec903c0f3280d2b098184003c4af0c8771401e17d3c00056044008a81c19cf21c86bab08030000000133740a000384200b0f4be0000f1ec0d000342300042c11762ad48431164154840f4f8870009f028001c81b000000d131061580b89305a04000733d400000a35270a0006b0280006b670c9ae0740003a15c94006f4001d8df03c5408c001bdb808d0d0006d47c1e03818)) else (if Nat.ble j 17 then (if Nat.ble j 16 then 0x2f88800001101b4ad02e5a04c0b0000000056001321d46d050740fcea048470e2521924e0001121c7a000460000b0506d02400000a70541fd9d2d2f44f1f413000bd4fc00580dc2cc08000000a4aa0a4493c8153901a140302782e178e9810000000f0f400000e7000000381605ce202c08211ea2d8001840e1f1665d8170f04b19cf02180a36d2d0000009800250120f06e9f80005c1003c2c02899000100002c49c253545a1846f0006c0205a14d6d0800c2c80d02c0c130338a899000247140c2204c0543d4118a8285604c0002000714568a00c1385103c300507a2ec00068090fc8c0847d2bc2517019000190e83e0586200000040135a4752840b1d8000443e0e800080150700d04c4e0a40029010000000a90b0006c5a8527b8831f0a4002ad12c0006c6620c11000170b400000150018d260000240c308d300060 else 0xb6ce402a353b400059ec5701f0004917009034832d8821e5ca09849038080015e000000552f9f05c2f2d00801c058970000b2d85420035094fb0504e5100a000282104d3bcf7b300c370120005c000490000f0800000032000000540009b173c815a74002d4000540b1187705c208103300032268860003000096024160003f1ac2e53252034000dc2e0002a0c8000000000062404000bce471c8300009044000c9330a80005c58021311943105d0a13c8a26848145bb000a02584d3841a4601022c2769488468002ac6c000001582f020da3750b000000002a1241700000139540541d081f3325ac04c168685a2012a0000f7f40800166000700e8f20fc671b815288000f1d40584b0001d05400560622a80b7a417048000000003087000998c093000090291f364136301d278b80005d000123302130000cc01f3a49a0907f) else (if Nat.ble j 18 then 0x6648704c0037c301703014c0017da40c4370bcbe5241419c66894003d45b000f70002d404e85188b694000003f2262e002260ec49538004d82314c2e95c350e4110582e058310010a058007b012034000a0170802507ee283c2d0000004c0002c14465e00002400035639203705169c005440027c27000005c6f71624a6f8d1000000001e114f30600d000300747d63e100ff6b4e42803c006c48a0c9ed00296310000007e304117a46f808000000072864500e500121021190ac5826c081483b024140010d525ba178006e43b1fe333a82d0502a258000f800098324662b0ecd70c0932524f0005ea140002c40028e1d8800074e30486008817000162680027cbc36c24000903f0140dc3d1c12029c940016a604634e02300000044e40d4b230c62234e209c4c0641015815000373208d000170d0000ec12050220314c48c00 else 0xe000b948c252748b0a8170f8d700034218c7068000f0f700056000000f03b00000400d80ec002344f36a9c1c83509aaa2f41d0dc0900058080000349f140880000800097000001582a03c580002d03cde0f4000503b86016acc4a250de8891703cbf000c51319f0006e9183909c30064bc36c26000c0000321b812520000000036065254000a058724950004e12537020001b00a0980a098113e0e60005b74c21000753182d000350981103cb61c800090001b0000001209c003fc09210350d0000400e0033172c9f3a9f6930000d80b12c3e3f811034f818c000a0147480c23c000ac220302c1447c0b04e2c81c000871b67175c2b071e30bc140385014014000595895623b6107caa06871099813e45a7001a001545210f27c38000630a4140280e35892000112f46ca2c6c0a07925c2b0a18a2b400a4c220693e05400))) else (if Nat.ble j 22 then (if Nat.ble j 20 then 0x9c24cf3140b8054150488f0a0430590129cb50001400032088110205f219fa2389f32c150001c12899000007d0000007d3bc005e8b619800088000f4d0e15021f00a028000954805455020d500035040005e432270a39e010000546640e0e8840380c080162b4001f40033c0003000d841d0009926cb90008f1a0453595a1281b0001c6f40f00055034160b4140dc291880f5794f000711fc0a73053024000cc1c080530545300016002cb00000000280445509c0f044481b026214e00ac16094000027712510034901241704b4405dcad4c0004f1599c65044290200a0005748c3004e8c04c0000000078674780f1383d15800000004c40003400000114ec00000140a904000161b42320c0c91e75874350401736c8c0a42d0ac28154c604c9baa0150d4171ecd5080184785c1d16e1a00b15c330028c0006b0b41e2ecb7 else (if Nat.ble j 21 then 0x3400054151855b2580c0f836028000800f254000dc120ec510018a0009f0001f1c80b0d2c32c46209dee2b021038ac0210b0000000010398ae2c43521c36000101240c9942604229124191e8fb03832a40c3257163ecb76e08b2869c09c2d000e007875bac130ec0f0e8260242c618a312ca60572e2ea5000000158394112317559001120733a0c03c1d8880001304c565682c001020845c23c001544f04c0014dd3b0c62056640e491044fe335250300c000ef0a000000500004e121bc24c003d8590000895c4a19c0e0344d8cc0810c1f0c40dba01e360494d4860400f2d16d000134646f0ac7d0001f0585814800430ff810d83023f0008006c1d2840b39aaf6396813d6a3dc480458a000fa0f0cd1e00a00014071d808c000f224201285d831068482cc000541200017200210204d0f800000bd15817378f70016407413 else 0x4c000af09c29c0009033000000000c0010b218282c45203cdd0c0004c016000120c01161c000003108c7f04c0e3640d000001c2e00fc2a274e41e87f3691c13400044000002513448058000e41a1e458024000000f5680d00093000b2000002b9cb001330880d1bc6c0d832094791e06cd60a5cb4d6178fd0d0110588f0d4c2000831740008c140ec99001bd0297415c3b17800474002d8db350370f0294543414da709161074480003f43d9500029035711d0e2239744810b1580f42c000482800009044cb0554f4496a04c154044d08c001ac11e1dc60010b110000ec613ecf30b00b0900b001373d4160d4001b0f30f800020db08c000ec0b464ee440133c8121845b99e920203e05c140f0746f40d5b8220005612ef3194170000d044a14c10936012ae16b0002019826000120006615827a842512428458cd0e0240b102)) else (if Nat.ble j 24 then (if Nat.ble j 23 then 0xe07f0001c4005f4261cc76000b268c130680016da30000010f630e41259411000005b40b0002b0400a0003800000460a60a8bd1202a0015f1b6ea72c511540005061028250686ebb0f67680b128000000e000f518c5f531a481c100000037eac9e8281d8dc08d17124ab00000000343184b7d810164790005b134320dc711a86d0558b000001e43d1e41305cfd3883c0983f169221d40c71a30044812fc0d0012602016040ca264750010203013166b81e0a107800000e42f8e21edfa36000000195697315c1b0000085ecb0001419aa8774001b083ac4221501048c3c45800254001c1023281e2f8281d8aa0b4001fc120744203400c51741c40a16059148e80c40024b674102f0ec480003626ce5250181eccd07c32034380b00e1308c3263404086c5c2a0d00000136178003d98e001670711a0580000009024940cc00 else 0x481941608084000522cd4c1558e0b00e1685e0016c0c509564d8001ea14cfc13c0003400788152404d07ea8090000ac0d000002445d33c005881a06a5c5100b02ce30000a254152a414024930002a0004f6a13b0a8100282c0003f0519c0000071c2e0000089c170002b2444d23400152b715c120e00f048923b44908c260517a00000434a60008036c00144a00a99e0480e7c8820012d041101bc0086800808370f4ff001ae420001f02117465110b6494120000002c4a090e7666c466c0a1d0b208cb0724000019759207610a21e408278001e00a1e6bb0003205c0f0000b0902a0481404c14024273d81c05c127887e05c000e06b0b56e0af5b0b6ff1cd05040004a82d0380b0bc00179270000e0c8760a8002d5590281008c2a00000000360802300059078000b43c64000000001302b7802b0000e0d0700e03900243) else (if Nat.ble j 25 then 0x4000e1f916138861d53cc28240001a4f906094bd03c00b6ac7000163c8282ec1f2e02107885000c30400003c22034ed0000010c2c1f5000340d024001c0d2000970000000236adc3441c0c6a1671241f058007a80870400000000d800365360002100018051e90380000034204141458609c00158180004b03c0003089418000c82702c770009f085640b40a000242f44e0209403c38000270b432000001d44915d690000d0003003dcb26cdc440170583d0f05004c000645a6c02321077194004291d000df1c0004f0e34cd0a0514e058e30003a2c8292b8081e0d70019302c1c40c2e1c29d09d0c0007611c305a085030b42040b0289f0346a02574002863f888144004d83a2540e3340039d02084150f0b5ad850ae03629c70000003942415acb224130007000011b307f08af42f00d12c0a0007f20123180574180030c35 else 0x39000003f4151945d2186e574b9059df0b19d2c43b0e400294c50d07c05de003cdc0000c0002e090e60e025640000c81d5bc8d07458164160000a0bc0c238000cc21030000003d14c00048153988b0004c1380008852138190004c0002518dc362cdb0ccab12000060188700f0981a05c51028007181f0602a390511a00004351002060a818000b6002b339c0f000170f400002aa)))))) >>> ((i &&& 255)*10)) &&& 0x3ff
def qKt (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 3 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x424001001c10800000000200185041c30100080010214101000018c02140051614184040058000103860a0078104001051000000000c00008040021004082100c20b0010002040c3040000400025c20016005800208003020c085000010004140800c482051418080000420000185870a04002021800e04040161c00382100c0060000100100048a0a007880820181061008002141800000100220c18a000418312000000a685840404200020c1000000103021800302144001614084022800d000c4810a084820008003083c2070004180000c300120010002002090a00480 else 0x1c3c200001c00910182800a2018002243020010000080808018384850a041820208283200800a105808102001010600001001018612000840010481000c180043800a0210287101008206040000000a05101c0810030002000018a080038e0c0000416140061218081080048212241000a000011c147071408200040c00600182000600480182c10000041800008006081c00300086020000083121008000080020234207000000018000020204200102000102081881008003240408010000800400700001c1810008183081c1861604382020c3922020204020c18c0228002) else (if Nat.ble j 2 then 0x3a0010502080000a0028b06040020ca00012204e020200282140cd09000c580001c190060c08000146040a04201020028720181030c4800504081800004082000c782002430702281010c0408106a80010000d8b0c2c5111024000061c28000182806c30200000c3000084003020420108000011a00001080438602001020e08081022428200181860c202003200500041c3820008001080c1000050100060830010309800e000000e0800208001010c0c10000183001208580001c10c06001830c00501000400008001060c001800a0440000001851a0008006041000010001 else 0x230007002c982003c0a4183848304004870e10a000018100120030c0404000001c4041e1c789100c2020e1008604182810c041810600087000810e062c700006438b000458200780000448584161418a002c2021e00c8208000060214082021c1000208185140c10812481800c00401060c1800004088480000b0044a9100005820008283021c4801c18001060420d061460236080090e001050418000021808b023001c1a30100100418000044820a20080100090202342001408013121c18300040010610001040c000002c181023400112100000a1490d0c140050004007)) else (if Nat.ble j 5 then (if Nat.ble j 4 then 0xa002000e108051a0c30c020408006005850228385160c101002848022303802600100000009414281810a0800a002400b0e000190014100120000c040c2882600085021c684100c116060c10208200850420c0d1e00405241808226200020000006100058220580020e0008e0600289001400b1800480121430c0618001002400202244010c0018004001930e300010000681080058e040808c12141800204080481400e0c44b911c0c2801220302000830a1e3c180020818400002021a1c5030e0c98018080000838186020c28100340080000001020040022001051600309 else 0x43818220240800e0008b020020a001ca1e0c040a9001c00208341020a241081c2c00938181230060000000c20a00043000210089501c00200e008b000c7021a00201141088c00181803c00288001800300000100a088010014004281839506002800024182540910008000001c9c483000070102002a60004419060818f00100010839502021008100145020c0470208005000008100020010000000840838082000010b00101050004b02020818004040031008386040c188000450520741814404b8010182810a00105001412022200850e241801000009140c18b260c482) else (if Nat.ble j 6 then 0x41020104006970400c92002c7022e081860004cac0000305206c4030e1888104081020e180032c102070078603001008600c818b007410108013920084114081c200162c28b0015c001804500240c08a2e4018020002011608105000070006485810240305023000b000c3070038000040428014180020a00483060000304083850400e865210280062430000002831c2028d043d500040c20000002800048780082c7820e08006002cd0902240111454687040001304002813e1000c0400b062a04195000c005023410d041c28902043800000002465ca804e1c4802c10808 else 0x2618001200c4390020021042020300480091c0000902042861238106000c1844e08607100810b080c402020c0862454680004c31004107800228007025419136f40150a09a84084c400043408102185800a24a892b1c4010e041973a04000080031500000000618b86145820e1a0c2000228380276c39b06381100a1c0035e156820a048850c28f08023018000185a8002c081000408c0200005000020900014861a100813a3818c0020381521c59b1808005061c1900e0000416001030a6cc840000381001408b0004a010800a87642c0080a000810084285000c183083c118)))) >>> ((i &&& 255)*7)) &&& 0x7f
def qKu (key: Nat): Nat:=
  stT key fun h =>
  let d:= qKt ((h >>> 17) &&& 2047)
  let v:= qKv ((h + d*((h >>> 8) ||| 1)) % 6775)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qj: Roster:= ⟨qKw,qKu⟩
def qLP (i: Nat): ChoiceCut:= (if Nat.ble i 13 then (if Nat.ble i 6 then (if Nat.ble i 2 then (if Nat.ble i 0 then qBs else (if Nat.ble i 1 then qUH else qUI)) else (if Nat.ble i 4 then (if Nat.ble i 3 then qBv else qDU) else (if Nat.ble i 5 then qBw else qUJ))) else (if Nat.ble i 9 then (if Nat.ble i 7 then qAt else (if Nat.ble i 8 then qUK else qUL)) else (if Nat.ble i 11 then (if Nat.ble i 10 then qUM else qUN) else (if Nat.ble i 12 then qUO else qUP)))) else (if Nat.ble i 20 then (if Nat.ble i 16 then (if Nat.ble i 14 then qUR else (if Nat.ble i 15 then qUS else qUT)) else (if Nat.ble i 18 then (if Nat.ble i 17 then qUU else qUV) else (if Nat.ble i 19 then qUW else qUX))) else (if Nat.ble i 23 then (if Nat.ble i 21 then qUY else (if Nat.ble i 22 then qAf else qUZ)) else (if Nat.ble i 25 then (if Nat.ble i 24 then qUa else qDF) else (if Nat.ble i 26 then qUc else qUd)))))
def qLO (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 1 then (if Nat.ble j 0 then 0x1a0e084b45462d23425e19002b2b001844002a4b5d6b2c241f000a1a5a4c1cafb45414003c240e5f0b15004d00603e113b250809002f5f591500001e36200e1b00410946202b00110a31002214326f3057002ab62e093a007a080f460d28a60c0000e468190b1a0d460e000927347d230f3644421a312d8d3c1a2e5a3f144818162f004a00000e19180d33002500af2a0c330d36002d1f0f0014003b8c0c8a00252638000022000f09d800002008180f1e8c382b1a253b661f00262c0e0024ae0c29666c002b0f2400005b2f3d2c0c003f543a00152b2137299c44202566a9273f000f0ea5000028240a4058400044600a2b26bf271e0b0e350e0ecb000000 else 0x158a00b822bf18250b003900270e620022b418115f268d0000001e1e290c0c093b245fa5008f240b2c3821150b0b28085d128b12b16e413d0d0c0b2e6e002900490f651d0c000e1b003c1e00093300003f1d31092c0a09340b27000d3308000e2a0066000e2a9d2f212100005bb1224509000a1e475876182e362f7e00001a28000f370d6c0f1f3521590b193b113300190d0a08256d0d0f200d3b7e001d8a001e2130404a0e2f0a124144000e0000000036160e0e994f46093f2a00005a00444d3d1a6e000c22450829a0001f80688c0d3d00940a1c082c181900522f0b008400bf2d4bd82f082010002e0c2f000c2a000c873234b10e4e0009154e2f6b6224) else (if Nat.ble j 2 then 0x15427600190d76006800090b1e850c9f00650021212a3ac623292a2b7311092924000820a6000020000d46392a1d2a207f0834290028007a3608363a0021295c33308c151300000a0c412f2674000c0b090f00562300771d42192b17002e4628655a222dd4271d502e0000206b1b0d00346c08472b4e0a00410000461e193e3337450e1d080a1e3f560a51790c370b620c006d3284331a3059452f3b0000510c21620035000036000e002300b942b200081b50000850360d530f6a758e450b416a3e45abc8120a480d282c00081a302d5021007b006a46490000a228410d0c2109354c2a354f43b57008002419681c500d000e6ba132401834000a5f4b890000 else 0x1f0b00414637002ed5001fc51d000a17004f1c0d280d331f143199100a475a000e21461a00000030521c00251b003629082500465a33286b5b2fe5365a2459c3162c49274b00002c00))) >>> ((i &&& 255)*8)) &&& 0xff
def qLM (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x104778b14000302108008d18014700004900108650d14148428b1a60030520891c310508800350120e30438141400610700f6170c090100f2811c804934110c2551660c940100154005b041083018000004581b411400000052570074060403c11880011070060511813c00c50090802811c80060000070002410461410410050932020820841000022020001830413070c00140011072c000019b1cf0c00020c000c3011820431421031020000c40c22021461080c70400010030c1084008) >>> ((i &&& 255)*6)) &&& 0x3f
def qLN (key: Nat): Nat:=
  stT key fun h =>
  let d:= qLM ((h >>> 17) &&& 255)
  let v:= qLO ((h + d*((h >>> 8) ||| 1)) % 843)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qk: Roster:= ⟨qLP,qLN⟩
def qLn (i: Nat): ChoiceCut:= (if Nat.ble i 7 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then qAv else qDB) else (if Nat.ble i 2 then qBw else qAf)) else (if Nat.ble i 5 then (if Nat.ble i 4 then qDC else qDP) else (if Nat.ble i 6 then qUe else qUf))) else (if Nat.ble i 11 then (if Nat.ble i 9 then (if Nat.ble i 8 then qUg else qUh) else (if Nat.ble i 10 then qUi else qUj)) else (if Nat.ble i 13 then (if Nat.ble i 12 then qUk else qUl) else (if Nat.ble i 14 then qUn else qUo))))
def qLm (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x3c1d133f6000271a1f20232e1520100824576a5286151b0f251225207d3f511a55000a007c0b6b1f0027090000173f5587682000224521083200132c7c4800136924634f42003d0b000f2e005d0000322151151a1e0e6d0c4b25132031516e217b591317147c860e15393211501a4800001c208051080f00325a1a39000f000913000014103c0e0d2b00144253561e316e300018001600836a0d53314a005b1717830013000f162f490f00000a17120000100b5400252e163f122d845c00400f37082f7b10002b3c2b001430730b000f38400087282f80410015003417462534280d21683f0000000031001c5644140c127b4313113a3f5c140012450000235e else 0x7a1e131e1e007700502e0027000a250b18002a37006e550c3a306a4513345a3f0f320b4587125a134b5d0b3e00250d4422115f6f100816133f5700120000181434210a2118121e000c147200456b00002f170f49091e13171b16292d2d5f214e12282e11130e6e0c47193857530f0016845c300000113814574700000e0c00310000001a00160b630053302c3333391514237a2c0a007a00164525580d1156)) >>> ((i &&& 255)*8)) &&& 0xff
def qLk (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x30014d4da14504010130534008e7c020b0885c30000030851c13c30c02823c800b0c000320200b00001c5440c1a031041000451000400000581800050040000000410811400170c800204d0410410062c30896010460403023c02820050010c0) >>> ((i &&& 255)*6)) &&& 0x3f
def qLl (key: Nat): Nat:=
  stT key fun h =>
  let d:= qLk ((h >>> 17) &&& 127)
  let v:= qLm ((h + d*((h >>> 8) ||| 1)) % 415)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qx: Roster:= ⟨qLn,qLl⟩
def qMJ (i: Nat): ChoiceCut:= (if Nat.ble i 8 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then qUp else qDW) else (if Nat.ble i 2 then qBx else qDX)) else (if Nat.ble i 5 then (if Nat.ble i 4 then qUq else qUr) else (if Nat.ble i 6 then qUs else (if Nat.ble i 7 then qUt else qUu)))) else (if Nat.ble i 12 then (if Nat.ble i 10 then (if Nat.ble i 9 then qCw else qUv) else (if Nat.ble i 11 then qUw else qUx)) else (if Nat.ble i 14 then (if Nat.ble i 13 then qUy else qUz) else (if Nat.ble i 15 then qVA else (if Nat.ble i 16 then qVB else qVC)))))
def qMI (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x2b1c2b2026136d0d2a11000c3400150a0c3736370051091b00684742000b165887105b0034160c5a001824552c0f41009539155d72110c0095300e09000e1993170d2e1d6100180e1522006700130d11090a1072000f6a1c3549100b09926e1353000a131e1768003a0000000b006c881a9616081e0b3c00461d9346255b0f0f4c26124d1f1e000d130d6b000d333d8812005e1f2f001400557e410e85000f1a1412370916650009271884080f0a1647000095000b2912340030101614610090009200103b0031000e30970f4043696b1b273c560d0f000a430c13001000320038001900551f3f1e9300570a32) >>> ((i &&& 255)*8)) &&& 0xff
def qMG (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x845e861d440108004b1c51411020c0205305045187041a041c32840400081061802101930003c708700a4803c0003180) >>> ((i &&& 255)*6)) &&& 0x3f
def qMH (key: Nat): Nat:=
  stT key fun h =>
  let d:= qMG ((h >>> 17) &&& 63)
  let v:= qMI ((h + d*((h >>> 8) ||| 1)) % 237)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qy: Roster:= ⟨qMJ,qMH⟩
def qMh (i: Nat): ChoiceCut:= (if Nat.ble i 10 then (if Nat.ble i 4 then (if Nat.ble i 1 then (if Nat.ble i 0 then qVD else qVE) else (if Nat.ble i 2 then qBv else (if Nat.ble i 3 then qDW else qDU))) else (if Nat.ble i 7 then (if Nat.ble i 5 then qVG else (if Nat.ble i 6 then qAt else qVH)) else (if Nat.ble i 8 then qVI else (if Nat.ble i 9 then qVJ else qVK)))) else (if Nat.ble i 16 then (if Nat.ble i 13 then (if Nat.ble i 11 then qDX else (if Nat.ble i 12 then qVL else qDa)) else (if Nat.ble i 14 then qVM else (if Nat.ble i 15 then qVN else qVO))) else (if Nat.ble i 19 then (if Nat.ble i 17 then qVQ else (if Nat.ble i 18 then qVR else qVS)) else (if Nat.ble i 20 then qVT else (if Nat.ble i 21 then qVU else qVV)))))
def qMg (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0x1c1d640b930b1d0f1f8a261553591c1628171f300bad17450d4b00000e3a0000524c0d4e4e0078141e0d19000d7648001fbb136a00280e1573137d7c2d2d17000059004009005676583f0d26003250331a0e0000003908530044301e2e1b30571aa43b1c19170e3d0b3400320d17bf0828340f560a1f1c28001a2d295f466c840c1a19322e1825002b11af876f20a40f3a0c001f1b2fb419172d420035253b260b633c165c85243c1e1800202e1d25130b0000143d272d4a0016152d2f00121911002632002e00000d467911560b7d000e1a340000843f1e2b0b281a292c1364261e0c39085c113400612d102f2f220c411d2f0b27360f4721244e00261b0c else (if Nat.ble j 1 then 0x32134c1400140c0a11211b2625313d876f274e524b0e10311d61171e1e49512f1547b10c000f10130b19380a00000b2d300022780935080000481d0000195040854a1700002a120e1600221025230020433a443326254c225b5a000c0e10171d26485b181800000000171500b5170f13294b24162b0058000a4600530a135f1c00510e4e4f001d0a49490e121cbd108d7e00282a370082269f131a1f483e5a50334581811735000b0a001a2d7b853db0140053840000690e15211d3c4e1846095e0a0e1dae42008f0033124c0c410d2c58ac162d48275d182f000a0033001c0e310f28510c0a2a24180e330f09000b245d0d0920560053a10b217a7f3e0d00 else 0x1c00541444430c1b8c00161022004a00002f000014942725124c381cbb00005a3e0c0000140091000084216b244d460b33000014410058af6f0045184b0c322f0e3f0945001a2822080c440e000000256700260c220062423c1500545d0000483009000000000b143300000f003130540c00101e1e19002c0017181a000e481c6a00001222092c))) >>> ((i &&& 255)*8)) &&& 0xff
def qMe (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x90828a0010c000002b05101044190000008514a08660010109500118404330204724200e01700000b0030000c100308104500b0422400010060403830000033450c72800800d000100004310a0c214b0000800011040800800801101010c61800830000830063040010c00000000822000c21c81480400080072000430c300910608608d3400080431c10000100050000440000000041400000890410010400450002050020400400c00002890410800040c2000000040045044001002005000) >>> ((i &&& 255)*6)) &&& 0x3f
def qMf (key: Nat): Nat:=
  stT key fun h =>
  let d:= qMe ((h >>> 17) &&& 255)
  let v:= qMg ((h + d*((h >>> 8) ||| 1)) % 647)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def ql: Roster:= ⟨qMh,qMf⟩
def qNH (i: Nat): ChoiceCut:= (if Nat.ble i 17 then (if Nat.ble i 8 then (if Nat.ble i 3 then (if Nat.ble i 1 then (if Nat.ble i 0 then qAt else qVW) else (if Nat.ble i 2 then qVX else qVY)) else (if Nat.ble i 5 then (if Nat.ble i 4 then qVZ else qVb) else (if Nat.ble i 6 then qVc else (if Nat.ble i 7 then qVd else qVe)))) else (if Nat.ble i 12 then (if Nat.ble i 10 then (if Nat.ble i 9 then qVf else qVg) else (if Nat.ble i 11 then qVh else qVi)) else (if Nat.ble i 14 then (if Nat.ble i 13 then qVj else qDa) else (if Nat.ble i 15 then qVk else (if Nat.ble i 16 then qVl else qVm))))) else (if Nat.ble i 26 then (if Nat.ble i 21 then (if Nat.ble i 19 then (if Nat.ble i 18 then qVn else qVo) else (if Nat.ble i 20 then qVp else qVq)) else (if Nat.ble i 23 then (if Nat.ble i 22 then qVr else qVs) else (if Nat.ble i 24 then qVt else (if Nat.ble i 25 then qVu else qVw)))) else (if Nat.ble i 30 then (if Nat.ble i 28 then (if Nat.ble i 27 then qVx else qVy) else (if Nat.ble i 29 then qVz else qWA)) else (if Nat.ble i 32 then (if Nat.ble i 31 then qWB else qWC) else (if Nat.ble i 33 then qWD else (if Nat.ble i 34 then qWE else qWF))))))
def qNG (i: Nat): Nat:=
  let j:= i >>> 8
  (((if Nat.ble j 0 then 0xa9a418001c02d6487048003a351d93628370c028003b2393c8a9a2f8684c000c83c00006383038000d8ac18fb1a1f818420d05800481b8fc180f3e95c34081e9bd580f1983c34221d8210a001f82c4a1e67a7032be178007c491e10c6e001d03c1e5a1f02c1a100007800008405118ba4e08c461a000d820180529c16cc59128361b12934000000020561e1e168001b42038362c881205400040743a0f0a024001c000bc003f060fc3e00068743909000e6140800000780b21b944ef62390434234a035bb102f3001232160dd8a2b0000000ec0f9e83837278243808000205e8609800003f0026822485522e2e312f800005600114ee581a00094340642c005b000d9fa4d0c800b86612098203c0049c005f7402c92de00208843c57184ce0c else 0x1e1a8312e19003483e60208c41e7c00000421400124900b18b18009d0b929b6000011414820e83c003c0002e34000783c5c001644436002900033100c028620f290ec9e2b0023016003c0d04c0027000001d003e0520845800203c34249701b62024e200340941a0800020683815178140c1e800f600108ec3c72111b0261c1f8804e2004c1c0048000a434002588cc65d)) >>> ((i &&& 255)*9)) &&& 0x1ff
def qNE (i: Nat): Nat:=
  let j:= i >>> 8
  ((0x1d808f01a4090c90c00005882021465c30030650890442402501082400800477400880c904160704e09d0010800c004308800104004000200400c08200000004000c083f8234408004010a6490000c40c22420020d40800000010001400000c4) >>> ((i &&& 255)*6)) &&& 0x3f
def qNF (key: Nat): Nat:=
  stT key fun h =>
  let d:= qNE ((h >>> 17) &&& 127)
  let v:= qNG ((h + d*((h >>> 8) ||| 1)) % 385)
  if v &&& 7 == h >>> 29 then v >>> 3 else 0
def qm: Roster:= ⟨qNH,qNF⟩

def zgBase (p : Params) (_ _ : Nat) (ws : Ws) := reach2W p.m p.t p.q ws
def zgNext (p : Params) (c : Roster) (j : Nat) (prev : Nat → Nat → Ws → Bool) (ls pz : Nat) (ws : Ws) :=
  if c.use p (j+1) ls pz ws then false else stepF p.m p.t p.sp p.g j prev ls pz ws
theorem zgInc (p : Params) (c : Roster) (k : Nat) (f : Nat → Nat → Ws → Bool)
    (eq : f = runWith p (c.use p) k) (ctx : CtxO p) (s : St) (h : Psbl p k s) : (!f s.ls s.pz s.ws) = false := by
  rw [eq,eY77 p ctx _ (c.valid p ctx) _ _ h]; rfl
abbrev winc (f : St → Bool) (l : List St) (a b : Nat) := ((l.drop a).take b).all f = true
theorem cFirst {l : List St} {f : St → Bool} {b : Nat} (h : winc f l 0 b) (t : (l.drop b).all f = true) : l.all f = true := eY4 l f b h t
theorem cNext {l : List St} {f : St → Bool} {a b : Nat} (h : winc f l a b) (t : (l.drop (a+b)).all f = true) : (l.drop a).all f = true := eY2 l f a b h t
theorem n0: B 1830 1830 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n1: B 1382 1382 5:=
  transportFast [45,37] n0 (by decide +kernel)

theorem n2: B 1635 1635 5:=
  transportFast [44,37,2] n0 (by decide +kernel)

theorem n3: B 1351 1351 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n4: B 869 869 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n5: B 1379 323 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n6: B 1351 323 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n7: B 1379 353 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n8: B 1351 326 6:=
  transportFast [38,2] n6 (by decide +kernel)

theorem n9: B 1830 1286 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n10: B 1635 1091 5:=
  transportFast [44,37,2] n9 (by decide +kernel)

theorem n11: B 869 325 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n12: B 1895 1351 8:=
  certB (ls:=[(1635,6),(1830,6),(869,5)]) (cs:=[]) (eY0 n10 (eY0 n9 (eY0 n11 eY1))) eY1 (by decide +kernel)

theorem n13: B 1830 1314 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n14: B 1635 1121 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n15: B 1635 1122 6:=
  transportFast [44,37,2] n13 (by decide +kernel)

theorem n16: B 1827 1315 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n17: B 1831 1319 6:=
  certB (ls:=[(1827,5)]) (cs:=[(1830,1830,5)]) (eY0 n16 eY1) (eY0 n0 eY1) (by decide +kernel)

theorem n18: B 1830 1318 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n19: B 1635 1123 5:=
  transportFast [44,37,2] n18 (by decide +kernel)

theorem n20: B 1639 1127 6:=
  transportFast [44,37,2] n17 (by decide +kernel)

theorem n21: B 869 357 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n22: B 837 325 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n23: B 1895 1383 8:=
  certB (ls:=[(1831,7),(1635,6),(1830,6),(1639,7),(869,5),(837,4)]) (cs:=[(1895,1351,8),(1830,1314,6),(1635,1121,6),(1635,1122,6)]) (eY0 n17 (eY0 n19 (eY0 n18 (eY0 n20 (eY0 n21 (eY0 n22 eY1)))))) (eY0 n12 (eY0 n13 (eY0 n14 (eY0 n15 eY1)))) (by decide +kernel)

theorem n24: B 1834 1290 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n25: B 1578 1034 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n26: B 1838 1294 7:=
  certB (ls:=[(1834,6),(1830,6),(1578,4)]) (cs:=[]) (eY0 n24 (eY0 n9 (eY0 n25 eY1))) eY1 (by decide +kernel)

theorem n27: B 1383 1095 7:=
  transportFast [51,45,37,15,3] n26 (by decide +kernel)

theorem n28: B 1830 1570 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n29: B 1351 1091 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n30: B 1382 1122 5:=
  transportFast [45,37] n28 (by decide +kernel)

theorem n31: B 325 65 2:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n32: B 1895 1635 8:=
  certB (ls:=[(1830,6),(1351,6),(1382,6),(325,3)]) (cs:=[]) (eY0 n28 (eY0 n29 (eY0 n30 (eY0 n31 eY1)))) eY1 (by decide +kernel)

theorem n33: B 1351 1093 6:=
  transportFast [52,8] n6 (by decide +kernel)

theorem n34: B 1351 1094 6:=
  transportFast [52,40,8,1] n6 (by decide +kernel)

theorem n35: B 1830 1574 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n36: B 1351 1095 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n37: B 1379 1123 5:=
  transportFast [51,45,37,2] n18 (by decide +kernel)

theorem n38: B 1895 1639 8:=
  certB (ls:=[(1830,6),(1351,6),(1379,6)]) (cs:=[(1383,1095,7),(1895,1635,8),(1351,1093,6),(1351,1094,6)]) (eY0 n35 (eY0 n36 (eY0 n37 eY1))) (eY0 n27 (eY0 n32 (eY0 n33 (eY0 n34 eY1)))) (by decide +kernel)

theorem n39: B 1383 1287 7:=
  transportFast [45,37,3] n26 (by decide +kernel)

theorem n40: B 1351 1283 6:=
  transportFast [40,1] n6 (by decide +kernel)

theorem n41: B 1351 1285 6:=
  transportFast [52,38,8,2] n6 (by decide +kernel)

theorem n42: B 1895 1830 8:=
  transportFast [38,2] n32 (by decide +kernel)

theorem n43: B 1895 1831 8:=
  transportFast [38,2] n38 (by decide +kernel)

theorem n44: B 1895 1895 8:=
  certB (ls:=[(1382,6),(1830,6),(1635,6),(1351,6),(869,5)]) (cs:=[(1379,323,6),(1351,323,6),(1379,353,6),(1351,326,6),(1895,1351,8),(1830,1314,6),(1635,1121,6),(1635,1122,6),(1895,1383,8),(1383,1095,7),(1895,1635,8),(1351,1093,6),(1351,1094,6),(1895,1639,8),(1383,1287,7),(1351,1283,6),(1351,1285,6),(1895,1830,8),(1895,1831,8)]) (eY0 n1 (eY0 n0 (eY0 n2 (eY0 n3 (eY0 n4 eY1))))) (eY0 n5 (eY0 n6 (eY0 n7 (eY0 n8 (eY0 n12 (eY0 n13 (eY0 n14 (eY0 n15 (eY0 n23 (eY0 n27 (eY0 n32 (eY0 n33 (eY0 n34 (eY0 n38 (eY0 n39 (eY0 n40 (eY0 n41 (eY0 n42 (eY0 n43 eY1))))))))))))))))))) (by decide +kernel)

theorem n45: B 938 938 4:=
  transportFast [51,37,15,1] n4 (by decide +kernel)

theorem n46: B 940 940 4:=
  transportFast [51,44,38,15,8,2] n4 (by decide +kernel)

theorem n47: B 934 934 4:=
  transportFast [37,1] n4 (by decide +kernel)

theorem n48: B 910 910 5:=
  transportFast [58,51,37,15,8,1] n3 (by decide +kernel)

theorem n49: B 942 942 6:=
  certB (ls:=[(938,5),(940,5),(934,5)]) (cs:=[(910,910,5)]) (eY0 n45 (eY0 n46 (eY0 n47 eY1))) (eY0 n48 eY1) (by decide +kernel)

theorem n50: B 1806 1806 5:=
  transportFast [58,51,46,40,15,8,1] n3 (by decide +kernel)

theorem n51: B 1446 1446 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n52: B 1706 1706 5:=
  transportFast [51,15] n51 (by decide +kernel)

theorem n53: B 1834 1834 5:=
  transportFast [51,15] n0 (by decide +kernel)

theorem n54: B 1830 774 6:=
  transportFast [51,44,38,2] n5 (by decide +kernel)

theorem n55: B 1806 774 6:=
  transportFast [51,44,38,15,2] n6 (by decide +kernel)

theorem n56: B 1806 778 6:=
  transportFast [45,39,3] n6 (by decide +kernel)

theorem n57: B 1830 804 6:=
  transportFast [51,44,38,2] n7 (by decide +kernel)

theorem n58: B 1706 1162 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n59: B 1706 1186 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n60: B 910 394 6:=
  transportFast [58,37,9,1] n6 (by decide +kernel)

theorem n61: B 910 396 6:=
  transportFast [58,44,38,15,9,2] n6 (by decide +kernel)

theorem n62: B 1446 1158 6:=
  transportFast [51,15] n58 (by decide +kernel)

theorem n63: B 910 646 6:=
  transportFast [58,51,37,15,8,1] n6 (by decide +kernel)

theorem n64: B 1446 1186 6:=
  transportFast [51,15] n59 (by decide +kernel)

theorem n65: B 910 652 6:=
  transportFast [58,51,45,39,8,3] n6 (by decide +kernel)

theorem n66: B 942 398 7:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n67: B 942 782 7:=
  transportFast [51,44,15,8] n66 (by decide +kernel)

theorem n68: B 910 774 6:=
  transportFast [58,51,44,38,15,2] n6 (by decide +kernel)

theorem n69: B 910 778 6:=
  transportFast [58,45,39,3] n6 (by decide +kernel)

theorem n70: B 1446 1316 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n71: B 942 814 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n72: B 1454 1326 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n73: B 1958 1830 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n74: B 910 782 5:=
  transportFast [58,44,38,15,9,2] n36 (by decide +kernel)

theorem n75: B 1706 1578 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n76: B 1966 1838 8:=
  certB (ls:=[(942,7),(1454,7),(1958,7),(910,6),(1706,6)]) (cs:=[(942,782,7),(910,774,6),(910,778,6),(1446,1316,6)]) (eY0 n71 (eY0 n72 (eY0 n73 (eY0 n74 (eY0 n75 eY1))))) (eY0 n67 (eY0 n68 (eY0 n69 (eY0 n70 eY1)))) (by decide +kernel)

theorem n77: B 1379 1347 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n78: B 1382 1350 5:=
  transportFast [38,2] n77 (by decide +kernel)

theorem n79: B 1383 1351 7:=
  certB (ls:=[(1379,6),(1382,6)]) (cs:=[(1379,323,6),(1383,1095,7),(1383,1287,7)]) (eY0 n77 (eY0 n78 eY1)) (eY0 n5 (eY0 n27 (eY0 n39 eY1))) (by decide +kernel)

theorem n80: B 1838 1806 7:=
  transportFast [51,44,38,15,2] n79 (by decide +kernel)

theorem n81: B 1966 1966 8:=
  certB (ls:=[(942,7),(1806,6),(1446,6),(1706,6),(1834,6)]) (cs:=[(1830,774,6),(1806,774,6),(1806,778,6),(1830,804,6),(1706,1162,6),(1706,1186,6),(910,394,6),(910,396,6),(1446,1158,6),(910,646,6),(1446,1186,6),(910,652,6),(942,782,7),(910,774,6),(910,778,6),(1446,1316,6),(1966,1838,8),(1838,1806,7)]) (eY0 n49 (eY0 n50 (eY0 n51 (eY0 n52 (eY0 n53 eY1))))) (eY0 n54 (eY0 n55 (eY0 n56 (eY0 n57 (eY0 n58 (eY0 n59 (eY0 n60 (eY0 n61 (eY0 n62 (eY0 n63 (eY0 n64 (eY0 n65 (eY0 n67 (eY0 n68 (eY0 n69 (eY0 n70 (eY0 n76 (eY0 n80 eY1)))))))))))))))))) (by decide +kernel)

theorem n82: B 739 739 4:=
  transportFast [44,8] n4 (by decide +kernel)

theorem n83: B 715 715 5:=
  transportFast [46,38,29,22,2] n0 (by decide +kernel)

theorem n84: B 739 707 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n85: B 745 713 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n86: B 747 715 6:=
  certB (ls:=[(739,5),(745,4)]) (cs:=[]) (eY0 n84 (eY0 n85 eY1)) eY1 (by decide +kernel)

theorem n87: B 747 747 6:=
  certB (ls:=[(739,5)]) (cs:=[(715,715,5),(747,715,6)]) (eY0 n82 eY1) (eY0 n83 (eY0 n86 eY1)) (by decide +kernel)

theorem n88: B 1251 1251 5:=
  transportFast [38,2] n51 (by decide +kernel)

theorem n89: B 1611 1611 5:=
  transportFast [44,37,29,22,2] n0 (by decide +kernel)

theorem n90: B 1635 579 6:=
  transportFast [51] n5 (by decide +kernel)

theorem n91: B 1611 579 6:=
  transportFast [51,29,22] n5 (by decide +kernel)

theorem n92: B 1611 585 6:=
  transportFast [51,29,22] n7 (by decide +kernel)

theorem n93: B 1611 586 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n94: B 715 201 6:=
  transportFast [52,44,29,22] n14 (by decide +kernel)

theorem n95: B 715 202 6:=
  transportFast [46,38,29,22,2] n13 (by decide +kernel)

theorem n96: B 747 587 7:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n97: B 715 579 6:=
  transportFast [58,51,44,29,22] n5 (by decide +kernel)

theorem n98: B 715 585 6:=
  transportFast [58,51,44,29,22] n7 (by decide +kernel)

theorem n99: B 715 586 6:=
  transportFast [52,44] n93 (by decide +kernel)

theorem n100: B 1251 1155 6:=
  transportFast [51,38,15,2] n58 (by decide +kernel)

theorem n101: B 1258 1186 6:=
  transportFast [51,38] n59 (by decide +kernel)

theorem n102: B 1251 1185 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n103: B 1251 1186 6:=
  transportFast [51,38,15,2] n59 (by decide +kernel)

theorem n104: B 1251 1219 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n105: B 1258 1226 5:=
  transportFast [15,3] n104 (by decide +kernel)

theorem n106: B 1635 1603 5:=
  transportFast [51] n77 (by decide +kernel)

theorem n107: B 1707 1675 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n108: B 1763 1731 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n109: B 1771 1739 8:=
  certB (ls:=[(747,7),(1258,6),(1635,6),(1707,7),(1763,7)]) (cs:=[(1635,579,6),(1706,1162,6),(747,587,7),(1251,1155,6)]) (eY0 n86 (eY0 n105 (eY0 n106 (eY0 n107 (eY0 n108 eY1))))) (eY0 n90 (eY0 n58 (eY0 n96 (eY0 n100 eY1)))) (by decide +kernel)

theorem n110: B 715 707 5:=
  transportFast [58,51,44,29,22] n77 (by decide +kernel)

theorem n111: B 1611 1603 5:=
  transportFast [51,29,22] n77 (by decide +kernel)

theorem n112: B 1706 1698 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n113: B 1258 1250 5:=
  transportFast [51,38] n112 (by decide +kernel)

theorem n114: B 1771 1763 8:=
  certB (ls:=[(715,6),(1611,6),(1258,6),(1706,6)]) (cs:=[(1611,579,6),(1706,1186,6),(715,579,6),(1258,1186,6)]) (eY0 n110 (eY0 n111 (eY0 n113 (eY0 n112 eY1)))) (eY0 n91 (eY0 n59 (eY0 n97 (eY0 n101 eY1)))) (by decide +kernel)

theorem n115: B 1834 1826 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n116: B 715 714 5:=
  transportFast [51,46,38,29,22,16,2] n115 (by decide +kernel)

theorem n117: B 1251 1250 5:=
  transportFast [51,38,15,2] n112 (by decide +kernel)

theorem n118: B 651 650 3:=
  transportFast [51,44,37,15,1,72] n22 (by decide +kernel)

theorem n119: B 1571 1570 3:=
  transportFast [65,59,44,41,16,9,3,72] n22 (by decide +kernel)

theorem n120: B 1707 1706 6:=
  certB (ls:=[(651,4),(1571,4)]) (cs:=[]) (eY0 n118 (eY0 n119 eY1)) eY1 (by decide +kernel)

theorem n121: B 1635 1634 5:=
  transportFast [51,44,37,15,2] n115 (by decide +kernel)

theorem n122: B 1771 1770 8:=
  certB (ls:=[(715,6),(1251,6),(1707,7),(1635,6)]) (cs:=[(1611,586,6),(715,202,6),(715,586,6),(1251,1186,6)]) (eY0 n116 (eY0 n117 (eY0 n120 (eY0 n121 eY1)))) (eY0 n93 (eY0 n95 (eY0 n99 (eY0 n103 eY1)))) (by decide +kernel)

theorem n123: B 1771 1771 8:=
  certB (ls:=[(1706,6),(747,7),(1251,6),(1635,6),(1611,6)]) (cs:=[(1635,579,6),(1611,579,6),(1611,585,6),(1611,586,6),(1706,1162,6),(1706,1186,6),(715,201,6),(715,202,6),(747,587,7),(715,579,6),(715,585,6),(715,586,6),(1251,1155,6),(1258,1186,6),(1251,1185,6),(1251,1186,6),(1771,1739,8),(1771,1763,8),(1771,1770,8)]) (eY0 n52 (eY0 n87 (eY0 n88 (eY0 n2 (eY0 n89 eY1))))) (eY0 n90 (eY0 n91 (eY0 n92 (eY0 n93 (eY0 n58 (eY0 n59 (eY0 n94 (eY0 n95 (eY0 n96 (eY0 n97 (eY0 n98 (eY0 n99 (eY0 n100 (eY0 n101 (eY0 n102 (eY0 n103 (eY0 n109 (eY0 n114 (eY0 n122 eY1))))))))))))))))))) (by decide +kernel)

theorem n124: B 1511 1511 8:=
  transportFast [51,39,15,3] n81 (by decide +kernel)

theorem n125: B 651 138 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n126: B 1550 522 3:=
  transportFast [58,51,45,9,2] n125 (by decide +kernel)

theorem n127: B 1095 67 3:=
  transportFast [58,37,15,8,2] n125 (by decide +kernel)

theorem n128: B 1102 74 3:=
  transportFast [58,37,9,2] n125 (by decide +kernel)

theorem n129: B 1615 587 7:=
  certB (ls:=[(1550,4),(1095,4),(1102,4)]) (cs:=[]) (eY0 n126 (eY0 n127 (eY0 n128 eY1))) eY1 (by decide +kernel)

theorem n130: B 1574 1058 3:=
  transportFast [52,46,29,23,2] n125 (by decide +kernel)

theorem n131: B 654 138 3:=
  transportFast [2] n125 (by decide +kernel)

theorem n132: B 1550 1034 3:=
  transportFast [52,46,2] n125 (by decide +kernel)

theorem n133: B 1710 1194 7:=
  certB (ls:=[(1574,4),(654,4),(1550,4)]) (cs:=[]) (eY0 n130 (eY0 n131 (eY0 n132 eY1))) eY1 (by decide +kernel)

theorem n134: B 719 587 7:=
  transportFast [52,44] n129 (by decide +kernel)

theorem n135: B 751 619 8:=
  certB (ls:=[]) (cs:=[(719,587,7)]) eY1 (eY0 n134 eY1) (by decide +kernel)

theorem n136: B 1255 1187 7:=
  transportFast [51,38,3] n133 (by decide +kernel)

theorem n137: B 1767 1699 8:=
  certB (ls:=[]) (cs:=[(1255,1187,7)]) eY1 (eY0 n136 eY1) (by decide +kernel)

theorem n138: B 1262 1258 6:=
  transportFast [51,38,2] n120 (by decide +kernel)

theorem n139: B 718 714 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n140: B 199 195 3:=
  transportFast [51,45,8,72] n22 (by decide +kernel)

theorem n141: B 654 650 3:=
  transportFast [51,37,15,1,72] n22 (by decide +kernel)

theorem n142: B 719 715 6:=
  certB (ls:=[(718,5),(199,4),(654,4)]) (cs:=[]) (eY0 n139 (eY0 n140 (eY0 n141 eY1))) eY1 (by decide +kernel)

theorem n143: B 1639 1635 6:=
  transportFast [52,46,29,23] n142 (by decide +kernel)

theorem n144: B 1710 1706 6:=
  transportFast [2] n120 (by decide +kernel)

theorem n145: B 206 202 3:=
  transportFast [51,45,39,8,72] n22 (by decide +kernel)

theorem n146: B 1775 1771 9:=
  certB (ls:=[(1262,7),(719,7),(1639,7),(1710,7),(206,4)]) (cs:=[(1615,587,7),(1710,1194,7),(751,619,8),(1767,1699,8)]) (eY0 n138 (eY0 n142 (eY0 n143 (eY0 n144 (eY0 n145 eY1))))) (eY0 n129 (eY0 n133 (eY0 n135 (eY0 n137 eY1)))) (by decide +kernel)

theorem n147: B 1775 1775 9:=
  certB (ls:=[]) (cs:=[(1771,1771,8),(1615,587,7),(1710,1194,7),(751,619,8),(1767,1699,8),(1775,1771,9)]) eY1 (eY0 n123 (eY0 n129 (eY0 n133 (eY0 n135 (eY0 n137 (eY0 n146 eY1)))))) (by decide +kernel)

theorem n148: B 1358 1358 5:=
  transportFast [52,40,15,8,1] n3 (by decide +kernel)

theorem n149: B 877 877 6:=
  transportFast [44,8] n87 (by decide +kernel)

theorem n150: B 1382 326 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n151: B 1379 323 5:=
  transportFast [38,2] n150 (by decide +kernel)

theorem n152: B 1122 66 2:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n153: B 1315 259 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n154: B 1318 262 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n155: B 1123 67 3:=
  transportFast [44,37,2] n154 (by decide +kernel)

def qX: Params:= ⟨22548665685,17179939156,5368726529,0x7ffffffff,0x820820820,0x9249258a2,8,axW 327,[(1382,6),(1379,6),(1122,3),(1315,4),(1318,4),(1123,4)].map laneOf,[].map cutOf⟩
def qDz: W:= ⟨0x15,0x3ff,0x42108421,0x3de,0x421087de,0x1001001,0x0,0x1001001⟩
def qEA: W:= ⟨0x540,0xffc00,0x84210842,0xef400,0x842ef442,0x0,0x0,0x0⟩
def qEB: W:= ⟨0x15000,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x40041040,0x0,0x40041040⟩
def qEC: W:= ⟨0x40001041,0x1f07c00,0x25294a529,0x1605800,0x25364d929,0x1040000,0x0,0x1040000⟩
def qED: W:= ⟨0x100004104,0xf801f,0x5294a5294,0x5800b,0x52945d28b,0x40001000,0x0,0x40001000⟩
def qBA: St:= ⟨0,0x8a28a2861,[qDz,qEA,qEB,qEC,qED]⟩
theorem qDy: qX.states = [qBA]:= by decide +kernel
def qDi := zgBase qX
def qDj := zgNext qX qAB 2 qDi
def qDk := zgNext qX qAB 3 qDj
def qDl := zgNext qX qAB 4 qDk
def qDm := zgNext qX qAB 5 qDl
def qCF := zgNext qX qAB 6 qDm
def qAM (s: St):= !qCF s.ls s.pz s.ws
theorem qDn (ctx : CtxO qX) (s : St) (h : Psbl qX 7 s) : qAM s = false := zgInc qX qAB 7 qCF rfl ctx s h

def qBB := kidsL qX.m qX.sp qX.g 7 qBA
abbrev qAj := winc qAM qBB
theorem qDo : qAj 0 8 := by decide +kernel
theorem qDs : qAj 8 8 := by decide +kernel
theorem qDp : qAj 16 8 := by decide +kernel
theorem qDq : qAj 24 8 := by decide +kernel
theorem qDr: (qBB.drop 32).all qAM = true:= by decide +kernel
theorem qDt: qBB.all qAM = true:= (cFirst qDo (cNext qDs (cNext qDp (cNext qDq qDr))))

set_option maxRecDepth 100000 in
theorem n156: B 1383 327 8:=
  certParts (ls:=[(1382,6),(1379,6),(1122,3),(1315,4),(1318,4),(1123,4)]) (cs:=[]) (eY0 n150 (eY0 n151 (eY0 n152 (eY0 n153 (eY0 n154 (eY0 n155 eY1)))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qX → ∀ s ∈ qX.states, ¬Psbl qX 8 s
    intro ctx
    rw [qDy]
    exact (eY0 (validKids qX 5 qBA qAM ctx (qDn ctx) (by decide +kernel) qDt) eY1))

theorem n157: B 1895 839 9:=
  certB (ls:=[]) (cs:=[(1383,327,8)]) eY1 (eY0 n156 eY1) (by decide +kernel)

theorem n158: B 1356 324 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n159: B 1294 262 4:=
  transportFast [58,37,22,72] n158 (by decide +kernel)

theorem n160: B 1098 66 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n161: B 1358 326 7:=
  certB (ls:=[(1356,5),(1294,5),(1098,4)]) (cs:=[]) (eY0 n158 (eY0 n159 (eY0 n160 eY1))) eY1 (by decide +kernel)

theorem n162: B 1351 323 7:=
  transportFast [38,15,3] n161 (by decide +kernel)

theorem n163: B 1314 288 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n164: B 1122 96 3:=
  transportFast [44,37] n163 (by decide +kernel)

theorem n165: B 1091 65 3:=
  transportFast [44,37,29,22,15,2] n163 (by decide +kernel)

theorem n166: B 1379 353 7:=
  certB (ls:=[(1314,4),(1122,4),(1091,4)]) (cs:=[]) (eY0 n163 (eY0 n164 (eY0 n165 eY1))) eY1 (by decide +kernel)

theorem n167: B 1351 326 7:=
  transportFast [3] n161 (by decide +kernel)

theorem n168: B 1126 102 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n169: B 1318 294 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n170: B 1314 290 2:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n171: B 1382 358 6:=
  certB (ls:=[(1126,4),(1318,4),(1314,3)]) (cs:=[]) (eY0 n168 (eY0 n169 (eY0 n170 eY1))) eY1 (by decide +kernel)

theorem n172: B 1379 355 6:=
  transportFast [38,2] n171 (by decide +kernel)

theorem n173: B 1286 262 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n174: B 1314 290 3:=
  transportFast [29,23,17] n173 (by decide +kernel)

theorem n175: B 1091 67 3:=
  transportFast [44,37,2] n173 (by decide +kernel)

theorem n176: B 1126 102 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n177: B 1383 359 8:=
  certB (ls:=[(1382,7),(1379,7),(1286,4),(1314,4),(1091,4),(1126,5)]) (cs:=[(1383,327,8),(1351,323,7),(1379,353,7),(1351,326,7)]) (eY0 n171 (eY0 n172 (eY0 n173 (eY0 n174 (eY0 n175 (eY0 n176 eY1)))))) (eY0 n156 (eY0 n162 (eY0 n166 (eY0 n167 eY1)))) (by decide +kernel)

theorem n178: B 1903 879 10:=
  certB (ls:=[]) (cs:=[(1895,839,9),(1358,326,7),(1351,323,7),(1379,353,7),(1351,326,7),(1383,359,8)]) eY1 (eY0 n157 (eY0 n161 (eY0 n162 (eY0 n166 (eY0 n167 (eY0 n177 eY1)))))) (by decide +kernel)

theorem n179: B 1570 1026 3:=
  transportFast [58,52,11] n163 (by decide +kernel)

theorem n180: B 780 268 3:=
  transportFast [58,9] n173 (by decide +kernel)

theorem n181: B 1966 1422 9:=
  certB (ls:=[(1706,7),(942,8),(1570,4),(1838,8),(780,4)]) (cs:=[]) (eY0 n58 (eY0 n66 (eY0 n179 (eY0 n26 (eY0 n180 eY1))))) eY1 (by decide +kernel)

theorem n182: B 1967 1423 10:=
  certB (ls:=[]) (cs:=[(1966,1422,9)]) eY1 (eY0 n181 eY1) (by decide +kernel)

theorem n183: B 1546 1026 3:=
  transportFast [58,52,29,22,9] n163 (by decide +kernel)

theorem n184: B 650 130 3:=
  transportFast [58,44,29,22,9] n163 (by decide +kernel)

theorem n185: B 1962 1442 8:=
  certB (ls:=[(1706,7),(1546,4),(650,4)]) (cs:=[]) (eY0 n59 (eY0 n183 (eY0 n184 eY1))) eY1 (by decide +kernel)

theorem n186: B 1963 1443 9:=
  certB (ls:=[]) (cs:=[(1962,1442,8)]) eY1 (eY0 n185 eY1) (by decide +kernel)

theorem n187: B 910 394 7:=
  transportFast [58,44,38,15,9] n161 (by decide +kernel)

theorem n188: B 910 396 7:=
  transportFast [58,37,9] n161 (by decide +kernel)

theorem n189: B 1571 1058 3:=
  transportFast [52,46,29,23] n125 (by decide +kernel)

theorem n190: B 1547 1034 3:=
  transportFast [52,46] n125 (by decide +kernel)

def qY: Params:= ⟨27924104858,17184588314,10739516544,0x7ffffffff,0x20820,0x24924,8,axW 1194,[(651,4),(1571,4),(1547,4)].map laneOf,[].map cutOf⟩
def qEV: W:= ⟨0x680,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0x0,0x0,0x0⟩
def qEX: W:= ⟨0x680000,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x40,0x0,0x40⟩
def qEY: W:= ⟨0x680000000,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x1001,0x0,0x1001⟩
def qEZ: W:= ⟨0x80080082,0x1f0001f,0x25294a529,0x1600016,0x25364a536,0x1040,0x0,0x1040⟩
def qEW: W:= ⟨0x400400410,0x7fe007c00,0x84210842,0x77a007400,0x77a217442,0x1,0x0,0x1⟩
def qBC: St:= ⟨0,0x228a2,[qEV,qEX,qEY,qEZ,qEW]⟩
theorem qEU: qY.states = [qBC]:= by decide +kernel
def qEE := zgBase qY
def qEF := zgNext qY qAC 2 qEE
def qEG := zgNext qY qAC 3 qEF
def qEH := zgNext qY qAC 4 qEG
def qEI := zgNext qY qAC 5 qEH
def qCG := zgNext qY qAC 6 qEI
def qAN (s: St):= !qCG s.ls s.pz s.ws
theorem qEJ (ctx : CtxO qY) (s : St) (h : Psbl qY 7 s) : qAN s = false := zgInc qY qAC 7 qCG rfl ctx s h

def qBD := kidsL qY.m qY.sp qY.g 7 qBC
abbrev qAk := winc qAN qBD
theorem qEK : qAk 0 8 := by decide +kernel
theorem qEO : qAk 8 8 := by decide +kernel
theorem qEL : qAk 16 8 := by decide +kernel
theorem qEM : qAk 24 8 := by decide +kernel
theorem qEN: (qBD.drop 32).all qAN = true:= by decide +kernel
theorem qEP: qBD.all qAN = true:= (cFirst qEK (cNext qEO (cNext qEL (cNext qEM qEN))))

set_option maxRecDepth 100000 in
theorem n191: B 1707 1194 8:=
  certParts (ls:=[(651,4),(1571,4),(1547,4)]) (cs:=[]) (eY0 n125 (eY0 n189 (eY0 n190 eY1))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qY → ∀ s ∈ qY.states, ¬Psbl qY 8 s
    intro ctx
    rw [qEU]
    exact (eY0 (validKids qY 5 qBC qAN ctx (qEJ ctx) (by decide +kernel) qEP) eY1))

theorem n192: B 1546 1034 2:=
  transportFast [58,52,29,22,9] n170 (by decide +kernel)

theorem n193: B 650 138 2:=
  transportFast [58,44,29,22,9] n170 (by decide +kernel)

theorem n194: B 1578 1066 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n195: B 1570 1058 2:=
  transportFast [58,52,11] n170 (by decide +kernel)

theorem n196: B 1706 1194 6:=
  certB (ls:=[(1546,3),(650,3),(1578,4),(1570,3)]) (cs:=[]) (eY0 n192 (eY0 n193 (eY0 n194 (eY0 n195 eY1)))) eY1 (by decide +kernel)

theorem n197: B 1546 1034 3:=
  transportFast [58,52,15,9] n173 (by decide +kernel)

theorem n198: B 906 394 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

def qN: Params:= ⟨32220243840,17185743616,15034500224,0x7fffffffffffffff,0x20820820,0x248e5962,9,axW 1454,[(1706,7),(780,4),(1546,4),(1830,6),(906,5)].map laneOf,[(1966,1422,9),(1962,1442,8),(910,394,7),(910,396,7)].map cutOf⟩
def qEs: W:= ⟨0x780,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x40,0x0,0x40⟩
def qEu: W:= ⟨0x1e000,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x1001001,0x0,0x1001001⟩
def qEv: W:= ⟨0x780000,0xfffff800000000,0x810204081020408,0xefdfb800000000,0x8efdfb881020408,0x40000,0x0,0x40000⟩
def qEw: W:= ⟨0x780000000,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0x1001040,0x0,0x1001040⟩
def qEx: W:= ⟨0x80082080,0x3f8001fc000,0x1122448912244891,0x370001b8000,0x11224771123b8891,0x41040,0x0,0x41040⟩
def qEy: W:= ⟨0x100104100,0x1fc000000007f,0x2448912244891224,0x16c000000005b,0x24496d224489125b,0x1001,0x0,0x1001⟩
def qEt: W:= ⟨0x400410400,0x7ffe0007f0000000,0x204081020408102,0x7dfa0007d0000000,0x7dfa0817d0408102,0x1000040,0x0,0x1000040⟩
def qBE: St:= ⟨0,0x21861860,[qEs,qEu,qEv,qEw,qEx,qEy,qEt]⟩
theorem qEr: qN.states = [qBE]:= by decide +kernel
def qEa := zgBase qN
def qEb := zgNext qN qp 2 qEa
def qEc := zgNext qN qp 3 qEb
def qEd := zgNext qN qp 4 qEc
def qEe := zgNext qN qp 5 qEd
def qEf := zgNext qN qp 6 qEe
def qCH := zgNext qN qp 7 qEf
def qAO (s: St):= !qCH s.ls s.pz s.ws
theorem qEg (ctx : CtxO qN) (s : St) (h : Psbl qN 8 s) : qAO s = false := zgInc qN qp 8 qCH rfl ctx s h

def qBF := kidsL qN.m qN.sp qN.g 8 qBE
abbrev qAl := winc qAO qBF
theorem qEh : qAl 0 8 := by decide +kernel
theorem qEl : qAl 8 8 := by decide +kernel
theorem qEi : qAl 16 8 := by decide +kernel
theorem qEj : qAl 24 8 := by decide +kernel
theorem qEk: (qBF.drop 32).all qAO = true:= by decide +kernel
theorem qEm: qBF.all qAO = true:= (cFirst qEh (cNext qEl (cNext qEi (cNext qEj qEk))))

set_option maxRecDepth 100000 in
theorem n199: B 1966 1454 9:=
  certParts (ls:=[(1706,7),(780,4),(1546,4),(1830,6),(906,5)]) (cs:=[(1966,1422,9),(1962,1442,8),(910,394,7),(910,396,7)]) (eY0 n196 (eY0 n180 (eY0 n197 (eY0 n18 (eY0 n198 eY1))))) (eY0 n181 (eY0 n185 (eY0 n187 (eY0 n188 eY1)))) (by decide +kernel) (by decide +kernel) (by
    change CtxO qN → ∀ s ∈ qN.states, ¬Psbl qN 9 s
    intro ctx
    rw [qEr]
    exact (eY0 (validKids qN 6 qBE qAO ctx (qEg ctx) (by decide +kernel) qEm) eY1))

theorem n200: B 1511 1223 9:=
  transportFast [51,39,15,3] n181 (by decide +kernel)

theorem n201: B 1519 1231 10:=
  certB (ls:=[]) (cs:=[(1511,1223,9)]) eY1 (eY0 n200 eY1) (by decide +kernel)

theorem n202: B 462 198 7:=
  transportFast [58,51,45,8] n161 (by decide +kernel)

theorem n203: B 845 585 7:=
  transportFast [58,51,29,22,8] n166 (by decide +kernel)

theorem n204: B 455 197 7:=
  transportFast [58,51,45,37,15,8,3] n161 (by decide +kernel)

theorem n205: B 455 198 7:=
  transportFast [58,51,45,8,3] n161 (by decide +kernel)

theorem n206: B 1959 1699 9:=
  transportFast [51,15] n186 (by decide +kernel)

theorem n207: B 1511 1255 9:=
  transportFast [51,39,15,3] n199 (by decide +kernel)

theorem n208: B 2023 1767 10:=
  certB (ls:=[]) (cs:=[(1511,1223,9),(1959,1699,9),(455,197,7),(455,198,7),(1511,1255,9)]) eY1 (eY0 n200 (eY0 n206 (eY0 n204 (eY0 n205 (eY0 n207 eY1))))) (by decide +kernel)

theorem n209: B 487 327 7:=
  transportFast [45,39,9,3] n66 (by decide +kernel)

theorem n210: B 1251 1091 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n211: B 1446 1286 5:=
  transportFast [38,2] n210 (by decide +kernel)

theorem n212: B 1509 1349 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

def qO: Params:= ⟨24696157655,17179947350,7516210305,0x7fffffffffffffff,0x820820,0x8e38e1,9,axW 1351,[(487,8),(1251,6),(1446,6),(1509,6)].map laneOf,[].map cutOf⟩
def qFR: W:= ⟨0x17,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x1000,0x0,0x1000⟩
def qFS: W:= ⟨0x5c0,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0x40000,0x0,0x40000⟩
def qFU: W:= ⟨0x17000,0xfffff800000000,0x810204081020408,0xefdfb800000000,0x8efdfb881020408,0x40,0x0,0x40⟩
def qFV: W:= ⟨0x40001041,0x3f80fe00000,0x1122448912244891,0x3700dc00000,0x112247711dc44891,0x1000,0x0,0x1000⟩
def qFW: W:= ⟨0x100004104,0x7f0003f80,0x4891224489122448,0x370001b80,0x4891224379121bc8,0x40,0x0,0x40⟩
def qFT: W:= ⟨0x400010410,0x7ffe0000001fc000,0x408102040810204,0x7bf60000001ec000,0x7bf61020409ec204,0x1,0x0,0x1⟩
def qBG: St:= ⟨0,0x8a1860,[qFR,qFS,qFU,qFV,qFW,qFT]⟩
theorem qFQ: qO.states = [qBG]:= by decide +kernel
def qEz := zgBase qO
def qFA := zgNext qO qq 2 qEz
def qFB := zgNext qO qq 3 qFA
def qFC := zgNext qO qq 4 qFB
def qFD := zgNext qO qq 5 qFC
def qFE := zgNext qO qq 6 qFD
def qCI := zgNext qO qq 7 qFE
def qAP (s: St):= !qCI s.ls s.pz s.ws
theorem qFF (ctx : CtxO qO) (s : St) (h : Psbl qO 8 s) : qAP s = false := zgInc qO qq 8 qCI rfl ctx s h

def qBH := kidsL qO.m qO.sp qO.g 8 qBG
abbrev qAm := winc qAP qBH
theorem qFG : qAm 0 8 := by decide +kernel
theorem qFK : qAm 8 8 := by decide +kernel
theorem qFH : qAm 16 8 := by decide +kernel
theorem qFI : qAm 24 8 := by decide +kernel
theorem qFJ: (qBH.drop 32).all qAP = true:= by decide +kernel
theorem qFL: qBH.all qAP = true:= (cFirst qFG (cNext qFK (cNext qFH (cNext qFI qFJ))))

set_option maxRecDepth 100000 in
theorem n213: B 1511 1351 9:=
  certParts (ls:=[(487,8),(1251,6),(1446,6),(1509,6)]) (cs:=[]) (eY0 n209 (eY0 n210 (eY0 n211 (eY0 n212 eY1)))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qO → ∀ s ∈ qO.states, ¬Psbl qO 9 s
    intro ctx
    rw [qFQ]
    exact (eY0 (validKids qO 6 qBG qAP ctx (qFF ctx) (by decide +kernel) qFL) eY1))

theorem n214: B 1519 1359 10:=
  certB (ls:=[]) (cs:=[(1511,1351,9)]) eY1 (eY0 n213 eY1) (by decide +kernel)

theorem n215: B 462 326 7:=
  transportFast [58,45] n161 (by decide +kernel)

theorem n216: B 455 323 7:=
  transportFast [58,45,38,15,3] n161 (by decide +kernel)

theorem n217: B 715 585 7:=
  transportFast [58,51,44,29,22] n166 (by decide +kernel)

theorem n218: B 455 326 7:=
  transportFast [58,45,3] n161 (by decide +kernel)

theorem n219: B 715 587 6:=
  transportFast [58,51,44,39,29,22,2] n171 (by decide +kernel)

theorem n220: B 195 67 3:=
  transportFast [58,45,38,2] n173 (by decide +kernel)

theorem n221: B 458 330 4:=
  transportFast [45,39,9] n198 (by decide +kernel)

theorem n222: B 650 522 3:=
  transportFast [58,51,44,15] n173 (by decide +kernel)

theorem n223: B 454 326 4:=
  transportFast [51,44,39,15,8] n198 (by decide +kernel)

theorem n224: B 903 775 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

def qP: Params:= ⟨3994575,1618766,2375809,0x7fffffffffffff,0x820820820,0x8e4964962,9,axW 847,[(715,7),(195,4),(458,5),(650,4),(454,5),(903,6)].map laneOf,[(462,326,7),(455,323,7),(715,585,7),(455,326,7)].map cutOf⟩
def qFp: W:= ⟨0xf,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0x1041000,0x0,0x1041000⟩
def qFq: W:= ⟨0x3c0,0x3fff8000,0x8421084210842,0x3bde8000,0x84210bbde8842,0x0,0x0,0x0⟩
def qFr: W:= ⟨0xf000,0x1fffc0000000,0x10842108421084,0x1bdec0000000,0x109bdec8421084,0x41041,0x0,0x41041⟩
def qFs: W:= ⟨0x3c0000,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0x41000040,0x0,0x41000040⟩
def qFt: W:= ⟨0x41041,0x7c00f8000,0x25294a5294a529,0x5800b0000,0x25294d929b2529,0x40040000,0x0,0x40040000⟩
def qFu: W:= ⟨0x104104,0x7c000001f003e0,0x10842108421084,0x6c000001b00360,0x6c842109b21364,0x40041,0x0,0x40041⟩
def qFv: W:= ⟨0x208208,0x1f003e007c00,0x42108421084210,0xf001e003c00,0x420f841f083e10,0x1001040,0x0,0x1001040⟩
def qBI: St:= ⟨0,0x861861860,[qFp,qFq,qFr,qFs,qFt,qFu,qFv]⟩
theorem qFo: qP.states = [qBI]:= by decide +kernel
def qFX := zgBase qP
def qFY := zgNext qP qr 2 qFX
def qFZ := zgNext qP qr 3 qFY
def qFa := zgNext qP qr 4 qFZ
def qFb := zgNext qP qr 5 qFa
def qFc := zgNext qP qr 6 qFb
def qCJ := zgNext qP qr 7 qFc
def qAQ (s: St):= !qCJ s.ls s.pz s.ws
theorem qFd (ctx : CtxO qP) (s : St) (h : Psbl qP 8 s) : qAQ s = false := zgInc qP qr 8 qCJ rfl ctx s h

def qBJ := kidsL qP.m qP.sp qP.g 8 qBI
abbrev qAn := winc qAQ qBJ
theorem qFe : qAn 0 8 := by decide +kernel
theorem qFi : qAn 8 8 := by decide +kernel
theorem qFf : qAn 16 8 := by decide +kernel
theorem qFg : qAn 24 8 := by decide +kernel
theorem qFh: (qBJ.drop 32).all qAQ = true:= by decide +kernel
theorem qFj: qBJ.all qAQ = true:= (cFirst qFe (cNext qFi (cNext qFf (cNext qFg qFh))))

set_option maxRecDepth 100000 in
theorem n225: B 975 847 9:=
  certParts (ls:=[(715,7),(195,4),(458,5),(650,4),(454,5),(903,6)]) (cs:=[(462,326,7),(455,323,7),(715,585,7),(455,326,7)]) (eY0 n219 (eY0 n220 (eY0 n221 (eY0 n222 (eY0 n223 (eY0 n224 eY1)))))) (eY0 n215 (eY0 n216 (eY0 n217 (eY0 n218 eY1)))) (by decide +kernel) (by decide +kernel) (by
    change CtxO qP → ∀ s ∈ qP.states, ¬Psbl qP 9 s
    intro ctx
    rw [qFo]
    exact (eY0 (validKids qP 6 qBI qAQ ctx (qFd ctx) (by decide +kernel) qFj) eY1))

theorem n226: B 1511 1415 9:=
  transportFast [39,3] n181 (by decide +kernel)

theorem n227: B 1519 1423 10:=
  certB (ls:=[]) (cs:=[(1511,1415,9)]) eY1 (eY0 n226 eY1) (by decide +kernel)

theorem n228: B 1514 1442 8:=
  transportFast [39] n185 (by decide +kernel)

theorem n229: B 1518 1446 9:=
  certB (ls:=[]) (cs:=[(1514,1442,8)]) eY1 (eY0 n228 eY1) (by decide +kernel)

theorem n230: B 455 387 7:=
  transportFast [58,51,45,38,15,9,3] n161 (by decide +kernel)

theorem n231: B 455 389 7:=
  transportFast [58,45,37,9,3] n161 (by decide +kernel)

theorem n232: B 1511 1446 9:=
  transportFast [3] n229 (by decide +kernel)

theorem n233: B 2023 1959 10:=
  transportFast [38,2] n208 (by decide +kernel)

theorem n234: B 1446 1414 5:=
  transportFast [38,2] n104 (by decide +kernel)

theorem n235: B 1126 1094 4:=
  transportFast [65,59,22,10,1,72] n198 (by decide +kernel)

theorem n236: B 487 455 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

def qQ: Params:= ⟨24696157655,17179947350,7516210305,0x7fffffffffffffff,0x20820820,0x229238e1,9,axW 1479,[(1383,8),(1251,6),(1446,6),(1126,5),(487,7)].map laneOf,[(1383,327,8),(1511,1223,9),(1511,1351,9),(1511,1415,9)].map cutOf⟩
def qGQ: W:= ⟨0x17,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x41000,0x0,0x41000⟩
def qGR: W:= ⟨0x5c0,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0x0,0x0,0x0⟩
def qGT: W:= ⟨0x17000,0xfffff800000000,0x810204081020408,0xefdfb800000000,0x8efdfb881020408,0x40,0x0,0x40⟩
def qGU: W:= ⟨0x40001041,0x3f80fe00000,0x1122448912244891,0x3700dc00000,0x112247711dc44891,0x1000,0x0,0x1000⟩
def qGV: W:= ⟨0x80002082,0x1fc000000007f,0x2244891224489122,0x174000000005d,0x224575122448915d,0x40001,0x0,0x40001⟩
def qGW: W:= ⟨0x100004104,0x7f0003f80,0x4891224489122448,0x370001b80,0x4891224379121bc8,0x40040,0x0,0x40040⟩
def qGS: W:= ⟨0x400010410,0x7ffe0000001fc000,0x408102040810204,0x7bf60000001ec000,0x7bf61020409ec204,0x1000000,0x0,0x1000000⟩
def qBK: St:= ⟨0,0x21861860,[qGQ,qGR,qGT,qGU,qGV,qGW,qGS]⟩
theorem qGP: qQ.states = [qBK]:= by decide +kernel
def qFw := zgBase qQ
def qFx := zgNext qQ qt 2 qFw
def qFy := zgNext qQ qt 3 qFx
def qFz := zgNext qQ qt 4 qFy
def qGA := zgNext qQ qt 5 qFz
def qGB := zgNext qQ qt 6 qGA
def qCK := zgNext qQ qt 7 qGB
def qAR (s: St):= !qCK s.ls s.pz s.ws
theorem qGC (ctx : CtxO qQ) (s : St) (h : Psbl qQ 8 s) : qAR s = false := zgInc qQ qt 8 qCK rfl ctx s h

def qBL := kidsL qQ.m qQ.sp qQ.g 8 qBK
abbrev qAD := winc qAR qBL
theorem qGD : qAD 0 8 := by decide +kernel
theorem qGJ : qAD 8 8 := by decide +kernel
theorem qGE : qAD 16 8 := by decide +kernel
theorem qGF : qAD 24 8 := by decide +kernel
theorem qGG : qAD 32 8 := by decide +kernel
theorem qGH : qAD 40 8 := by decide +kernel
theorem qGI: (qBL.drop 48).all qAR = true:= by decide +kernel
theorem qGK: qBL.all qAR = true:= (cFirst qGD (cNext qGJ (cNext qGE (cNext qGF (cNext qGG (cNext qGH qGI))))))

set_option maxRecDepth 100000 in
theorem n237: B 1511 1479 9:=
  certParts (ls:=[(1383,8),(1251,6),(1446,6),(1126,5),(487,7)]) (cs:=[(1383,327,8),(1511,1223,9),(1511,1351,9),(1511,1415,9)]) (eY0 n79 (eY0 n104 (eY0 n234 (eY0 n235 (eY0 n236 eY1))))) (eY0 n156 (eY0 n200 (eY0 n213 (eY0 n226 eY1)))) (by decide +kernel) (by decide +kernel) (by
    change CtxO qQ → ∀ s ∈ qQ.states, ¬Psbl qQ 9 s
    intro ctx
    rw [qGP]
    exact (eY0 (validKids qQ 6 qBK qAR ctx (qGC ctx) (by decide +kernel) qGK) eY1))

theorem n238: B 1519 1487 10:=
  certB (ls:=[]) (cs:=[(1383,327,8),(1511,1223,9),(1511,1351,9),(1511,1415,9),(1511,1479,9)]) eY1 (eY0 n156 (eY0 n200 (eY0 n213 (eY0 n226 (eY0 n237 eY1))))) (by decide +kernel)

theorem n239: B 1806 774 7:=
  transportFast [45,39] n161 (by decide +kernel)

theorem n240: B 910 646 7:=
  transportFast [58,51,45,39,8] n161 (by decide +kernel)

theorem n241: B 910 774 7:=
  transportFast [58,45,39] n161 (by decide +kernel)

theorem n242: B 1806 1798 5:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n243: B 910 902 5:=
  transportFast [46] n242 (by decide +kernel)

theorem n244: B 780 772 2:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

def qR: Params:= ⟨32220243840,17185743616,15034500224,0x7fffffffffffffff,0x20820820,0x268e38e3,9,axW 1958,[(1834,6),(1806,6),(910,6),(1706,6),(780,3)].map laneOf,[(1806,774,7),(1962,1442,8),(910,646,7),(910,774,7)].map cutOf⟩
def qGr: W:= ⟨0x780,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x1000000,0x0,0x1000000⟩
def qGt: W:= ⟨0x1e000,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x40001,0x0,0x40001⟩
def qGu: W:= ⟨0x780000000,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0x1001040,0x0,0x1001040⟩
def qGv: W:= ⟨0x80082080,0x3f8001fc000,0x1122448912244891,0x370001b8000,0x11224771123b8891,0x1000041,0x0,0x1000041⟩
def qGw: W:= ⟨0x100104100,0x1fc000000007f,0x2448912244891224,0x16c000000005b,0x24496d224489125b,0x40000,0x0,0x40000⟩
def qGx: W:= ⟨0x200208200,0xfe03f80,0x4891224489122448,0x6e01b80,0x4891224486f21bc8,0x0,0x0,0x0⟩
def qGs: W:= ⟨0x400410400,0x7ffe0007f0000000,0x204081020408102,0x7dfa0007d0000000,0x7dfa0817d0408102,0x1001000,0x0,0x1001000⟩
def qBM: St:= ⟨0,0x22861861,[qGr,qGt,qGu,qGv,qGw,qGx,qGs]⟩
theorem qGq: qR.states = [qBM]:= by decide +kernel
def qGX := zgBase qR
def qGY := zgNext qR qu 2 qGX
def qGZ := zgNext qR qu 3 qGY
def qGa := zgNext qR qu 4 qGZ
def qGb := zgNext qR qu 5 qGa
def qGc := zgNext qR qu 6 qGb
def qCL := zgNext qR qu 7 qGc
def qAS (s: St):= !qCL s.ls s.pz s.ws
theorem qGd (ctx : CtxO qR) (s : St) (h : Psbl qR 8 s) : qAS s = false := zgInc qR qu 8 qCL rfl ctx s h

def qBN := kidsL qR.m qR.sp qR.g 8 qBM
abbrev qAE := winc qAS qBN
theorem qGe : qAE 0 8 := by decide +kernel
theorem qGk : qAE 8 8 := by decide +kernel
theorem qGf : qAE 16 8 := by decide +kernel
theorem qGg : qAE 24 8 := by decide +kernel
theorem qGh : qAE 32 8 := by decide +kernel
theorem qGi : qAE 40 8 := by decide +kernel
theorem qGj: (qBN.drop 48).all qAS = true:= by decide +kernel
theorem qGl: qBN.all qAS = true:= (cFirst qGe (cNext qGk (cNext qGf (cNext qGg (cNext qGh (cNext qGi qGj))))))

set_option maxRecDepth 100000 in
theorem n245: B 1966 1958 9:=
  certParts (ls:=[(1834,6),(1806,6),(910,6),(1706,6),(780,3)]) (cs:=[(1806,774,7),(1962,1442,8),(910,646,7),(910,774,7)]) (eY0 n115 (eY0 n242 (eY0 n243 (eY0 n112 (eY0 n244 eY1))))) (eY0 n239 (eY0 n185 (eY0 n240 (eY0 n241 eY1)))) (by decide +kernel) (by decide +kernel) (by
    change CtxO qR → ∀ s ∈ qR.states, ¬Psbl qR 9 s
    intro ctx
    rw [qGq]
    exact (eY0 (validKids qR 6 qBM qAS ctx (qGd ctx) (by decide +kernel) qGl) eY1))

theorem n246: B 1967 1959 10:=
  certB (ls:=[]) (cs:=[(1806,774,7),(1963,1443,9),(910,646,7),(910,774,7),(1966,1958,9)]) eY1 (eY0 n239 (eY0 n186 (eY0 n240 (eY0 n241 (eY0 n245 eY1))))) (by decide +kernel)

theorem n247: B 1511 1251 9:=
  transportFast [38,15,3] n229 (by decide +kernel)

theorem n248: B 1511 1507 9:=
  transportFast [51,39,15,3] n245 (by decide +kernel)

theorem n249: B 1519 1515 10:=
  certB (ls:=[]) (cs:=[(1351,323,7),(1511,1251,9),(455,323,7),(455,387,7),(1511,1507,9)]) eY1 (eY0 n162 (eY0 n247 (eY0 n216 (eY0 n230 (eY0 n248 eY1))))) (by decide +kernel)

theorem n250: B 1806 1292 7:=
  transportFast [58,46,40,9] n161 (by decide +kernel)

theorem n251: B 1351 1093 7:=
  transportFast [52,40,15,8,3] n161 (by decide +kernel)

theorem n252: B 1351 1285 7:=
  transportFast [40,9,3] n161 (by decide +kernel)

theorem n253: B 1378 1376 3:=
  transportFast [65,53,44,29,16,10,1,72] n169 (by decide +kernel)

theorem n254: B 1314 1312 2:=
  transportFast [58,29,23,17,8] n244 (by decide +kernel)

theorem n255: B 1286 1284 2:=
  transportFast [58,9] n244 (by decide +kernel)

theorem n256: B 1122 1120 2:=
  transportFast [58,44,37,29,23,17,8] n244 (by decide +kernel)

theorem n257: B 1382 1380 6:=
  certB (ls:=[(1378,4),(1314,3),(1286,3),(1122,3)]) (cs:=[]) (eY0 n253 (eY0 n254 (eY0 n255 (eY0 n256 eY1)))) eY1 (by decide +kernel)

theorem n258: B 1379 1377 6:=
  transportFast [38,2] n257 (by decide +kernel)

theorem n259: B 1287 1285 4:=
  transportFast [51,44,39,22,8,72] n198 (by decide +kernel)

theorem n260: B 1126 1124 4:=
  transportFast [65,59,47,22,1,72] n198 (by decide +kernel)

theorem n261: B 1314 1312 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n262: B 1091 1089 3:=
  transportFast [44,37,29,22,15,2] n261 (by decide +kernel)

theorem n263: B 1383 1381 8:=
  certB (ls:=[(1382,7),(1379,7),(1287,5),(1126,5),(1314,4),(1091,4)]) (cs:=[(1379,353,7),(1351,1093,7),(1351,1285,7)]) (eY0 n257 (eY0 n258 (eY0 n259 (eY0 n260 (eY0 n261 (eY0 n262 eY1)))))) (eY0 n166 (eY0 n251 (eY0 n252 eY1))) (by decide +kernel)

theorem n264: B 1903 1901 10:=
  certB (ls:=[]) (cs:=[(1379,353,7),(1806,1292,7),(1351,1093,7),(1351,1285,7),(1383,1381,8)]) eY1 (eY0 n166 (eY0 n250 (eY0 n251 (eY0 n252 (eY0 n263 eY1))))) (by decide +kernel)

theorem n265: B 1511 1510 9:=
  transportFast [39,3] n245 (by decide +kernel)

def qH: Params:= ⟨33294251999,17185747806,16108504193,((((0x3fffffff <<< 60) ||| 0xfffffffffffffff) <<< 60) ||| 0xfffffffffffffff),0x820820820820,0x9259618a28a2,11,axW 2031,[(1895,9),(1966,9),(1771,9),(1511,9),(1775,10),(910,6),(1358,6),(877,7)].map laneOf,[(1895,839,9),(1358,326,7),(1351,323,7),(1379,353,7),(1351,326,7),(1903,879,10),(1967,1423,10),(1963,1443,9),(910,394,7),(910,396,7),(1707,1194,8),(1966,1454,9),(1519,1231,10),(462,198,7),(845,585,7),(455,197,7),(455,198,7),(2023,1767,10),(1519,1359,10),(462,326,7),(455,323,7),(715,585,7),(455,326,7),(975,847,9),(1519,1423,10),(1518,1446,9),(455,387,7),(455,389,7),(1511,1446,9),(2023,1959,10),(1519,1487,10),(1967,1959,10),(1519,1515,10),(1903,1901,10),(1511,1510,9)].map cutOf⟩
def qHU: W:= ⟨0x1f,0xffffffffff,((((0x100401 <<< 60) ||| 0x4010040100401) <<< 60) ||| 0x4010040100401),0xffbfeffbfe,((((0x100401 <<< 60) ||| 0x4010040100401) <<< 60) ||| 0x401ffbfeffbfe),0x1040000040,0x0,0x1040000040⟩
def qHV: W:= ⟨0x7c0,((0x3ff <<< 60) ||| 0xfffff0000000000),((((0x601806 <<< 60) ||| 0x18060180601806) <<< 60) ||| 0x18060180601806),((0x3f9 <<< 60) ||| 0xfe7f90000000000),((((0x601806 <<< 60) ||| 0x18060180601bf9) <<< 60) ||| 0xfe7f90180601806),0x40000000000,0x0,0x40000000000⟩
def qHX: W:= ⟨0x1f000,((0x3fffffffffc00 <<< 60) ||| 0x0),((((0x802008 <<< 60) ||| 0x20080200802008) <<< 60) ||| 0x20080200802008),((0x3f7fdff7fdc00 <<< 60) ||| 0x0),((((0x802008 <<< 60) ||| 0x23f7fdff7fdc08) <<< 60) ||| 0x20080200802008),0x1000,0x0,0x1000⟩
def qHY: W:= ⟨0x7c0000,((((0xfffff <<< 60) ||| 0xffc000000000000) <<< 60) ||| 0x0),((((0x300c030 <<< 60) ||| 0xc0300c0300c030) <<< 60) ||| 0xc0300c0300c030),((((0xf3fcf <<< 60) ||| 0xf3c000000000000) <<< 60) ||| 0x0),((((0x30f3fcf <<< 60) ||| 0xf3c300c0300c030) <<< 60) ||| 0xc0300c0300c030),0x40001,0x0,0x40001⟩
def qHZ: W:= ⟨0x7c0000000,((((0x3ff00000 <<< 60) ||| 0x0) <<< 60) ||| 0x0),((((0x3c0f03c0 <<< 60) ||| 0xf03c0f03c0f03c0) <<< 60) ||| 0xf03c0f03c0f03c0),((((0x3f00000 <<< 60) ||| 0x0) <<< 60) ||| 0x0),((((0x3ff03c0 <<< 60) ||| 0xf03c0f03c0f03c0) <<< 60) ||| 0xf03c0f03c0f03c0),0x1040000000,0x0,0x1040000000⟩
def qHa: W:= ⟨0x40041041,((0xffc00 <<< 60) ||| 0x3ff0000000000),((((0x5114451 <<< 60) ||| 0x144511445114451) <<< 60) ||| 0x144511445114451),((0xeb800 <<< 60) ||| 0x3ae0000000000),((((0x5114451 <<< 60) ||| 0x1445114451eb851) <<< 60) ||| 0x147ae1445114451),0x40000040,0x0,0x40000040⟩
def qHb: W:= ⟨0x80082082,((0xffc00003ff00000 <<< 60) ||| 0x3ff),((((0x8220882 <<< 60) ||| 0x208822088220882) <<< 60) ||| 0x208822088220882),((0xdf4000037d00000 <<< 60) ||| 0x37d),((((0x8220882 <<< 60) ||| 0xdf48220b7d20882) <<< 60) ||| 0x208822088220b7d),0x41000000001,0x0,0x41000000001⟩
def qHc: W:= ⟨0x100104104,((((0x3ff <<< 60) ||| 0x0) <<< 60) ||| 0xffc0000000ffc00),((((0x10842108 <<< 60) ||| 0x421084210842108) <<< 60) ||| 0x421084210842108),((((0x2f7 <<< 60) ||| 0x0) <<< 60) ||| 0xbdc0000000bdc00),((((0x108422f7 <<< 60) ||| 0x421084210842108) <<< 60) ||| 0xbdd0842108bdd08),0x1001000,0x0,0x1001000⟩
def qHd: W:= ⟨0x200208208,((0xffc00003ff <<< 60) ||| 0x3ff00000),((((0x22088220 <<< 60) ||| 0x882208822088220) <<< 60) ||| 0x882208822088220),((0x77c00001df <<< 60) ||| 0x1df00000),((((0x22088220 <<< 60) ||| 0x8822077e20881df) <<< 60) ||| 0x88220881df88220),0x1000040000,0x0,0x1000040000⟩
def qHW: W:= ⟨0x400410410,((((0x3ffffc00 <<< 60) ||| 0x3ff0000000000) <<< 60) ||| 0xffc0000000),((((0x401004 <<< 60) ||| 0x10040100401004) <<< 60) ||| 0x10040100401004),((((0x3fbfec00 <<< 60) ||| 0x3fb0000000000) <<< 60) ||| 0xfec0000000),((((0x3fbfec04 <<< 60) ||| 0x13fb0100401004) <<< 60) ||| 0x1004fec0401004),0x40040000000,0x0,0x40040000000⟩
def qBO: St:= ⟨0,0x861860820820,[qHU,qHV,qHX,qHY,qHZ,qHa,qHb,qHc,qHd,qHW]⟩
theorem qHT: qH.states = [qBO]:= by decide +kernel
def qGy := zgBase qH
def qGz := zgNext qH qd 2 qGy
def qHA := zgNext qH qd 3 qGz
def qHB := zgNext qH qd 4 qHA
def qHC := zgNext qH qd 5 qHB
def qHD := zgNext qH qd 6 qHC
def qHE := zgNext qH qd 7 qHD
def qHF := zgNext qH qd 8 qHE
def qCM := zgNext qH qd 9 qHF
def qAT (s: St):= !qCM s.ls s.pz s.ws
theorem qHG (ctx : CtxO qH) (s : St) (h : Psbl qH 10 s) : qAT s = false := zgInc qH qd 10 qCM rfl ctx s h

def qBP := kidsL qH.m qH.sp qH.g 10 qBO
abbrev qAF := winc qAT qBP
theorem qHH : qAF 0 8 := by decide +kernel
theorem qHN : qAF 8 8 := by decide +kernel
theorem qHI : qAF 16 8 := by decide +kernel
theorem qHJ : qAF 24 8 := by decide +kernel
theorem qHK : qAF 32 8 := by decide +kernel
theorem qHL : qAF 40 8 := by decide +kernel
theorem qHM: (qBP.drop 48).all qAT = true:= by decide +kernel
theorem qHO: qBP.all qAT = true:= (cFirst qHH (cNext qHN (cNext qHI (cNext qHJ (cNext qHK (cNext qHL qHM))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n266: B 2031 2031 11:=
  certParts (ls:=[(1895,9),(1966,9),(1771,9),(1511,9),(1775,10),(910,6),(1358,6),(877,7)]) (cs:=[(1895,839,9),(1358,326,7),(1351,323,7),(1379,353,7),(1351,326,7),(1903,879,10),(1967,1423,10),(1963,1443,9),(910,394,7),(910,396,7),(1707,1194,8),(1966,1454,9),(1519,1231,10),(462,198,7),(845,585,7),(455,197,7),(455,198,7),(2023,1767,10),(1519,1359,10),(462,326,7),(455,323,7),(715,585,7),(455,326,7),(975,847,9),(1519,1423,10),(1518,1446,9),(455,387,7),(455,389,7),(1511,1446,9),(2023,1959,10),(1519,1487,10),(1967,1959,10),(1519,1515,10),(1903,1901,10),(1511,1510,9)]) (eY0 n44 (eY0 n81 (eY0 n123 (eY0 n124 (eY0 n147 (eY0 n48 (eY0 n148 (eY0 n149 eY1)))))))) (eY0 n157 (eY0 n161 (eY0 n162 (eY0 n166 (eY0 n167 (eY0 n178 (eY0 n182 (eY0 n186 (eY0 n187 (eY0 n188 (eY0 n191 (eY0 n199 (eY0 n201 (eY0 n202 (eY0 n203 (eY0 n204 (eY0 n205 (eY0 n208 (eY0 n214 (eY0 n215 (eY0 n216 (eY0 n217 (eY0 n218 (eY0 n225 (eY0 n227 (eY0 n229 (eY0 n230 (eY0 n231 (eY0 n232 (eY0 n233 (eY0 n238 (eY0 n246 (eY0 n249 (eY0 n264 (eY0 n265 eY1))))))))))))))))))))))))))))))))))) (by decide +kernel) (by decide +kernel) (by
    change CtxO qH → ∀ s ∈ qH.states, ¬Psbl qH 11 s
    intro ctx
    rw [qHT]
    exact (eY0 (validKids qH 8 qBO qAT ctx (qHG ctx) (by decide +kernel) qHO) eY1))

theorem n267: B 3430 1350 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n268: B 3879 1799 7:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n269: B 3683 1603 6:=
  transportFast [51,39,2] n267 (by decide +kernel)

theorem n270: B 2661 581 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n271: B 3943 1863 9:=
  certB (ls:=[(3430,7),(3879,8),(3683,7),(2661,4)]) (cs:=[]) (eY0 n267 (eY0 n268 (eY0 n269 (eY0 n270 eY1)))) eY1 (by decide +kernel)

theorem n272: B 3427 1347 6:=
  transportFast [38,2] n267 (by decide +kernel)

theorem n273: B 3882 1802 6:=
  transportFast [51,44,38,15] n267 (by decide +kernel)

theorem n274: B 2857 777 3:=
  transportFast [51,45,39,15,3] n270 (by decide +kernel)

theorem n275: B 3947 1867 9:=
  certB (ls:=[(3427,7),(3882,7),(3683,7),(2857,4)]) (cs:=[]) (eY0 n272 (eY0 n273 (eY0 n269 (eY0 n274 eY1)))) eY1 (by decide +kernel)

theorem n276: B 1314 1282 3:=
  transportFast [52,11] n261 (by decide +kernel)

theorem n277: B 3886 1806 7:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n278: B 877 845 6:=
  transportFast [44,8] n86 (by decide +kernel)

def qI: Params:= ⟨65514495869,17185215324,48329280545,((((0xfffffffff <<< 60) ||| 0xfffffffffffffff) <<< 60) ||| 0xfffffffffffffff),0x20820820820,0x248e7924861,11,axW 1871,[(3943,10),(3947,10),(3430,7),(3683,7),(1314,4),(3886,8),(877,7)].map laneOf,[].map cutOf⟩
def qIL: W:= ⟨0x3d,0x7fffffffff,((((0x1800c00 <<< 60) ||| 0x6003001800c0060) <<< 60) ||| 0x3001800c006003),0x7ff3ff9ffc,((((0x1800c00 <<< 60) ||| 0x6003001800c0060) <<< 60) ||| 0x3001fff3ff9ffc),0x41001000,0x0,0x41001000⟩
def qIM: W:= ⟨0xf40,((0x3ffff <<< 60) ||| 0xfffff8000000000),((((0x6003001 <<< 60) ||| 0x800c00600300180) <<< 60) ||| 0xc006003001800c),((0x3fe7f <<< 60) ||| 0xf3ff98000000000),((((0x6003001 <<< 60) ||| 0x800c0060033fe7f) <<< 60) ||| 0xf3ff9803001800c),0x1000000000,0x0,0x1000000000⟩
def qIO: W:= ⟨0x3d000,((0x1fffffffffc0000 <<< 60) ||| 0x0),((((0x1800c006 <<< 60) ||| 0x3001800c00600) <<< 60) ||| 0x3001800c0060030),((0x1fcffe7ff3c0000 <<< 60) ||| 0x0),((((0x1800c006 <<< 60) ||| 0x1fcffe7ff3c0600) <<< 60) ||| 0x3001800c0060030),0x1040040,0x0,0x1040040⟩
def qIP: W:= ⟨0xf40000,((((0x7fffff <<< 60) ||| 0xe00000000000000) <<< 60) ||| 0x0),((((0xe0070038 <<< 60) ||| 0x1c00e007003801) <<< 60) ||| 0xc00e007003801c0),((((0x78ffc7 <<< 60) ||| 0xe00000000000000) <<< 60) ||| 0x0),((((0xe078ffc7 <<< 60) ||| 0xe1c00e007003801) <<< 60) ||| 0xc00e007003801c0),0x1041001,0x0,0x1041001⟩
def qIQ: W:= ⟨0x40041041,((0x7ffc0000 <<< 60) ||| 0xfff8000000000),((((0x120890448 <<< 60) ||| 0x224112089044822) <<< 60) ||| 0x411208904482241),((0x76f80000 <<< 60) ||| 0xedf0000000000),((((0x120890448 <<< 60) ||| 0x2241120f6f84822) <<< 60) ||| 0x41edf0904482241),0x41000000,0x0,0x41000000⟩
def qIR: W:= ⟨0x100104104,((((0x3ff <<< 60) ||| 0xe0000000000001f) <<< 60) ||| 0xff0000000001fff),((((0x208104082 <<< 60) ||| 0x41020810408204) <<< 60) ||| 0x102081040820410),((((0x37d <<< 60) ||| 0xe0000000000001b) <<< 60) ||| 0xef0000000001bef),((((0x20810437d <<< 60) ||| 0xe4102081040821b) <<< 60) ||| 0xef2081040821bef),0x40000,0x0,0x40000⟩
def qIS: W:= ⟨0x200208208,((0xfff8003ffe0 <<< 60) ||| 0x3ffe000),((((0x440220110 <<< 60) ||| 0x88044022011008) <<< 60) ||| 0x804402201100880),((0xbbf8002efe0 <<< 60) ||| 0x2efe000),((((0x440220110 <<< 60) ||| 0x880bbfa202efe8) <<< 60) ||| 0x804402202efe880),0x1001000,0x0,0x1001000⟩
def qIN: W:= ⟨0x400410410,((((0xffffffc00 <<< 60) ||| 0x1fff00000000000) <<< 60) ||| 0x7ffc000000),((((0x2001000 <<< 60) ||| 0x800400200100080) <<< 60) ||| 0x40020010008004),((((0xffdffec00 <<< 60) ||| 0x1ffb00000000000) <<< 60) ||| 0x7fec000000),((((0xffdffec00 <<< 60) ||| 0x9ffb00200100080) <<< 60) ||| 0x40027fec008004),0x1000000000,0x0,0x1000000000⟩
def qBQ: St:= ⟨0,0x22862861820,[qIL,qIM,qIO,qIP,qIQ,qIR,qIS,qIN]⟩
theorem qIK: qI.states = [qBQ]:= by decide +kernel
def qHe := zgBase qI
def qHf := zgNext qI qe 2 qHe
def qHg := zgNext qI qe 3 qHf
def qHh := zgNext qI qe 4 qHg
def qHi := zgNext qI qe 5 qHh
def qHj := zgNext qI qe 6 qHi
def qHk := zgNext qI qe 7 qHj
def qHl := zgNext qI qe 8 qHk
def qCN := zgNext qI qe 9 qHl
def qAU (s: St):= !qCN s.ls s.pz s.ws
theorem qHm (ctx : CtxO qI) (s : St) (h : Psbl qI 10 s) : qAU s = false := zgInc qI qe 10 qCN rfl ctx s h

def qBR := kidsL qI.m qI.sp qI.g 10 qBQ
abbrev qZ := winc qAU qBR
theorem qHn : qZ 0 3 := by decide +kernel
theorem qHu : qZ 3 3 := by decide +kernel
theorem qID : qZ 6 3 := by decide +kernel
theorem qIE : qZ 9 3 := by decide +kernel
theorem qHo : qZ 12 3 := by decide +kernel
theorem qHp : qZ 15 3 := by decide +kernel
theorem qHq : qZ 18 3 := by decide +kernel
theorem qHr : qZ 21 3 := by decide +kernel
theorem qHs : qZ 24 3 := by decide +kernel
theorem qHt : qZ 27 3 := by decide +kernel
theorem qHv : qZ 30 3 := by decide +kernel
theorem qHw : qZ 33 3 := by decide +kernel
theorem qHx : qZ 36 3 := by decide +kernel
theorem qHy : qZ 39 3 := by decide +kernel
theorem qHz : qZ 42 3 := by decide +kernel
theorem qIA : qZ 45 3 := by decide +kernel
theorem qIB : qZ 48 3 := by decide +kernel
theorem qIC: (qBR.drop 51).all qAU = true:= by decide +kernel
theorem qIF: qBR.all qAU = true:= (cFirst qHn (cNext qHu (cNext qID (cNext qIE (cNext qHo (cNext qHp (cNext qHq (cNext qHr (cNext qHs (cNext qHt (cNext qHv (cNext qHw (cNext qHx (cNext qHy (cNext qHz (cNext qIA (cNext qIB qIC)))))))))))))))))

set_option maxRecDepth 100000 in
theorem n279: B 3951 1871 11:=
  certParts (ls:=[(3943,10),(3947,10),(3430,7),(3683,7),(1314,4),(3886,8),(877,7)]) (cs:=[]) (eY0 n271 (eY0 n275 (eY0 n267 (eY0 n269 (eY0 n276 (eY0 n277 (eY0 n278 eY1))))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qI → ∀ s ∈ qI.states, ¬Psbl qI 11 s
    intro ctx
    rw [qIK]
    exact (eY0 (validKids qI 8 qBQ qAU ctx (qHm ctx) (by decide +kernel) qIF) eY1))

theorem n280: B 3414 1350 7:=
  transportFast [58,44,22,16,8,1,72] n66 (by decide +kernel)

theorem n281: B 3478 1414 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n282: B 2518 454 6:=
  transportFast [58,51,45,29,8] n267 (by decide +kernel)

theorem n283: B 3286 1222 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n284: B 404 388 3:=
  transportFast [58,45,29,16,10] n261 (by decide +kernel)

theorem n285: B 3154 1090 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n286: B 340 324 3:=
  transportFast [58,45,37,29,16,10] n261 (by decide +kernel)

def qS: Params:= ⟨922975680,335622464,587353216,0xffffffffffffff,0x20820820820,0x259658a28a1,9,axW 1478,[(3414,8),(3478,7),(2518,7),(3286,7),(404,4),(3154,4),(340,4)].map laneOf,[].map cutOf⟩
def qIl: W:= ⟨0xdc0,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0x1001000000,0x0,0x1001000000⟩
def qIn: W:= ⟨0x37000,0xffffff0000,0x18181818181818,0xe7e7e70000,0x1818e7e7e71818,0x40000000,0x0,0x40000000⟩
def qIo: W:= ⟨0x1001040,0xff00ff,0x20202020202020,0xdf00df,0x20202020df20df,0x1000040,0x0,0x1000040⟩
def qIp: W:= ⟨0x2002080,0xff000000,0x41414141414141,0xbe000000,0x414141be414141,0x1040000001,0x0,0x1040000001⟩
def qIq: W:= ⟨0x4004100,0xff000000ff00,0x8080808080808,0xf7000000f700,0x8f7080808f708,0x40040000,0x0,0x40040000⟩
def qIm: W:= ⟨0x10010400,0xff00ff00000000,0x2020202020202,0xfd00fd00000000,0xfd02fd02020202,0x1001001000,0x0,0x1001001000⟩
def qBS: St:= ⟨0,0x228a2861860,[qIl,qIn,qIo,qIp,qIq,qIm]⟩
theorem qIk: qS.states = [qBS]:= by decide +kernel
def qIT := zgBase qS
def qIU := zgNext qS qv 2 qIT
def qIV := zgNext qS qv 3 qIU
def qIW := zgNext qS qv 4 qIV
def qIX := zgNext qS qv 5 qIW
def qIY := zgNext qS qv 6 qIX
def qCO := zgNext qS qv 7 qIY
def qAV (s: St):= !qCO s.ls s.pz s.ws
theorem qIZ (ctx : CtxO qS) (s : St) (h : Psbl qS 8 s) : qAV s = false := zgInc qS qv 8 qCO rfl ctx s h

def qBT := kidsL qS.m qS.sp qS.g 8 qBS
abbrev qAo := winc qAV qBT
theorem qIa : qAo 0 8 := by decide +kernel
theorem qIe : qAo 8 8 := by decide +kernel
theorem qIb : qAo 16 8 := by decide +kernel
theorem qIc : qAo 24 8 := by decide +kernel
theorem qId: (qBT.drop 32).all qAV = true:= by decide +kernel
theorem qIf: qBT.all qAV = true:= (cFirst qIa (cNext qIe (cNext qIb (cNext qIc qId))))

set_option maxRecDepth 100000 in
theorem n287: B 3542 1478 9:=
  certParts (ls:=[(3414,8),(3478,7),(2518,7),(3286,7),(404,4),(3154,4),(340,4)]) (cs:=[]) (eY0 n280 (eY0 n281 (eY0 n282 (eY0 n283 (eY0 n284 (eY0 n285 (eY0 n286 eY1))))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qS → ∀ s ∈ qS.states, ¬Psbl qS 9 s
    intro ctx
    rw [qIk]
    exact (eY0 (validKids qS 6 qBS qAV ctx (qIZ ctx) (by decide +kernel) qIf) eY1))

theorem n288: B 2510 454 7:=
  transportFast [3,72] n66 (by decide +kernel)

theorem n289: B 2446 390 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n290: B 2478 422 6:=
  certB (ls:=[(2446,5)]) (cs:=[]) (eY0 n289 eY1) eY1 (by decide +kernel)

theorem n291: B 2412 356 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n292: B 2538 482 6:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n293: B 2250 194 3:=
  transportFast [58,51,44,22] n285 (by decide +kernel)

theorem n294: B 2540 484 6:=
  transportFast [44,8] n292 (by decide +kernel)

def qT: Params:= ⟨41886316992,1585472,41884731520,0xfffffffffffffff,0x820820820,0x8a58a48a1,9,axW 486,[(2510,8),(2478,7),(2412,5),(2538,7),(2250,4),(2540,7)].map laneOf,[].map cutOf⟩
def qJJ: W:= ⟨0x9c0,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0x40001000,0x0,0x40001000⟩
def qJK: W:= ⟨0x27000,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x1040000,0x0,0x1040000⟩
def qJL: W:= ⟨0x9c0000000,0x0,0xf03c0f03c0f03c0,0x0,0xf03c0f03c0f03c0,0x1000001,0x0,0x1000001⟩
def qJM: W:= ⟨0x40041040,0x3ff003ff,0x140501405014050,0x3af003af,0x14050143af143af,0x40,0x0,0x40⟩
def qJN: W:= ⟨0x80082080,0x3ffffc0000000,0x204812048120481,0x37edf80000000,0x2077edf88120481,0x1000,0x0,0x1000⟩
def qJO: W:= ⟨0x100104100,0xffc0000000ffc00,0x411044110441104,0xbec0000000bec00,0xbed0441104bed04,0x1000000,0x0,0x1000000⟩
def qBU: St:= ⟨0,0x862862860,[qJJ,qJK,qJL,qJM,qJN,qJO]⟩
theorem qJI: qT.states = [qBU]:= by decide +kernel
def qIr := zgBase qT
def qIs := zgNext qT qw 2 qIr
def qIt := zgNext qT qw 3 qIs
def qIu := zgNext qT qw 4 qIt
def qIv := zgNext qT qw 5 qIu
def qIw := zgNext qT qw 6 qIv
def qCP := zgNext qT qw 7 qIw
def qAW (s: St):= !qCP s.ls s.pz s.ws
theorem qIx (ctx : CtxO qT) (s : St) (h : Psbl qT 8 s) : qAW s = false := zgInc qT qw 8 qCP rfl ctx s h

def qBV := kidsL qT.m qT.sp qT.g 8 qBU
abbrev qAp := winc qAW qBV
theorem qIy : qAp 0 8 := by decide +kernel
theorem qJC : qAp 8 8 := by decide +kernel
theorem qIz : qAp 16 8 := by decide +kernel
theorem qJA : qAp 24 8 := by decide +kernel
theorem qJB: (qBV.drop 32).all qAW = true:= by decide +kernel
theorem qJD: qBV.all qAW = true:= (cFirst qIy (cNext qJC (cNext qIz (cNext qJA qJB))))

set_option maxRecDepth 100000 in
theorem n295: B 2542 486 9:=
  certParts (ls:=[(2510,8),(2478,7),(2412,5),(2538,7),(2250,4),(2540,7)]) (cs:=[]) (eY0 n288 (eY0 n290 (eY0 n291 (eY0 n292 (eY0 n293 (eY0 n294 eY1)))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qT → ∀ s ∈ qT.states, ¬Psbl qT 9 s
    intro ctx
    rw [qJI]
    exact (eY0 (validKids qT 6 qBU qAW ctx (qIx ctx) (by decide +kernel) qJD) eY1))

theorem n296: B 2517 465 7:=
  transportFast [58,44,40,15,8,1,72] n96 (by decide +kernel)

theorem n297: B 2518 466 7:=
  transportFast [58,52,44,40,15,8,72] n96 (by decide +kernel)

theorem n298: B 2503 451 7:=
  transportFast [51,45,39,15,9,3,72] n66 (by decide +kernel)

theorem n299: B 404 400 3:=
  transportFast [58,51,45,29,8] n261 (by decide +kernel)

theorem n300: B 2263 211 6:=
  transportFast [44,38,29,15,9,3] n290 (by decide +kernel)

theorem n301: B 342 338 4:=
  transportFast [58,52,46,15,1,72] n198 (by decide +kernel)

theorem n302: B 2519 467 9:=
  certB (ls:=[(2517,8),(2518,8),(2503,8),(404,4),(2263,7),(342,5)]) (cs:=[]) (eY0 n296 (eY0 n297 (eY0 n298 (eY0 n299 (eY0 n300 (eY0 n301 eY1)))))) eY1 (by decide +kernel)

theorem n303: B 3431 1381 9:=
  transportFast [58,52,44,29,8] n302 (by decide +kernel)

theorem n304: B 2535 486 9:=
  transportFast [3] n295 (by decide +kernel)

theorem n305: B 2503 455 6:=
  transportFast [72] n236 (by decide +kernel)

theorem n306: B 2763 715 6:=
  transportFast [39,3,72] n86 (by decide +kernel)

theorem n307: B 2958 910 6:=
  transportFast [51,44,37,15,8,1,72] n236 (by decide +kernel)

theorem n308: B 2893 845 6:=
  transportFast [44,39,8,3,72] n86 (by decide +kernel)

theorem n309: B 2958 902 7:=
  transportFast [72] n66 (by decide +kernel)

theorem n310: B 2893 837 6:=
  transportFast [58,51,39,29,22,8,1] n267 (by decide +kernel)

theorem n311: B 2254 198 4:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n312: B 2763 707 6:=
  transportFast [58,51,44,39,29,22,2] n267 (by decide +kernel)

def qJ: Params:= ⟨12516335,1618766,10897569,((0x7fffffffff <<< 60) ||| 0xfffffffffffffff),0x20820820,0x239638a2,10,axW 967,[(2510,8),(2958,8),(2893,7),(2254,5),(2763,7)].map laneOf,[].map cutOf⟩
def qJh: W:= ⟨0x2f,0x7ffffff,((0xc0603018 <<< 60) ||| 0xc06030180c0603),0x7f3f9fc,((0xc0603018 <<< 60) ||| 0xc060301ff3f9fc),0x40041,0x0,0x40041⟩
def qJi: W:= ⟨0xbc0,0x3ffffff8000000,((0x30180c060 <<< 60) ||| 0x30180c06030180c),0x3e7f3f98000000,((0x30180c060 <<< 60) ||| 0x33e7f3f9830180c),0x1000,0x0,0x1000⟩
def qJj: W:= ⟨0x2f000,((0x1fffff <<< 60) ||| 0xfc0000000000000),((0xc06030180 <<< 60) ||| 0xc06030180c06030),((0x1cfe7f <<< 60) ||| 0x3c0000000000000),((0xc061cfe7f <<< 60) ||| 0x3c6030180c06030),0x1000000,0x0,0x1000000⟩
def qJk: W:= ⟨0x41041,0x7fc0000ff8000000,((0x1048241209 <<< 60) ||| 0x48241209048241),0x6f80000df0000000,((0x104824120e <<< 60) ||| 0xf88241df1048241),0x40,0x0,0x40⟩
def qJl: W:= ⟨0x82082,((0x3fe00ff8 <<< 60) ||| 0x1ff),((0x100804020 <<< 60) ||| 0x100804020100804),((0x3f600fd8 <<< 60) ||| 0x1fb),((0x13f604fd8 <<< 60) ||| 0x1008040201009fb),0x1000,0x0,0x1000⟩
def qJm: W:= ⟨0x104104,((0x7fc0000000 <<< 60) ||| 0x1ff00003fe00),((0x402010080 <<< 60) ||| 0x402010080402010),((0x7bc0000000 <<< 60) ||| 0x1ef00003de00),((0x7bc2010080 <<< 60) ||| 0x4021ef08043de10),0x1040000,0x0,0x1040000⟩
def qJn: W:= ⟨0x208208,((0x1ff000 <<< 60) ||| 0x3fe00007fc0000),((0x2010080402 <<< 60) ||| 0x10080402010080),((0x17f000 <<< 60) ||| 0x2fe00005fc0000),((0x201017f402 <<< 60) ||| 0x2fe80405fd0080),0x40001,0x0,0x40001⟩
def qBW: St:= ⟨0,0x218a1820,[qJh,qJi,qJj,qJk,qJl,qJm,qJn]⟩
theorem qJg: qJ.states = [qBW]:= by decide +kernel
def qJP := zgBase qJ
def qJQ := zgNext qJ qi 2 qJP
def qJR := zgNext qJ qi 3 qJQ
def qJS := zgNext qJ qi 4 qJR
def qJT := zgNext qJ qi 5 qJS
def qJU := zgNext qJ qi 6 qJT
def qJV := zgNext qJ qi 7 qJU
def qCQ := zgNext qJ qi 8 qJV
def qAX (s: St):= !qCQ s.ls s.pz s.ws
theorem qJW (ctx : CtxO qJ) (s : St) (h : Psbl qJ 9 s) : qAX s = false := zgInc qJ qi 9 qCQ rfl ctx s h

def qBX := kidsL qJ.m qJ.sp qJ.g 9 qBW
abbrev qBY := winc qAX qBX
theorem qJX : qBY 0 8 := by decide +kernel
theorem qJa : qBY 8 8 := by decide +kernel
theorem qJY : qBY 16 8 := by decide +kernel
theorem qJZ: (qBX.drop 24).all qAX = true:= by decide +kernel
theorem qJb: qBX.all qAX = true:= (cFirst qJX (cNext qJa (cNext qJY qJZ)))

set_option maxRecDepth 100000 in
theorem n313: B 3023 967 10:=
  certParts (ls:=[(2510,8),(2958,8),(2893,7),(2254,5),(2763,7)]) (cs:=[]) (eY0 n288 (eY0 n309 (eY0 n310 (eY0 n311 (eY0 n312 eY1))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qJ → ∀ s ∈ qJ.states, ¬Psbl qJ 10 s
    intro ctx
    rw [qJg]
    exact (eY0 (validKids qJ 7 qBW qAX ctx (qJW ctx) (by decide +kernel) qJb) eY1))

theorem n314: B 2893 841 7:=
  transportFast [44,39,8,3,72] n96 (by decide +kernel)

theorem n315: B 2958 906 7:=
  transportFast [51,15,72] n66 (by decide +kernel)

theorem n316: B 2247 195 4:=
  transportFast [44,38,15,9,3] n289 (by decide +kernel)

theorem n317: B 2637 585 3:=
  certB (ls:=[]) (cs:=[]) eY1 eY1 (by decide +kernel)

theorem n318: B 2702 650 4:=
  transportFast [51,15] n289 (by decide +kernel)

theorem n319: B 2767 715 7:=
  certB (ls:=[(2247,5),(2637,4),(2702,5)]) (cs:=[]) (eY0 n316 (eY0 n317 (eY0 n318 eY1))) eY1 (by decide +kernel)

theorem n320: B 3023 971 10:=
  certB (ls:=[(2893,8),(2503,8),(2958,8),(2767,8),(2702,5)]) (cs:=[]) (eY0 n314 (eY0 n298 (eY0 n315 (eY0 n319 (eY0 n318 eY1))))) eY1 (by decide +kernel)

theorem n321: B 3023 973 10:=
  transportFast [44,8] n320 (by decide +kernel)

def qG: Params:= ⟨12516335,1618766,10897569,((0x7fffffffff <<< 60) ||| 0xfffffffffffffff),0x820820,0x8e38e3,10,axW 975,[(2503,7),(2763,7),(2958,7),(2893,7)].map laneOf,[(3023,967,10),(3023,971,10),(3023,973,10)].map cutOf⟩
def qKy: W:= ⟨0x2f,0x7ffffff,((0xc0603018 <<< 60) ||| 0xc06030180c0603),0x7f3f9fc,((0xc0603018 <<< 60) ||| 0xc060301ff3f9fc),0x1000,0x0,0x1000⟩
def qCT: W:= ⟨0xbc0,0x3ffffff8000000,((0x30180c060 <<< 60) ||| 0x30180c06030180c),0x3e7f3f98000000,((0x30180c060 <<< 60) ||| 0x33e7f3f9830180c),0x40000,0x0,0x40000⟩
def qCU: W:= ⟨0x2f000,((0x1fffff <<< 60) ||| 0xfc0000000000000),((0xc06030180 <<< 60) ||| 0xc06030180c06030),((0x1cfe7f <<< 60) ||| 0x3c0000000000000),((0xc061cfe7f <<< 60) ||| 0x3c6030180c06030),0x40,0x0,0x40⟩
def qCV: W:= ⟨0xbc0000,((0x7fffe00000 <<< 60) ||| 0x0),((0x70381c0e07 <<< 60) ||| 0x381c0e070381c0),((0xfc7e00000 <<< 60) ||| 0x0),((0xfc7fc0e07 <<< 60) ||| 0x381c0e070381c0),0x1,0x0,0x1⟩
def qCW: W:= ⟨0x41041,0x7fc0000ff8000000,((0x1048241209 <<< 60) ||| 0x48241209048241),0x6f80000df0000000,((0x104824120e <<< 60) ||| 0xf88241df1048241),0x1000,0x0,0x1000⟩
def qCX: W:= ⟨0x82082,((0x3fe00ff8 <<< 60) ||| 0x1ff),((0x100804020 <<< 60) ||| 0x100804020100804),((0x3f600fd8 <<< 60) ||| 0x1fb),((0x13f604fd8 <<< 60) ||| 0x1008040201009fb),0x40000,0x0,0x40000⟩
def qCY: W:= ⟨0x104104,((0x7fc0000000 <<< 60) ||| 0x1ff00003fe00),((0x402010080 <<< 60) ||| 0x402010080402010),((0x7bc0000000 <<< 60) ||| 0x1ef00003de00),((0x7bc2010080 <<< 60) ||| 0x4021ef08043de10),0x40,0x0,0x40⟩
def qCZ: W:= ⟨0x208208,((0x1ff000 <<< 60) ||| 0x3fe00007fc0000),((0x2010080402 <<< 60) ||| 0x10080402010080),((0x17f000 <<< 60) ||| 0x2fe00005fc0000),((0x201017f402 <<< 60) ||| 0x2fe80405fd0080),0x1,0x0,0x1⟩
def qBZ: St:= ⟨0,0x862861,[qCT,qCU,qCV,qCW,qCX,qCY,qCZ]⟩
def qBb: St:= ⟨0,0x861861,[qKy,qCT,qCU,qCV,qCW,qCX,qCY,qCZ]⟩
theorem qKx: qG.states = [qBZ,qBb]:= by decide +kernel
def qJo := zgBase qG
def qJp := zgNext qG qj 2 qJo
def qJq := zgNext qG qj 3 qJp
def qJr := zgNext qG qj 4 qJq
def qJs := zgNext qG qj 5 qJr
def qJt := zgNext qG qj 6 qJs
def qJu := zgNext qG qj 7 qJt
def qCR := zgNext qG qj 8 qJu
def qf (s: St):= !qCR s.ls s.pz s.ws
theorem qCS (ctx : CtxO qG) (s : St) (h : Psbl qG 9 s) : qf s = false := zgInc qG qj 9 qCR rfl ctx s h

def qBa := kidsL qG.m qG.sp qG.g 9 qBZ
abbrev qU := winc qf qBa
theorem qJv : qU 0 3 := by decide +kernel
theorem qKC : qU 3 3 := by decide +kernel
theorem qKM : qU 6 3 := by decide +kernel
theorem qKN : qU 9 3 := by decide +kernel
theorem qJw : qU 12 3 := by decide +kernel
theorem qJx : qU 15 3 := by decide +kernel
theorem qJy : qU 18 3 := by decide +kernel
theorem qJz : qU 21 3 := by decide +kernel
theorem qKA : qU 24 3 := by decide +kernel
theorem qKB : qU 27 3 := by decide +kernel
theorem qKD : qU 30 3 := by decide +kernel
theorem qKE : qU 33 3 := by decide +kernel
theorem qKF : qU 36 3 := by decide +kernel
theorem qKG : qU 39 3 := by decide +kernel
theorem qKH : qU 42 3 := by decide +kernel
theorem qKI : qU 45 3 := by decide +kernel
theorem qKJ : qU 48 3 := by decide +kernel
theorem qKK : qU 51 3 := by decide +kernel
theorem qKL: (qBa.drop 54).all qf = true:= by decide +kernel
theorem qKO: qBa.all qf = true:= (cFirst qJv (cNext qKC (cNext qKM (cNext qKN (cNext qJw (cNext qJx (cNext qJy (cNext qJz (cNext qKA (cNext qKB (cNext qKD (cNext qKE (cNext qKF (cNext qKG (cNext qKH (cNext qKI (cNext qKJ (cNext qKK qKL))))))))))))))))))
def qBc := kidsL qG.m qG.sp qG.g 9 qBb
abbrev qE := winc qf qBc
theorem qKP : qE 0 3 := by decide +kernel
theorem qKW : qE 3 3 := by decide +kernel
theorem qKh : qE 6 3 := by decide +kernel
theorem qKr : qE 9 3 := by decide +kernel
theorem qKQ : qE 12 3 := by decide +kernel
theorem qKR : qE 15 3 := by decide +kernel
theorem qKS : qE 18 3 := by decide +kernel
theorem qKT : qE 21 3 := by decide +kernel
theorem qKU : qE 24 3 := by decide +kernel
theorem qKV : qE 27 3 := by decide +kernel
theorem qKX : qE 30 3 := by decide +kernel
theorem qKY : qE 33 3 := by decide +kernel
theorem qKZ : qE 36 3 := by decide +kernel
theorem qKa : qE 39 3 := by decide +kernel
theorem qKb : qE 42 3 := by decide +kernel
theorem qKc : qE 45 3 := by decide +kernel
theorem qKd : qE 48 3 := by decide +kernel
theorem qKe : qE 51 3 := by decide +kernel
theorem qKf : qE 54 3 := by decide +kernel
theorem qKg : qE 57 3 := by decide +kernel
theorem qKi : qE 60 3 := by decide +kernel
theorem qKj : qE 63 3 := by decide +kernel
theorem qKk : qE 66 3 := by decide +kernel
theorem qKl : qE 69 3 := by decide +kernel
theorem qKm : qE 72 3 := by decide +kernel
theorem qKn : qE 75 3 := by decide +kernel
theorem qKo : qE 78 3 := by decide +kernel
theorem qKp : qE 81 3 := by decide +kernel
theorem qKq: (qBc.drop 84).all qf = true:= by decide +kernel
theorem qKs: qBc.all qf = true:= (cFirst qKP (cNext qKW (cNext qKh (cNext qKr (cNext qKQ (cNext qKR (cNext qKS (cNext qKT (cNext qKU (cNext qKV (cNext qKX (cNext qKY (cNext qKZ (cNext qKa (cNext qKb (cNext qKc (cNext qKd (cNext qKe (cNext qKf (cNext qKg (cNext qKi (cNext qKj (cNext qKk (cNext qKl (cNext qKm (cNext qKn (cNext qKo (cNext qKp qKq))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem n322: B 3023 975 10:=
  certParts (ls:=[(2503,7),(2763,7),(2958,7),(2893,7)]) (cs:=[(3023,967,10),(3023,971,10),(3023,973,10)]) (eY0 n305 (eY0 n306 (eY0 n307 (eY0 n308 eY1)))) (eY0 n313 (eY0 n320 (eY0 n321 eY1))) (by decide +kernel) (by decide +kernel) (by
    change CtxO qG → ∀ s ∈ qG.states, ¬Psbl qG 10 s
    intro ctx
    rw [qKx]
    exact (eY0 (validKids qG 7 qBZ qf ctx (qCS ctx) (by decide +kernel) qKO) (eY0 (validKids qG 7 qBb qf ctx (qCS ctx) (by decide +kernel) qKs) eY1)))

theorem n323: B 1366 326 7:=
  transportFast [22] n161 (by decide +kernel)

theorem n324: B 926 398 7:=
  transportFast [52,46,29,8] n26 (by decide +kernel)

theorem n325: B 983 455 8:=
  transportFast [52,46,29,8] n12 (by decide +kernel)

theorem n326: B 924 396 5:=
  transportFast [52,46,29,8] n24 (by decide +kernel)

theorem n327: B 731 203 6:=
  transportFast [65,59,51,45,38,22,8,2,72] n281 (by decide +kernel)

theorem n328: B 918 390 5:=
  transportFast [52,46,29,8] n9 (by decide +kernel)

theorem n329: B 853 325 5:=
  transportFast [52,46,37,29,8,1] n9 (by decide +kernel)

def qK: Params:= ⟨255652815,68727630,186925185,((0xfffffffff <<< 60) ||| 0xfffffffffffffff),0x820820820,0x9248e4862,10,axW 463,[(926,8),(983,9),(924,6),(731,7),(918,6),(853,6)].map laneOf,[].map cutOf⟩
def qLR: W:= ⟨0xf,0xffffff,((0x10101010 <<< 60) ||| 0x101010101010101),0xfefefe,((0x10101010 <<< 60) ||| 0x101010101fefefe),0x1001001,0x0,0x1001001⟩
def qLS: W:= ⟨0x3c0,0xffffff000000,((0x20202020 <<< 60) ||| 0x202020202020202),0xfdfdfd000000,((0x20202020 <<< 60) ||| 0x202fdfdfd020202),0x40001000,0x0,0x40001000⟩
def qLT: W:= ⟨0xf000,((0xfff <<< 60) ||| 0xfff000000000000),((0x40404040 <<< 60) ||| 0x404040404040404),((0xfbf <<< 60) ||| 0xbfb000000000000),((0x40404fbf <<< 60) ||| 0xbfb040404040404),0x40000,0x0,0x40000⟩
def qLU: W:= ⟨0x3c0000,((0xffff000 <<< 60) ||| 0x0),((0x181818181 <<< 60) ||| 0x818181818181818),((0xe7e7000 <<< 60) ||| 0x0),((0x18e7e7181 <<< 60) ||| 0x818181818181818),0x41000040,0x0,0x41000040⟩
def qLV: W:= ⟨0x1041041,0xff0000ff000000,((0x292929292 <<< 60) ||| 0x929292929292929),0xd60000d6000000,((0x292929292 <<< 60) ||| 0x9d62929d6292929),0x1001001,0x0,0x1001001⟩
def qLW: W:= ⟨0x2082082,((0xff00f <<< 60) ||| 0xf000000000000ff),((0x424242424 <<< 60) ||| 0x242424242424242),((0xbd00b <<< 60) ||| 0xd000000000000bd),((0x4242bd42b <<< 60) ||| 0xd424242424242bd),0x40000000,0x0,0x40000000⟩
def qLX: W:= ⟨0x4104104,((0xffff00000 <<< 60) ||| 0xff0000ff00),((0x40404040 <<< 60) ||| 0x404040404040404),((0xfbfb00000 <<< 60) ||| 0xfb0000fb00),((0xfbfb04040 <<< 60) ||| 0x40404fb0404fb04),0x40000,0x0,0x40000⟩
def qBd: St:= ⟨0,0x861861820,[qLR,qLS,qLT,qLU,qLV,qLW,qLX]⟩
theorem qLQ: qK.states = [qBd]:= by decide +kernel
def qKz := zgBase qK
def qLA := zgNext qK qk 2 qKz
def qLB := zgNext qK qk 3 qLA
def qLC := zgNext qK qk 4 qLB
def qLD := zgNext qK qk 5 qLC
def qLE := zgNext qK qk 6 qLD
def qLF := zgNext qK qk 7 qLE
def qCa := zgNext qK qk 8 qLF
def qAY (s: St):= !qCa s.ls s.pz s.ws
theorem qLG (ctx : CtxO qK) (s : St) (h : Psbl qK 9 s) : qAY s = false := zgInc qK qk 9 qCa rfl ctx s h

def qBe := kidsL qK.m qK.sp qK.g 9 qBd
abbrev qBf := winc qAY qBe
theorem qLH : qBf 0 8 := by decide +kernel
theorem qLK : qBf 8 8 := by decide +kernel
theorem qLI : qBf 16 8 := by decide +kernel
theorem qLJ: (qBe.drop 24).all qAY = true:= by decide +kernel
theorem qLL: qBe.all qAY = true:= (cFirst qLH (cNext qLK (cNext qLI qLJ)))

set_option maxRecDepth 100000 in
theorem n330: B 991 463 10:=
  certParts (ls:=[(926,8),(983,9),(924,6),(731,7),(918,6),(853,6)]) (cs:=[]) (eY0 n324 (eY0 n325 (eY0 n326 (eY0 n327 (eY0 n328 (eY0 n329 eY1)))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qK → ∀ s ∈ qK.states, ¬Psbl qK 10 s
    intro ctx
    rw [qLQ]
    exact (eY0 (validKids qK 7 qBd qAY ctx (qLG ctx) (by decide +kernel) qLL) eY1))

theorem n331: B 2015 1487 11:=
  certB (ls:=[]) (cs:=[(991,463,10)]) eY1 (eY0 n330 eY1) (by decide +kernel)

theorem n332: B 1366 1094 7:=
  transportFast [52,22,8] n161 (by decide +kernel)

theorem n333: B 1494 1350 7:=
  transportFast [58,51,45,29,16,8,3,72] n26 (by decide +kernel)

theorem n334: B 471 327 7:=
  transportFast [58,51,46,39,29,15,8,3] n26 (by decide +kernel)

theorem n335: B 1235 1091 5:=
  transportFast [29] n210 (by decide +kernel)

theorem n336: B 404 260 3:=
  transportFast [58,45,29,16,10] n163 (by decide +kernel)

theorem n337: B 211 67 3:=
  transportFast [65,59,51,44,37,22,15,8,2,72] n285 (by decide +kernel)

def qV: Params:= ⟨385971671,335622486,50349185,0xfffffffffffffff,0x20820820,0x25963861,9,axW 1351,[(1494,8),(471,8),(1235,6),(404,4),(211,4)].map laneOf,[].map cutOf⟩
def qLp: W:= ⟨0x17,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x40001,0x0,0x40001⟩
def qLq: W:= ⟨0x5c0,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,0x40000,0x0,0x40000⟩
def qLs: W:= ⟨0x17000,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,0x1001000,0x0,0x1001000⟩
def qLt: W:= ⟨0x1001041,0xfc0fc0000,0x451451451451451,0xb80b80000,0x451451b91b91451,0x40000,0x0,0x40000⟩
def qLu: W:= ⟨0x4004104,0x3f00003f000fc0,0x208208208208208,0x37000037000dc0,0x237208237208dc8,0x1001000,0x0,0x1001000⟩
def qLr: W:= ⟨0x10010410,0xfc0fc000003f000,0x104104104104104,0xec0ec000003b000,0xec4ec410413b104,0x1040040,0x0,0x1040040⟩
def qBg: St:= ⟨0,0x22861820,[qLp,qLq,qLs,qLt,qLu,qLr]⟩
theorem qLo: qV.states = [qBg]:= by decide +kernel
def qLY := zgBase qV
def qLZ := zgNext qV qx 2 qLY
def qLa := zgNext qV qx 3 qLZ
def qLb := zgNext qV qx 4 qLa
def qLc := zgNext qV qx 5 qLb
def qLd := zgNext qV qx 6 qLc
def qCb := zgNext qV qx 7 qLd
def qAZ (s: St):= !qCb s.ls s.pz s.ws
theorem qLe (ctx : CtxO qV) (s : St) (h : Psbl qV 8 s) : qAZ s = false := zgInc qV qx 8 qCb rfl ctx s h

def qBh := kidsL qV.m qV.sp qV.g 8 qBg
abbrev qBi := winc qAZ qBh
theorem qLf : qBi 0 8 := by decide +kernel
theorem qLi : qBi 8 8 := by decide +kernel
theorem qLg : qBi 16 8 := by decide +kernel
theorem qLh: (qBh.drop 24).all qAZ = true:= by decide +kernel
theorem qLj: qBh.all qAZ = true:= (cFirst qLf (cNext qLi (cNext qLg qLh)))

set_option maxRecDepth 100000 in
theorem n338: B 1495 1351 9:=
  certParts (ls:=[(1494,8),(471,8),(1235,6),(404,4),(211,4)]) (cs:=[]) (eY0 n333 (eY0 n334 (eY0 n335 (eY0 n336 (eY0 n337 eY1))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qV → ∀ s ∈ qV.states, ¬Psbl qV 9 s
    intro ctx
    rw [qLo]
    exact (eY0 (validKids qV 6 qBg qAZ ctx (qLe ctx) (by decide +kernel) qLj) eY1))

theorem n339: B 1242 1162 6:=
  transportFast [51,38,29] n58 (by decide +kernel)

theorem n340: B 1235 1155 6:=
  transportFast [51,38,29,15,2] n58 (by decide +kernel)

theorem n341: B 731 651 6:=
  transportFast [65,59,51,44,29,22,15,2,72] n267 (by decide +kernel)

theorem n342: B 1106 1026 3:=
  transportFast [52,44,37,29,10] n163 (by decide +kernel)

theorem n343: B 195 131 3:=
  transportFast [58,51,45,38,8,2] n173 (by decide +kernel)

def qW: Params:= ⟨460064475,273154650,186909825,((0xf <<< 60) ||| 0xfffffffffffffff),0x20820820,0x259628a2,9,axW 1675,[(1242,7),(1235,7),(731,7),(1106,4),(195,4)].map laneOf,[].map cutOf⟩
def qML: W:= ⟨0x1b,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0x40001,0x0,0x40001⟩
def qMM: W:= ⟨0x6c0,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0x0,0x0,0x0⟩
def qMO: W:= ⟨0x6c0000,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0x1040040,0x0,0x1040040⟩
def qMP: W:= ⟨0x2080082,0xff00000000ff,0x4242424242424242,0xbd00000000bd,0x4242bd42424242bd,0x40000,0x0,0x40000⟩
def qMQ: W:= ⟨0x8200208,0xff0000ff00,((0x9 <<< 60) ||| 0x90909090909090),0x6f00006f00,((0x9 <<< 60) ||| 0x90906f90906f90),0x1040041,0x0,0x1040041⟩
def qMN: W:= ⟨0x10400410,((0xf <<< 60) ||| 0xfff000000ff0000),0x404040404040404,((0xf <<< 60) ||| 0xbfb000000fb0000),((0xf <<< 60) ||| 0xbfb040404fb0404),0x1001000,0x0,0x1001000⟩
def qBj: St:= ⟨0,0x22861820,[qML,qMM,qMO,qMP,qMQ,qMN]⟩
theorem qMK: qW.states = [qBj]:= by decide +kernel
def qLv := zgBase qW
def qLw := zgNext qW qy 2 qLv
def qLx := zgNext qW qy 3 qLw
def qLy := zgNext qW qy 4 qLx
def qLz := zgNext qW qy 5 qLy
def qMA := zgNext qW qy 6 qLz
def qCc := zgNext qW qy 7 qMA
def qAa (s: St):= !qCc s.ls s.pz s.ws
theorem qMB (ctx : CtxO qW) (s : St) (h : Psbl qW 8 s) : qAa s = false := zgInc qW qy 8 qCc rfl ctx s h

def qBk := kidsL qW.m qW.sp qW.g 8 qBj
abbrev qCd := winc qAa qBk
theorem qMC : qCd 0 8 := by decide +kernel
theorem qME : qCd 8 8 := by decide +kernel
theorem qMD: (qBk.drop 16).all qAa = true:= by decide +kernel
theorem qMF: qBk.all qAa = true:= (cFirst qMC (cNext qME qMD))

set_option maxRecDepth 100000 in
theorem n344: B 1755 1675 9:=
  certParts (ls:=[(1242,7),(1235,7),(731,7),(1106,4),(195,4)]) (cs:=[]) (eY0 n339 (eY0 n340 (eY0 n341 (eY0 n342 (eY0 n343 eY1))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qW → ∀ s ∈ qW.states, ¬Psbl qW 9 s
    intro ctx
    rw [qMK]
    exact (eY0 (validKids qW 6 qBj qAa ctx (qMB ctx) (by decide +kernel) qMF) eY1))

theorem n345: B 1503 1359 10:=
  certB (ls:=[]) (cs:=[(1495,1351,9)]) eY1 (eY0 n338 eY1) (by decide +kernel)

theorem n346: B 1759 1679 10:=
  certB (ls:=[]) (cs:=[(1755,1675,9)]) eY1 (eY0 n344 eY1) (by decide +kernel)

theorem n347: B 471 455 7:=
  transportFast [58,51,45,29,8] n79 (by decide +kernel)

theorem n348: B 926 910 7:=
  transportFast [58,51,37,29,15,8,1] n79 (by decide +kernel)

theorem n349: B 853 837 5:=
  transportFast [58,51,29,8] n77 (by decide +kernel)

theorem n350: B 731 715 6:=
  transportFast [29] n86 (by decide +kernel)

theorem n351: B 983 711 9:=
  transportFast [52,46,29,8] n157 (by decide +kernel)

theorem n352: B 926 782 7:=
  transportFast [58,51,46,29,15,8] n26 (by decide +kernel)

theorem n353: B 731 587 7:=
  transportFast [29] n96 (by decide +kernel)

theorem n354: B 476 332 5:=
  transportFast [58,51,46,39,29,15,8] n9 (by decide +kernel)

theorem n355: B 469 325 5:=
  transportFast [58,51,46,39,29,8,1] n9 (by decide +kernel)

theorem n356: B 991 847 10:=
  certB (ls:=[(471,8),(926,8),(731,8),(476,6),(469,6)]) (cs:=[]) (eY0 n334 (eY0 n352 (eY0 n353 (eY0 n354 (eY0 n355 eY1))))) eY1 (by decide +kernel)

theorem n357: B 478 398 7:=
  transportFast [52,46,39,29,8] n26 (by decide +kernel)

theorem n358: B 471 391 7:=
  transportFast [52,46,39,29,8,3] n26 (by decide +kernel)

theorem n359: B 853 773 5:=
  transportFast [58,51,46,37,29,15,8,1] n24 (by decide +kernel)

theorem n360: B 476 396 5:=
  transportFast [52,46,39,29,8] n24 (by decide +kernel)

def qL: Params:= ⟨255652815,68727630,186925185,((0xfffffffff <<< 60) ||| 0xfffffffffffffff),0x20820820,0x249238a2,10,axW 911,[(478,8),(471,8),(731,7),(853,6),(476,6)].map laneOf,[].map cutOf⟩
def qMj: W:= ⟨0xf,0xffffff,((0x10101010 <<< 60) ||| 0x101010101010101),0xfefefe,((0x10101010 <<< 60) ||| 0x101010101fefefe),0x1000001,0x0,0x1000001⟩
def qMk: W:= ⟨0x3c0,0xffffff000000,((0x20202020 <<< 60) ||| 0x202020202020202),0xfdfdfd000000,((0x20202020 <<< 60) ||| 0x202fdfdfd020202),0x1040000,0x0,0x1040000⟩
def qMl: W:= ⟨0xf000,((0xfff <<< 60) ||| 0xfff000000000000),((0x40404040 <<< 60) ||| 0x404040404040404),((0xfbf <<< 60) ||| 0xbfb000000000000),((0x40404fbf <<< 60) ||| 0xbfb040404040404),0x1000,0x0,0x1000⟩
def qMm: W:= ⟨0x3c0000,((0xffff000 <<< 60) ||| 0x0),((0x181818181 <<< 60) ||| 0x818181818181818),((0xe7e7000 <<< 60) ||| 0x0),((0x18e7e7181 <<< 60) ||| 0x818181818181818),0x40040,0x0,0x40040⟩
def qMn: W:= ⟨0x2082082,((0xff00f <<< 60) ||| 0xf000000000000ff),((0x424242424 <<< 60) ||| 0x242424242424242),((0xbd00b <<< 60) ||| 0xd000000000000bd),((0x4242bd42b <<< 60) ||| 0xd424242424242bd),0x40000,0x0,0x40000⟩
def qMo: W:= ⟨0x4104104,((0xffff00000 <<< 60) ||| 0xff0000ff00),((0x40404040 <<< 60) ||| 0x404040404040404),((0xfbfb00000 <<< 60) ||| 0xfb0000fb00),((0xfbfb04040 <<< 60) ||| 0x40404fb0404fb04),0x1000,0x0,0x1000⟩
def qMp: W:= ⟨0x8208208,((0xff0 <<< 60) ||| 0xff0000ff0000),((0x909090909 <<< 60) ||| 0x90909090909090),((0x6f0 <<< 60) ||| 0x6f00006f0000),((0x9090906f9 <<< 60) ||| 0x906f90906f9090),0x1000041,0x0,0x1000041⟩
def qBl: St:= ⟨0,0x21861820,[qMj,qMk,qMl,qMm,qMn,qMo,qMp]⟩
theorem qMi: qL.states = [qBl]:= by decide +kernel
def qMR := zgBase qL
def qMS := zgNext qL ql 2 qMR
def qMT := zgNext qL ql 3 qMS
def qMU := zgNext qL ql 4 qMT
def qMV := zgNext qL ql 5 qMU
def qMW := zgNext qL ql 6 qMV
def qMX := zgNext qL ql 7 qMW
def qCe := zgNext qL ql 8 qMX
def qAb (s: St):= !qCe s.ls s.pz s.ws
theorem qMY (ctx : CtxO qL) (s : St) (h : Psbl qL 9 s) : qAb s = false := zgInc qL ql 9 qCe rfl ctx s h

def qBm := kidsL qL.m qL.sp qL.g 9 qBl
abbrev qBn := winc qAb qBm
theorem qMZ : qBn 0 8 := by decide +kernel
theorem qMc : qBn 8 8 := by decide +kernel
theorem qMa : qBn 16 8 := by decide +kernel
theorem qMb: (qBm.drop 24).all qAb = true:= by decide +kernel
theorem qMd: qBm.all qAb = true:= (cFirst qMZ (cNext qMc (cNext qMa qMb)))

set_option maxRecDepth 100000 in
theorem n361: B 991 911 10:=
  certParts (ls:=[(478,8),(471,8),(731,7),(853,6),(476,6)]) (cs:=[]) (eY0 n357 (eY0 n358 (eY0 n341 (eY0 n359 (eY0 n360 eY1))))) eY1 (by decide +kernel) (by decide +kernel) (by
    change CtxO qL → ∀ s ∈ qL.states, ¬Psbl qL 10 s
    intro ctx
    rw [qMi]
    exact (eY0 (validKids qL 7 qBl qAb ctx (qMY ctx) (by decide +kernel) qMd) eY1))

def qM: Params:= ⟨255652815,68727630,186925185,((0xfffffffff <<< 60) ||| 0xfffffffffffffff),0x820820,0x8e48a2,10,axW 975,[(471,8),(926,8),(853,6),(731,7)].map laneOf,[(991,463,10),(983,711,9),(991,847,10),(991,911,10)].map cutOf⟩
def qNJ: W:= ⟨0xf,0xffffff,((0x10101010 <<< 60) ||| 0x101010101010101),0xfefefe,((0x10101010 <<< 60) ||| 0x101010101fefefe),0x40,0x0,0x40⟩
def qNK: W:= ⟨0x3c0,0xffffff000000,((0x20202020 <<< 60) ||| 0x202020202020202),0xfdfdfd000000,((0x20202020 <<< 60) ||| 0x202fdfdfd020202),0x1000,0x0,0x1000⟩
def qNL: W:= ⟨0xf000,((0xfff <<< 60) ||| 0xfff000000000000),((0x40404040 <<< 60) ||| 0x404040404040404),((0xfbf <<< 60) ||| 0xbfb000000000000),((0x40404fbf <<< 60) ||| 0xbfb040404040404),0x40000,0x0,0x40000⟩
def qNM: W:= ⟨0x3c0000,((0xffff000 <<< 60) ||| 0x0),((0x181818181 <<< 60) ||| 0x818181818181818),((0xe7e7000 <<< 60) ||| 0x0),((0x18e7e7181 <<< 60) ||| 0x818181818181818),0x1001,0x0,0x1001⟩
def qNN: W:= ⟨0x1041041,0xff0000ff000000,((0x292929292 <<< 60) ||| 0x929292929292929),0xd60000d6000000,((0x292929292 <<< 60) ||| 0x9d62929d6292929),0x40,0x0,0x40⟩
def qNO: W:= ⟨0x2082082,((0xff00f <<< 60) ||| 0xf000000000000ff),((0x424242424 <<< 60) ||| 0x242424242424242),((0xbd00b <<< 60) ||| 0xd000000000000bd),((0x4242bd42b <<< 60) ||| 0xd424242424242bd),0x1000,0x0,0x1000⟩
def qNP: W:= ⟨0x4104104,((0xffff00000 <<< 60) ||| 0xff0000ff00),((0x40404040 <<< 60) ||| 0x404040404040404),((0xfbfb00000 <<< 60) ||| 0xfb0000fb00),((0xfbfb04040 <<< 60) ||| 0x40404fb0404fb04),0x40000,0x0,0x40000⟩
def qNQ: W:= ⟨0x8208208,((0xff0 <<< 60) ||| 0xff0000ff0000),((0x909090909 <<< 60) ||| 0x90909090909090),((0x6f0 <<< 60) ||| 0x6f00006f0000),((0x9090906f9 <<< 60) ||| 0x906f90906f9090),0x1,0x0,0x1⟩
def qBo: St:= ⟨0,0x861820,[qNJ,qNK,qNL,qNM,qNN,qNO,qNP,qNQ]⟩
theorem qNI: qM.states = [qBo]:= by decide +kernel
def qMq := zgBase qM
def qMr := zgNext qM qm 2 qMq
def qMs := zgNext qM qm 3 qMr
def qMt := zgNext qM qm 4 qMs
def qMu := zgNext qM qm 5 qMt
def qMv := zgNext qM qm 6 qMu
def qMw := zgNext qM qm 7 qMv
def qCf := zgNext qM qm 8 qMw
def qAc (s: St):= !qCf s.ls s.pz s.ws
theorem qMx (ctx : CtxO qM) (s : St) (h : Psbl qM 9 s) : qAc s = false := zgInc qM qm 9 qCf rfl ctx s h

def qBp := kidsL qM.m qM.sp qM.g 9 qBo
abbrev qAq := winc qAc qBp
theorem qMy : qAq 0 8 := by decide +kernel
theorem qNC : qAq 8 8 := by decide +kernel
theorem qMz : qAq 16 8 := by decide +kernel
theorem qNA : qAq 24 8 := by decide +kernel
theorem qNB: (qBp.drop 32).all qAc = true:= by decide +kernel
theorem qND: qBp.all qAc = true:= (cFirst qMy (cNext qNC (cNext qMz (cNext qNA qNB))))

set_option maxRecDepth 100000 in
theorem n362: B 991 975 10:=
  certParts (ls:=[(471,8),(926,8),(853,6),(731,7)]) (cs:=[(991,463,10),(983,711,9),(991,847,10),(991,911,10)]) (eY0 n347 (eY0 n348 (eY0 n349 (eY0 n350 eY1)))) (eY0 n330 (eY0 n351 (eY0 n356 (eY0 n361 eY1)))) (by decide +kernel) (by decide +kernel) (by
    change CtxO qM → ∀ s ∈ qM.states, ¬Psbl qM 10 s
    intro ctx
    rw [qNI]
    exact (eY0 (validKids qM 7 qBo qAc ctx (qMx ctx) (by decide +kernel) qND) eY1))

theorem n363: B 2015 1999 11:=
  certB (ls:=[]) (cs:=[(1366,326,7),(991,463,10),(1366,1094,7),(1503,1359,10),(1759,1679,10),(991,975,10)]) eY1 (eY0 n323 (eY0 n330 (eY0 n332 (eY0 n345 (eY0 n346 (eY0 n362 eY1)))))) (by decide +kernel)

theorem n364: B 4095 4095 13:=
  certB (ls:=[]) (cs:=[(2031,2031,11),(3951,1871,11),(3542,1478,9),(2542,486,9),(2519,467,9),(3431,1381,9),(2535,486,9),(3023,975,10),(1366,326,7),(2015,1487,11),(1366,1094,7),(1495,1351,9),(1755,1675,9),(2015,1999,11)]) eY1 (eY0 n266 (eY0 n279 (eY0 n287 (eY0 n295 (eY0 n302 (eY0 n303 (eY0 n304 (eY0 n322 (eY0 n323 (eY0 n331 (eY0 n332 (eY0 n338 (eY0 n344 (eY0 n363 eY1)))))))))))))) (by decide +kernel)

theorem rootB: B 4095 4095 13:= n364

theorem eY127: SRef INP_ALL celF 13:= by
  have ha: axW 4095 = INP_ALL:= by decide +kernel
  have hd: box 4095 = celF:= by decide +kernel
  have hh:= rootB
  unfold B at hh
  rwa [ha,hd] at hh

theorem eY126 (C: Circuit) (hF: ∀ g ∈ C.gates, okGateN g) (hs: C.size ≤ 13)
    (hrep: PEqualNP.Represents.Represents (fun (u: Fin 6) (v: Fin 6) => (17521292126: ℕ).testBit (6 * u.val + v.val)) C): False:= by
  have hinv: ∀ i, avl celF (avM INP_ALL celF) (beh X_FULL i):= by
    intro i; by_cases h: i < 12
    · have hm:= List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0: beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1: beh X_FULL i = celF
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩:= List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (eY142 hX_wlen (Nat.le_of_not_lt h))
  have hfin: beh (stepAll C.gates X_FULL) C.output = tarF:= by
    rw [← hGOAL_eq, beh, eY133, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:= eY62 (eY143 C.gates hF eY40.1 eY40.2.1 12 X_FULL (avM INP_ALL celF) hX_wlen hX_len hinv C.output hfin) hs
  rw [← eY40.2.2] at hb
  exact eY127 hb

end CircP

open PEqualNP.CircuitLowerBounds

def witness: Circuit:= ⟨[⟨.or, [1, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [18, 16]⟩,
    ⟨.or, [19, 5]⟩,
    ⟨.and, [20, 17]⟩,
    ⟨.or, [19, 17]⟩,
    ⟨.or, [21, 11]⟩,
    ⟨.not, [23]⟩,
    ⟨.and, [24, 22]⟩], 25⟩

theorem upper: (∃ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j: Fin 6) => Nat.testBit 17521292126 (6 * i.val + j.val)) C):= by
  refine ⟨witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.V_meta_124946__k14_aux

open PEqualNP.Outside.V_meta_124946__k14_aux in
theorem PEqualNP.Outside.V_meta_124946__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17521292126 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17521292126 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, ?_, by decide, by decide, by decide, by decide +kernel⟩, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro C hf _ _ hr
    by_contra hn
    exact eY126 C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
