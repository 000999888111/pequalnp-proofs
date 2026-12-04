import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125332__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α → α → Finset α) (uop:α → Finset α) (goal:α)
def build:ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv:ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A:Finset α) (z:α):Prop:=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s:Finset α) (z:α) (s':Finset α):Prop:=
  ∃ A rest:Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace:List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n:ℕ} {av:Finset α} (h:build bop uop goal k av) (hle:k ≤ n) :
    build bop uop goal n av:=by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_subset {k:ℕ} {av1 av2:Finset α} (h:build bop uop goal k av1) (hsub:av1 ⊆ av2) :
    build bop uop goal k av2:=by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u:ℕ} {av0 av1 av2:Finset α}
    (h:reachAv bop uop u av0 av1) (hsub:av2 ⊆ av1):reachAv bop uop u av0 av2:=by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m:ℕ} {av0 av:Finset α}
    (hr:reachAv bop uop u av0 av) (hb:build bop uop goal m av) :
    build bop uop goal (u + m) av0:=by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av:=Or.inl h
theorem reachAv_snoc_bop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a ≠ b) (hz:z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u:ℕ} {av0 s s':Finset α} {z:α}
    (hr:reachAv bop uop u av0 s) (hs:liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s':=by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k:ℕ} {av:Finset α} (h:build bop uop goal k av) :
    ∃ zs:List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s:=by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩:=ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem:z ∈ t:=by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout:z ∉ av:=fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:=t.erase z
        have hrest:rest ⊆ av:=by
          intro u hu; have hu':=Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s:Finset α:=({a, b}:Finset α) ∪ rest
        have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem:z ∈ t:=by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout:z ∉ av:=fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:=t.erase z
        have hrest:rest ⊆ av:=by
          intro u hu; have hu':=Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s:Finset α:={a} ∪ rest
        have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D:α → Prop) (hd:D goal)
    (hbop:∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop:∀ a, ∀ z ∈ uop a, D z → D a)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s):∃ w ∈ s, D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩:=ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTrace_tight (D:α → Prop) (hd:D goal)
    (hbop:∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) (hc:s.card = zs.length + 1) :
    ∃ w ∈ s, D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard':(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩:=ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ) (goal:ℕ)
def liveStepPor (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=
  ∃ A rest:Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor:ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s:=by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2:Finset ℕ} {z1 z2:ℕ}
    (h1:liveStep bop uop s0 z1 s1) (h2:liveStep bop uop s1 z2 s2)
    (hnot:¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2):=by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne:z1 ≠ z2:=fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond:¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2):=fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2:z1 ∉ A2:=fun hm => hcond (Or.inr (Or.inl hm))
  have hlt:z2 < z1:=by
    have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2:z1 ∈ r2:=by
    have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q:=r2.erase z1
  have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
  have hr2_eq:r2 = insert z1 Q:=(Finset.insert_erase hz1_r2).symm
  have hz1_nr1:z1 ∉ r1:=fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq:r1 = A2 ∪ Q:=by
    ext x
    have hmem:x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q):=by
      have:insert z1 r1 = A2 ∪ insert z1 Q:=by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx:x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0:z2 ∈ s0
  · left
    have hz2_nr1:z2 ∉ r1:=fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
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
def listLex:List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl:∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx:List ℕ) {xs ys:List ℕ} (h:listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys):=by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min:∀ (t:ℕ) (P:List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs:=by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx:xs = []:=List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd:∃ a:ℕ, ∃ tl:List ℕ, tl.length = t ∧ P (a :: tl):=by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0:=Nat.find hex_hd
    have ha0:∃ tl:List ℕ, tl.length = t ∧ P (a0 :: tl):=Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩:=ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ):List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q:List ℕ} {s0 s1 s2:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p:List ℕ} {s0 s1 s2:Finset ℕ} {z:ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2:=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q:List ℕ} {s0 s1:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p:List ℕ} {av0 s0 s:Finset ℕ}
    (hsub:s0 ⊆ av0) (h:traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s:=by
  have h0:reachAv bop uop 0 av0 s0:=hsub
  have go:∀ (p:List ℕ) (u:ℕ) (s1 s2:Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2:=by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr':=liveStep_reachAv hr hst
      have res:=ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
    (hmin_len:∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex:∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s:=by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2:liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:=by
      cases hpeq:pfx.reverse with
      | nil =>
        have hp:pfx = []:=List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp:pfx = prev_rev.reverse ++ [z1]:=by
          have:=congrArg List.reverse hpeq; simpa using this
        have hlast:pfx.getLastD 0 = z1:=by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit:∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s:=by
          rw [hp] at hreach
          have go:∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s:=by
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
              obtain ⟨s_prev, htr_p, hst1⟩:=ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩:=hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av:reachAv bop uop prev_rev.reverse.length av0 s':=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short:liveTrace bop uop goal (z1 :: sfx) s':=⟨s_next, hst_short, htr_tl⟩
          have hb_tl:build bop uop goal (1 + sfx.length) s':=by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all:build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩:=compress_trace hb_all
          have hlt_t:zs'.length < t:=by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:=prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys:liveTrace bop uop goal ys s0:=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys:ys.length = t:=by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex:listLex ys full_zs:=by
            have heq:full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):=by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach':traceReach bop uop (pfx ++ [z2]) s0 s_next:=traceReach_snoc hreach hst2
    have heq':(pfx ++ [z2]) ++ sfx = full_zs:=by simpa [List.append_assoc] using heq_full
    have hlast':(pfx ++ [z2]).getLastD 0 = z2:=by simp
    have htl_por:=ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k:ℕ} {av0:Finset ℕ} (h:build bop uop goal k av0) :
    ∃ zs:List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s:=by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩:=compress_trace h
  have hex:∃ t:ℕ, ∃ zs:List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s:=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t:=Nat.find hex
  have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec:∃ zs:List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s:=Nat.find_spec hex
  have hmin_len:∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s:=by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩:=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor:=suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem all_first {β:Type} (L:List β) (f:β → Bool) (c:ℕ)
    (h1:(L.take c).all f = true) (h2:(L.drop c).all f = true):L.all f = true:=by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β:Type} (L:List β) (f:β → Bool) (s c:ℕ)
    (h1:((L.drop s).take c).all f = true) (h2:(L.drop (s + c)).all f = true) :
    (L.drop s).all f = true:=by
  have h2':((L.drop s).drop c).all f = true:=by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem all_map_eq {α β:Type} (L:List α) (g:α → β) (f:β → Bool)
    (h:(L.map g).all f = true):L.all (fun x => f (g x)) = true:=by
  simpa [List.all_map] using h
theorem ball_nil {α:Type} {P:α → Prop}:∀ x ∈ ([]:List α), P x:=fun _ h => nomatch h
theorem ball_cons {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x:=fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α:Type} {f:α → ℕ} {goal:ℕ} {ws:List α}
    (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal:=by
  have hc:=List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))):=by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩:=List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩:=List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩:=ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b:ℕ):Nat.land a b = a &&& b:=rfl
lemma lor_eq (a b:ℕ):Nat.lor a b = a ||| b:=rfl
lemma xor_eq (a b:ℕ):Nat.xor a b = a ^^^ b:=rfl
theorem brec {α:Type} (f t:α) (c:Bool) :
    (Bool.rec (motive:=fun _ => α) f t c) = if c = true then t else f:=by
  cases c <;> rfl
def laneVal (x l:ℕ):ℕ:=(x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l:ℕ):laneVal x l = (x / 64 ^ l) % 64:=by
  unfold laneVal
  have h63:(63:ℕ) = 2 ^ 6 - 1:=by decide
  have h64:(64:ℕ) ^ l = 2 ^ (6 * l):=by
    have:(64:ℕ) = 2 ^ 6:=by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x:ℕ):laneVal x 0 = x % 64:=by rw [laneVal_eq]; simp
lemma laneVal_succ (x l:ℕ):laneVal x (l + 1) = laneVal (x / 64) l:=by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l:ℕ):laneVal x l < 64:=by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l:ℕ} (hx:x < 64 ^ L) (hl:L ≤ l):laneVal x l = 0:=by
  rw [laneVal_eq]
  have hle:64 ^ L ≤ 64 ^ l:=Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l:ℕ):laneVal (x &&& y) l = laneVal x l &&& laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l:ℕ):laneVal (x ||| y) l = laneVal x l ||| laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_add_packed:∀ (L x y:ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0:x % 64 + y % 64 < 64:=by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail:∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64:=fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hdiv:(x + y) / 64 = x / 64 + y / 64:=by omega
    have hmod:(x + y) % 64 = x % 64 + y % 64:=by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have:64 ^ (L + 1) = 64 * 64 ^ L:=by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed:∀ (L x y:ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0:y % 64 ≤ x % 64:=by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail:∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l:=fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hge_div:y / 64 ≤ x / 64:=by
      by_contra hlt
      have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
      have:∀ (k a b:ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a:=by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha':a / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb':b / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd:b % 64 ≤ a % 64:=by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv:(x - y) / 64 = x / 64 - y / 64:=by omega
    have hmod:(x - y) % 64 = x % 64 - y % 64:=by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def pkG:ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * pkG L
def packedBInit (K:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L:ℕ):pkG L < 64 ^ L:=by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold pkG; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l:ℕ) (hl:l < L):laneVal (pkG L) l = 32:=by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold pkG
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv:(32 + 64 * pkG L) / 64 = pkG L:=by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff:∀ (L x:ℕ), x < 64 ^ L →
    (x &&& pkG L = pkG L ↔ ∀ l < L, 32 ≤ laneVal x l):=by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0:x = 0:=by simp at hx; omega
    subst hx0; simp [pkG]
  | succ L ih =>
    intro x hx
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit:∀ a b:ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):=by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr:r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr:r < 6
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have h1:=congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have hr':r = (r - 6) + 6:=by omega
          have h1:=congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold pkG
    have hm:(32 + 64 * pkG L) % 64 = 32:=by omega
    have hd:(32 + 64 * pkG L) / 64 = pkG L:=by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32:∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v):=by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K:ℕ) (lanes:List (ℕ × ℕ))
    (hK:K ≤ 30) (hLb:∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2:=by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp:=hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩:=ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval:32 + K - p.2 < 64:=by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv:((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest:=by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L:ℕ} (hx:x < 64 ^ L):x &&& y < 64 ^ L:=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1):=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1):=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1):=by
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)):=by
  rcases (by omega:aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega:ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega:ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega:bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)):=by
  rcases (by omega:aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega:ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega:ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega:bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1:=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1:=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L:ℕ} (hx:x < 64 ^ L) (hy:y < 64 ^ L):x ||| y < 64 ^ L:=by
  have h64:(64:ℕ) ^ L = 2 ^ (6 * L):=by
    have:(64:ℕ) = 2 ^ 6:=by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b:ℕ):Finset ℕ:=({a &&& b, a ||| b}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a:ℕ):Finset ℕ:=({M ^^^ a}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b:ℕ):bopM M a b = bopM M b a:=by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b:ℕ):(a &&& b) &&& M = (a &&& M) &&& (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b:ℕ):(a ||| b) &&& M = (a &&& M) ||| (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M':ℕ} (hsub:M' &&& M = M') (a:ℕ):(M ^^^ a) &&& M' = M' ^^^ (a &&& M'):=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x:ℕ} (h:x &&& M = x):x &&& M = x:=h
lemma lor_M_of_sub {M x:ℕ} (h:x &&& M = x):x ||| M = M:=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hb:inAvailM M' av (b &&& M'))
    (hz:z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b'):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0:z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1:z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he:a &&& M' = b &&& M'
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
          · by_cases he:a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M':ℕ} (hsub:M' &&& M = M') (av:Finset ℕ) {a z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hz:z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a'):=by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0:M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1:M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w:ℕ):Bool:=decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w:ℕ):isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):=by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target:ℕ} (hsub:M' &&& M = M')
    (ht0:target &&& M' ≠ 0) (ht1:target &&& M' ≠ M') :
    ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av:=by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf:isFlatOn M' target = false:=by
      cases h:isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc:({target}:Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅:=by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest, inAvailM M' av (w &&& M'):=fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hb_inv:=hinv b hb_mem
      have hcard_s:(s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):=by
        rw [hs, Finset.filter_union]
        have hu:=Finset.card_union_le (({a, b}:Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair:(({a, b}:Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):=by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s':((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0):=by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat:isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true:=by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv:isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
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
        have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa:isFlatOn M' a <;> cases hfb:isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:=hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩:=htriv
        have hfa':isFlatOn M' a = false:=Bool.eq_false_iff.mpr hfa
        have hfb':isFlatOn M' b = false:=Bool.eq_false_iff.mpr hfb
        have hfz':isFlatOn M' z = false:=Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hzeq:z = M ^^^ a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq:isFlatOn M' z = isFlatOn M' a:=by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:=congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have:=congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s:(s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):=by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu:=Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s':((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):=by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa:isFlatOn M' a = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc:List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l:List Bool) (i:ℕ):(enc l).testBit i = l.getD i false:=by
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
def loOf (pairs:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α:Type} (l:List α) (f:α → Bool) (r:ℕ) :
    (l.map f).getD r false = if h:r < l.length then f l[r] else false:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h:r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs:List (ℕ × ℕ)) (w r:ℕ) :
    (loOf pairs w).testBit r = if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs:List (ℕ × ℕ)) (w r:ℕ) :
    (hiOf pairs w).testBit r = if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs:List (ℕ × ℕ)) (a b:ℕ):loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs:List (ℕ × ℕ)) (a b:ℕ):loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs:List (ℕ × ℕ)) (a b:ℕ):hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs:List (ℕ × ℕ)) (a b:ℕ):hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M:ℕ} {pairs:List (ℕ × ℕ)} (hM:∀ pq ∈ pairs, M.testBit pq.1 = true) (a:ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr:r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M:ℕ} {pairs:List (ℕ × ℕ)} (hM:∀ pq ∈ pairs, M.testBit pq.2 = true) (a:ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr:r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target:ℕ) (cells:List ℕ):List (ℕ × ℕ):=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target:ℕ) (cells:List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false:=by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W:Type:=((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w:W):ℕ:=w.1.1.1
abbrev W.lo (w:W):ℕ:=w.1.1.2
abbrev W.hi (w:W):ℕ:=w.1.2.1
abbrev W.s0 (w:W):ℕ:=w.1.2.2
abbrev W.s1 (w:W):ℕ:=w.2.1.1
abbrev W.a (w:W):ℕ:=w.2.1.2
abbrev W.b (w:W):ℕ:=w.2.2.1
abbrev W.c (w:W):ℕ:=w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7:ℕ)
theorem W.tt_mk:W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0:=rfl
theorem W.lo_mk:W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1:=rfl
theorem W.hi_mk:W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2:=rfl
theorem W.s0_mk:W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3:=rfl
theorem W.s1_mk:W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4:=rfl
theorem W.a_mk:W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5:=rfl
theorem W.b_mk:W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6:=rfl
theorem W.c_mk:W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7:=rfl
end Wmk
abbrev St:Type:=ℕ × ℕ × List W
abbrev St.ls (s:St):ℕ:=s.1
abbrev St.pz (s:St):ℕ:=s.2.1
abbrev St.ws (s:St):List W:=s.2.2
section FastEval
def st (n:ℕ) (f:ℕ → Bool):Bool:=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α:Type} (n:ℕ) (f:ℕ → α):α:=
  Nat.rec (motive:=fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n:ℕ) (f:ℕ → Bool):st n f = f n:=by cases n <;> rfl
theorem stT_eq {α:Type} (n:ℕ) (f:ℕ → α):stT n f = f n:=by cases n <;> rfl
def orB (x y:Bool):Bool:=Bool.rec (motive:=fun _ => Bool) y true x
theorem orB_eq (x y:Bool):orB x y = (x || y):=by cases x <;> rfl
def porOk (ls a b s:ℕ):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s:ℕ):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s:ℕ) (h:ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s):porOk ls a b s = true:=by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble:Nat.ble s ls = false:=by
      cases hb:Nat.ble s ls
      · rfl
      · have:=Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s:ℕ) (h:ls = 0 ∨ ls = a ∨ ls < s):porOk1 ls a s = true:=by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble:Nat.ble s ls = false:=by
      cases hb:Nat.ble s ls
      · rfl
      · have:=Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d:Bool) (w:W):ℕ:=Bool.rec (motive:=fun _ => ℕ) w.s0 w.s1 d
def ncuts (d:Bool) (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d:Bool):ncuts d [] = 0:=rfl
theorem ncuts_cons (d:Bool) (w:W) (ws:List W):ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws:=rfl
theorem ncuts_append (d:Bool) (l1 l2:List W):ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2:=by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d:Bool) (ws:List W) (r:ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r):=by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (mQ:ℕ) (ws:List W):ℕ → ℕ → Bool:=
  List.rec (motive:=fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) mQ)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive:=fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive:=fun _ => Bool)
               (Bool.rec (motive:=fun _ => Bool)
                 (orB
                   (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) mQ))
                   (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) mQ)))
                 (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) mQ))
                 (Nat.beq s1 sA))
               (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) mQ))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) mQ))))
    ws
def disjPair (mQ:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool) (disjPairGo mQ ws 0 0) true (Nat.beq (ncuts false ws) mQ)
def memW (z:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive:=fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z:ℕ) (ws:List W):memW z ws = (ws.map W.tt).contains z:=by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive:=fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq:Nat.beq z x.tt = (z == x.tt):=rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z:ℕ} {ws:List W} (h0:z ≠ 0) (h1:z ≠ cell) (hm:z ∉ ws.map W.tt) :
    isFreshW cell z ws = true:=by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0:Nat.beq z 0 = false:=by
    cases h:Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1:Nat.beq z cell = false:=by
    cases h:Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm:(ws.map W.tt).contains z = false:=by
    cases h:(ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc:List W) (k:List W → Bool):Bool:=
  List.rec (motive:=fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs:List W):∀ acc k, revK xs acc k = k (xs.reverse ++ acc):=by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target:ℕ) (ws:List W):isGoalW target ws = (ws.map W.tt == [target]):=by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (target ngoal:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (cell target ngoal:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive:=fun _ => Bool)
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
def lenW (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws:List W):lenW ws = ws.length:=by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls z:ℕ) (c:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool) (next ls z c) (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (disjPair mQ c)) chkS)
    (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) mQ))
    chkT
def bOneG (mQ guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt x y zc pz0:ℕ):Bool:=
  (st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (callChk mQ false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) mQ))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) mQ))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive:=fun _ => Bool) false
              (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def bOneL (cell mQ guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt:ℕ):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (bOneG mQ guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (bOneL cell mQ guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (sa:ℕ) (pre:List W) (rem mid:List W) (pmCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:=fun _ => Bool)
          (Bool.rec (motive:=fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell mQ guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell mQ guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell mQ guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOneG (mQ guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (a:W) (preCut:ℕ) (pre post:List W) (tt pz0:ℕ):Bool:=
  (st (Nat.xor mQ a.lo) fun zlo =>
   st (Nat.xor mQ a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell mQ guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W) (tt:ℕ):Bool:=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (uOneG mQ guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W):Bool:=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (uOneL cell mQ guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)
def uAux (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell mQ guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell target mQ guard:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (ws:List W):Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive:=fun _ => Bool)
          (orB (bOuter cell mQ guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell mQ guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive:=fun _ => Bool) false (bOuter cell mQ guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) mQ))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (cell target ngoal mQ guard:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target mQ guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post:List W):List W:=pre.reverse ++ (mid.reverse ++ post)
def keepChk (mQ:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List W):List St:=
  if chkT then (if Nat.beq (ncuts false c) mQ then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair mQ c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (c:List W) :
    callChk mQ chkT chkS next ls pz c = (keepChk mQ chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws):=by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) mQ <;> cases disjPair mQ c <;> simp
def kidsBOne (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (r post:List W) (isOr:Bool):List St:=
  let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:=Nat.lor x y
  let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1:=Nat.xor zlo zhi
  let zs0:=Nat.land zlo zs1
  let nw:W:=⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ mQ then keepChk mQ false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb:=Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb:=wsep d b
    let r:=rOfW pre mid post
    kidsBOne cell mQ guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell mQ guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell mQ guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa:=wsep d a
    kidsBInner cell mQ guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell mQ guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (preCut:ℕ) (r post:List W):List St:=
  let tt:=Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:=Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:=Nat.xor mQ a.lo
  let zhi:=Nat.xor mQ a.hi
  let zs0:=Nat.land a.hi a.s1
  let nw:W:=⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell mQ guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell mQ guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell mQ guard:ℕ) (nk:ℕ) (st0:St):List St:=
  let sz:=lenW st0.ws
  let maxNext:=Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) mQ then kidsBOuter cell mQ guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell mQ guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell mQ guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α:Type} (c:Bool) (l:List α) (f:α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):=by
  cases c <;> simp
theorem bOne_eq (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) :
    bOne cell mQ guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell mQ guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool), (if b1 = true then c else false) = (b1 && c):=by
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
theorem bInner_eq (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    ∀ rem mid pmCut,
      bInner cell mQ guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell mQ guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) (bInner cell mQ guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell mQ guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell mQ guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell mQ guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell mQ guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      bOuter cell mQ guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell mQ guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:=fun _ => Bool)
        (bOuter cell mQ guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell mQ guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell mQ guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (preCut:ℕ) (pre post:List W) :
    uOne cell mQ guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell mQ guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool), (if b1 = true then c else false) = (b1 && c):=by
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
theorem uAux_eq (cell mQ guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      uAux cell mQ guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell mQ guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _ => Bool)
      (uAux cell mQ guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell mQ guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell mQ guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target mQ guard:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (st0:St) :
    stepF cell target mQ guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell mQ guard nk st0).any (fun s => next s.ls s.pz s.ws)):=by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) mQ <;> simp
theorem expand_refute (cell target ngoal mQ guard k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW target s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ guard (k + 2))).all
      (fun (s:St) => !noptF cell target ngoal mQ guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !noptF cell target ngoal mQ guard (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target mQ guard (k + 2) (noptF cell target ngoal mQ guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng:isGoalW target s.ws = false:=by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h:(kidsL cell mQ guard (k + 2) s).any (fun c => noptF cell target ngoal mQ guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL cell mQ guard (k + 2)):=List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (mQ guard binit k:ℕ) (l:List W):Bool:=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) mQ &&
  (if Nat.beq l.length k then disjPair mQ l else true)
end FastEval
section Soundness
def bitLane (x L:ℕ) (P:ℕ → Prop):Prop:=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
def WWF (M:ℕ) (pairs:List (ℕ × ℕ)) (lanes:List (ℕ × ℕ)) (w:W):Prop:=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M:ℕ} {pairs lanes:List (ℕ × ℕ)} {w:W}
theorem WWF.sub (h:WWF M pairs lanes w):w.tt &&& M = w.tt:=h.1
theorem WWF.hlo (h:WWF M pairs lanes w):w.lo = loOf pairs w.tt:=h.2.1
theorem WWF.hhi (h:WWF M pairs lanes w):w.hi = hiOf pairs w.tt:=h.2.2.1
theorem WWF.hs1 (h:WWF M pairs lanes w):w.s1 = w.lo ^^^ w.hi:=h.2.2.2.1
theorem WWF.hs0 (h:WWF M pairs lanes w):w.s0 = w.lo &&& w.s1:=h.2.2.2.2.1
theorem WWF.ha (h:WWF M pairs lanes w):bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0):=h.2.2.2.2.2.1
theorem WWF.hb (h:WWF M pairs lanes w):bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1):=h.2.2.2.2.2.2.1
theorem WWF.hc (h:WWF M pairs lanes w):w.c = w.a ||| w.b:=h.2.2.2.2.2.2.2
end WWFacc
lemma WWF_c_bitLane {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {w:W}
    (hw:WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true):=by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩:=hw.ha.2 l hl
  have ⟨hb1, hbP⟩:=hw.hb.2 l hl
  obtain ⟨h1, h2⟩:=bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {w:W}
    (hw:WWF M pairs lanes w) (r:ℕ) :
    w.s0.testBit r = if h:r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false:=by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {w:W}
    (hw:WWF M pairs lanes w) (r:ℕ) :
    (w.hi &&& w.s1).testBit r = if h:r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false:=by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {w:W}
    (hw:WWF M pairs lanes w) (r:ℕ) :
    w.s1.testBit r = if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M pairs lanes a) (hb:WWF M pairs lanes b) :
    let tt:=a.tt &&& b.tt
    let lo:=a.lo &&& b.lo
    let hi:=a.hi &&& b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a ||| b.a
    let xb:=a.b &&& b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩:=ha.ha.2 l hl; have ⟨v1, vP⟩:=hb.ha.2 l hl
    obtain ⟨h1, h2⟩:=bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩:=ha.hb.2 l hl; have ⟨v1, vP⟩:=hb.hb.2 l hl
    obtain ⟨h1, h2⟩:=bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M pairs lanes a) (hb:WWF M pairs lanes b) :
    let tt:=a.tt ||| b.tt
    let lo:=a.lo ||| b.lo
    let hi:=a.hi ||| b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a &&& b.a
    let xb:=a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩:=ha.ha.2 l hl; have ⟨v1, vP⟩:=hb.ha.2 l hl
    obtain ⟨h1, h2⟩:=bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩:=ha.hb.2 l hl; have ⟨v1, vP⟩:=hb.hb.2 l hl
    obtain ⟨h1, h2⟩:=bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {a:W}
    (hM_p:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub:∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha:WWF M pairs lanes a) :
    let mQ:=2 ^ pairs.length - 1
    let lo:=mQ ^^^ a.lo
    let hi:=mQ ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub:=congrArg (fun n => n.testBit r) ha.sub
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
    by_cases hr:r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:=ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem:lanes.getD l (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:=ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem:lanes.getD l (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M pairs lanes a) (hb:WWF M pairs lanes b) (isOr:Bool) :
    ∀ l < lanes.length,
      let za:=if isOr then a.a &&& b.a else a.a ||| b.a
      let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
      let zc:=za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l:=by
  intro l hl
  have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
  have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q:ℕ) (hp:M.testBit p = true) (hq:M.testBit q = true)
    (a z:ℕ) (hz:z ∈ uopM M a) (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q:=by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M target:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (hp:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs:List ℕ} {ws:List W} (hwf:∀ w ∈ ws, WWF M pairs lanes w)
    (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:target.testBit pairs[r].1 ≠ target.testBit pairs[r].2:=by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩:=liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1:ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (hp:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws, WWF M pairs lanes w)
    (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1:=by
  have hcard_le:=liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq:zs.length = k:=by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false:=⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩:=liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1:ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target:ℕ} {pairs:List (ℕ × ℕ)}
    (hp:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs:List ℕ) (s:Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S:Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr:r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true):=by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs':s = insert a (insert b rest):=by rw [hs]; ext x; simp
      by_cases hreuse:a ∈ rest ∨ b ∈ rest
      · have hrc:rest.card ≥ zs.length:=by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have:=Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have:=Finset.card_insert_le a rest; omega
        have ht_eq:(insert z rest).card = zs.length + 1:=by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr:=hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩:=liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩:=hreuse
        have hsc:s.card = rest.card + 2:=by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq:(insert z rest).card = zs.length:=by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩:=ih (insert z rest) htl ht_eq
        have hsubR:R'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS:S'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR:z ∈ R'
        · have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
          have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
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
            · by_cases hwz:w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS:z ∈ S'
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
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
              · by_cases hwz:w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs':s = insert a rest:=by rw [hs]; ext x; simp
      have ha_nr:a ∉ rest:=by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc:s.card = rest.card + 1:=by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq:(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq:z = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩:=liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (rest:List W) (hwf:∀ w ∈ rest, WWF M pairs lanes w)
    (R S:Finset ℕ) (r0 sA:ℕ)
    (hR:R ⊆ (rest.map W.tt).toFinset) (hS:S ⊆ (rest.map W.tt).toFinset)
    (hcov:∀ r (hr:r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi:∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true:=by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩:=hhi r (Nat.le_of_not_lt hr)
    have h3:rest.any (fun w => (wsep true w).testBit r) = false:=by
      cases hq:rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} :
    ∀ (ws:List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S:Finset ℕ) (r0 sA:ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr:r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true:=by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0:R = ∅:=Finset.subset_empty.mp (by simpa using hR)
    have hS0:S = ∅:=Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr:r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩:=hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd':w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup:=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M pairs lanes x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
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
    by_cases hdone:Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er:∀ (A:Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset:=by
        intro A hA u hu
        have hu':=Finset.mem_erase.mp hu
        have hm:=List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1:∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false:=by
        intro r hr; have ⟨h1, h2⟩:=hhi r hr
        have hlt:¬ r < pairs.length:=by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1:∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false:=by
        intro r hr; have ⟨h1, h2⟩:=hhi r hr
        have hlt:¬ r < pairs.length:=by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R:w.tt ∉ S → ∀ r (hr:r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):=by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw:u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S:w.tt ∉ R → ∀ r (hr:r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):=by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw:u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1:Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r:Nat.lor r0 w.s0 = r0:=Nat.beq_eq.mp hr1
        have hcov':∀ r (hr:r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):=by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw:u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw:u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s:Nat.lor sA (Nat.land w.hi w.s1) = sA:=Nat.beq_eq.mp hs1
          have hcov':∀ r (hr:r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):=by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw:u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw:u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS:w.tt ∈ S
          · right
            have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
            have hRrest:R ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest:S ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (hp:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws, WWF M pairs lanes w)
    (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true:=by
  unfold disjPair; rw [brec]
  by_cases h0:Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight:zs.length + 1 = k
    · exfalso
      have hcut0:=ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq:zs.length = k:=by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩:=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup)
    (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true:=by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩:=singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest = ∅:=by
      have hc:=congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z = target:=Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs':(ws.map W.tt).toFinset = {a, b}:=by simpa using hs
      have hlen:ws.length = 2:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs:({x.tt, y.tt}:Finset ℕ) = {a, b}:=by simpa using hs'
        have hxy:(x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):=by
          have hx:x.tt ∈ ({a, b}:Finset ℕ):=hxy_fs ▸ by simp
          have hy:y.tt ∈ ({a, b}:Finset ℕ):=hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne:x.tt ≠ y.tt:=by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs':(ws.map W.tt).toFinset = {a}:=by simpa using hs
      obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae:a = M ^^^ z:=by
        have:=congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hsub:∀ w ∈ ws, w.tt &&& M = w.tt) (ht0:target ≠ 0) (ht1:target ≠ M)
    (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true:=by
  have hcomp_and_or:∀ a:ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M:=by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1:zs.length ≤ 1
  · have hr1:=reach1W_complete hnd h h1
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
  · have hlen2:zs.length = 2:=by omega
    have hcard_ws:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2:z2 ∉ rest2:=fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20:rest2 = ∅:=by
        have hc:=congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g:z2 = target:=Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1':insert z1 rest1 = A2:=by simpa using hs1
      have hzr1:z1 ∉ rest1:=fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne:ws ≠ []:=by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs:({x.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa:x.tt = a:=by
            have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq:z1 = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub:rest1 ⊆ {a}:=by
            intro u hu; have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2:({u, v}:Finset ℕ) ⊆ {z1, a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu:u = z1 ∨ u = a:=by simpa using hsub2 (by simp)
            have hv:v = z1 ∨ v = a:=by simpa using hsub2 (by simp)
            have huv_pair:(u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):=by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:target = M ^^^ z1:=by
              have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt:x.tt = target:=by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy:x.tt ≠ y.tt:=by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs:({x.tt, y.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy:∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:=fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy:(a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):=by
            have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op:z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:=by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u, v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother:∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1, v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u, z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:=hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz:target = z1 &&& w ∨ target = z1 ||| w:=by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb:∀ p q:ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:=fun p q => by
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
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:z1 = M ^^^ target:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have:=congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy:a = x.tt ∨ a = y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq:z1 = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u, v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother:∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1, v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u, z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:=hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz:target = z1 &&& w ∨ target = z1 ||| w:=by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza:=hcomp_and_or x.tt (hsub x (by simp))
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
              have hza:=hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:target = M ^^^ z1:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat:a = target:=by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3:x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:=by
          have h1:=List.nodup_cons.mp hnd
          have h2:=List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs:({x.tt, y.tt, w.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        have hcard3:(A1 ∪ rest1).card = 3:=by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard:rest1.card = 1:=by
              have hc2:(insert z1 rest1).card = 2:=by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩:=Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair:(u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):=by
              have h1:u ∈ ({z1, c}:Finset ℕ):=hs1' ▸ by simp
              have h2:v ∈ ({z1, c}:Finset ℕ):=hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc:({a, b, c}:Finset ℕ) = {x.tt, y.tt, w.tt}:=by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc:a ≠ c:=by
              intro he; subst he
              have:({a, b}:Finset ℕ) ∪ {a} = {a, b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc:b ≠ c:=by
              intro he; subst he
              have:({a, b}:Finset ℕ) ∪ {b} = {a, b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hperm3:(c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):=by
              have ha:a ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
              have hb:b ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
              have hc':c ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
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
            have htz:target = z1 &&& c ∨ target = z1 ||| c:=by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3:∀ p q r:ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:=fun p q r => by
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
            have hc1:(insert z1 rest1).card = 1:=by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0:rest1.card = 0:=by omega
            have hu:=Finset.card_union_le ({a, b}:Finset ℕ) rest1
            have h2:=Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard:rest1.card ≤ 1:=by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2:(insert z1 rest1).card = 2:=by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1:(insert z1 rest1).card = 1:=by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws:List W) (l:ℕ):ℕ:=(ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    {ws:List W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M pairs lanes w)
    {l:ℕ} (hl:l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card:=by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd':=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M pairs lanes x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht:=ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩:=(WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm:w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true):=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf:isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0:laneVal w.c l = 0:=by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avF:ℕ → Finset ℕ) (lanes:List (ℕ × ℕ)) (k pz:ℕ) (ws:List W):Prop:=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l:=(lanes.getD l (0, 0)).1
    let lb_l:=(lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u:ℕ, ∃ av:Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avF M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target:ℕ} {avF:ℕ → Finset ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (hL_ok:∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avF p.1))
    {k pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M pairs lanes w)
    (hinv:LaneInv avF lanes k pz ws)
    (htr:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle:zs.length ≤ k) :
    pz &&& pkG lanes.length = pkG lanes.length:=by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem:lanes.getD l (0, 0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩:=hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
  have hav_fs:∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1):=by
    intro t ht; obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩:=liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all:=reachAv_build hr_av hb_m
  have hge_lb:(lanes.getD l (0, 0)).2 ≤ u + m:=by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc:=sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell mQ guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List W} {a b:W} :
    ∀ (l1 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      (c ∈ kidsBOne cell mQ guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell mQ guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell mQ guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:=by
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
lemma mem_kidsBOuter_app {cell mQ guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a b:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (l1 post:List W) (c:St),
      (c ∈ kidsBOne cell mQ guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell mQ guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell mQ guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:=by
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
lemma mem_kidsU_app {cell mQ guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      c ∈ kidsUOne cell mQ guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell mQ guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut:=by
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
lemma sumLaneC_perm {l1 l2:List W} (hp:l1.Perm l2) (l:ℕ):sumLaneC l1 l = sumLaneC l2 l:=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M:ℕ} {avF:ℕ → Finset ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    {k pz:ℕ} {ws r:List W} {a b nw:W} (isOr:Bool)
    (hwf_a:WWF M pairs lanes a) (hwf_b:WWF M pairs lanes b)
    (hnw_tt:nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c:nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop:nw.tt ∈ bopM M a.tt b.tt)
    (hperm:ws.Perm (a :: b :: r))
    (hinv:LaneInv avF lanes (k + 1) pz ws)
    (hge32:∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB:Bool) :
    let pz0:=(pz + (a.c &&& b.c)) - nw.c
    let pz':=match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws:=match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avF lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hbc_bl:=WWF_c_bitLane hwf_b
  have habc_lt:a.c &&& b.c < 64 ^ lanes.length:=lt_64_pow_land_left hac_bl.1
  have hzc_lt:nw.c < 64 ^ lanes.length:=by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1:∀ l < lanes.length, laneVal nw.c l ≤ 1:=by
    intro l hl; rw [hnw_c]
    have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
    have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1:∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1:=by
    intro l hl; rw [laneVal_land]
    have h1:=(hac_bl.2 l hl).1; have h2:=(hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd:=laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have:=(hinv.2 l hl).1; have:=habc_le1 l hl; omega)
  have hsub0:=laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
  have hcl:=flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props:∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l:=by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62:=(hinv.2 l hl).1
    have h32:=hge32 l hl
    have hcz:=hzc_le1 l hl
    have hle_cz:laneVal (a.c &&& b.c) l ≤ laneVal nw.c l:=by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane:∀ l (hl:l < lanes.length),
      let M_l:=(lanes.getD l (0, 0)).1
      let lb_l:=(lanes.getD l (0, 0)).2
      ∃ u':ℕ, ∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r, x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩:=hpz0_props l hl
    have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
    by_cases hboth0:laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone:laneVal a.c l = 1 ∨ laneVal b.c l = 1:=by omega
      have hz_in:inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1):=by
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
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel:=(bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb:=laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc:sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    have hsab:=laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
    have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc:sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M:ℕ} {avF:ℕ → Finset ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (hL_sub:∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz:ℕ} {ws r:List W} {a nw:W}
    (hwf_a:WWF M pairs lanes a)
    (hnw_tt:nw.tt = M ^^^ a.tt) (hnw_c:nw.c = a.c)
    (hz_uop:nw.tt ∈ uopM M a.tt)
    (hperm:ws.Perm (a :: r))
    (hinv:LaneInv avF lanes (k + 1) pz ws)
    (hge32:∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA:Bool) :
    let pz0:=pz - a.c
    let pz':=if keepA then pz0 - a.c else pz0
    let cws:=if keepA then nw :: a :: r else nw :: r
    LaneInv avF lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hsub0:=laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
  have hstep_lane:∀ l (hl:l < lanes.length),
      let M_l:=(lanes.getD l (0, 0)).1
      let lb_l:=(lanes.getD l (0, 0)).2
      ∃ u':ℕ, ∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    have hmem:lanes.getD l (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r, x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0:laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
    · have hca1':laneVal a.c l = 1:=by omega
      have hz_in:inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1):=by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa:=laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hinv.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M target:ℕ} {avF:ℕ → Finset ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (hp:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok:∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avF p.1))
    {k ls pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M pairs lanes w)
    (hinv:LaneInv avF lanes (k + 3) pz ws)
    (hpor:livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k + 3) (hng:ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avF lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset:=by
  have htr:=livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr:=livePor_to_trace htl_por
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k + 2:=by simp only [List.length_cons] at hle; omega
    have htr_card:=liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32:∀ l < lanes.length, 32 ≤ laneVal pz l:=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let mQ:=2 ^ pairs.length - 1
    let gd:=pkG lanes.length
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk mQ chkT chkS cls cpz cws:=by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd:=disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, mQ]
      · have h0:=ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, mQ]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem:b_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩:=List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩:=List.mem_map.mp hb_mem
      have hwab:wa ≠ wb:=fun he => hab_tt (congrArg W.tt he)
      have go:∀ {d:Bool} {a b:W} {l0 l1 post:List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt}:Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws:List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = mQ) →
          ∃ c ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avF lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset:=by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r:=l0 ++ l1 ++ post
        have hperm:ws.Perm (a :: b :: r):=by
          rw [hws]
          have p1:(l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))):=List.perm_middle
          have p2:(l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)):=by
            simpa [List.append_assoc] using (List.perm_middle (l₁:=l0 ++ l1) (a:=b) (l₂:=post))
          exact p1.trans (p2.cons a)
        have hnd_abr:((a :: b :: r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr:a.tt ∉ r.map W.tt:=fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr:b.tt ∉ r.map W.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab':a.tt ≠ b.tt:=fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len:ws.length = r.length + 2:=by simpa using hperm.length_eq
        have hwf_a:WWF M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b:WWF M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r:∀ w ∈ r, WWF M pairs lanes w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props:=Finset.mem_filter.mp hz'
        have hfr:isFreshW M z ws = true:=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b:porOk ls a.tt b.tt z = true:=porOk_of ls a.tt b.tt z hpor_ab
        have hz_op:∃ isOr:Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt:=by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩:=hz_op
        let zlo:=if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi:=if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1:=zlo ^^^ zhi
        let zs0:=zlo &&& zs1
        let za:=if isOr then a.a &&& b.a else a.a ||| b.a
        let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
        let zc:=za ||| zb
        let nw:W:=⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw:WWF M pairs lanes nw:=by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne:∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt:=by
          intro v
          have hbase:(ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he:v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt}:Finset ℕ) ∪ rest:=by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
            have h2:v ≠ b.tt:=fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA:Bool:=decide (a.tt ∈ rest)
        let keepB:Bool:=decide (b.tt ∈ rest)
        let pz0:=(pz + (a.c &&& b.c)) - nw.c
        have hli:=laneInv_binary_step (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv:=hli.1
        have hpz0_lt:=hli.2.1
        have h_cws_def:∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3:=by
          have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
          have hz_na:z ≠ a.tt:=fun he => hout (hset ▸ by simp [he])
          have hz_nb:z ≠ b.tt:=fun he => hout (hset ▸ by simp [he])
          cases hka:keepA <;> cases hkb:keepB
          · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
            have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: r).map W.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c:((nw :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c:(nw :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
            have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c:((nw :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2:v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c:(nw :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
            have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: a :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c:((nw :: a :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c:(nw :: a :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
            have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: a :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c:((nw :: a :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2:v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c:(nw :: a :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩:=h_cws_def
        have hstep_inv':LaneInv avF lanes (k + 2) cpz cws:=by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd:pz0 &&& gd = gd:=by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c:=(laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le:laneVal cpz l ≤ laneVal pz0 l:=by
            rw [hcpz_eq]
            have hac_bl:=WWF_c_bitLane hwf_a; have hbc_bl:=WWF_c_bitLane hwf_b
            have h31:∀ j < lanes.length, 31 ≤ laneVal pz0 j:=by
              intro j hj
              have hq:laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j:=(hli.2.2 j hj).2
              have:=hge32 j hj
              have:=(WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa:=laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
              have hsab:=laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut:ncuts d cws = mQ:=hcut_c cws hnc hwfc hfc
        have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r:=by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin:⟨z, cpz, cws⟩ ∈ kidsBOne M mQ gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr:=by
          unfold kidsBOne
          have hpor':porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true:=by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true:=by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr':isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true:=by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
          have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r:=by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq:(⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩:W) = nw:=by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:=by
            cases isOr <;> simp [hz_eq]
          have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:=by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r:=by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka:keepA <;> cases hkb:keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b:Nat.ble (Nat.sub ws.length 1) (k + 3) = true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b:Nat.beq (wsep d nw ||| ncuts d r) mQ = true:=by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) mQ = true:=by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) mQ = true:=by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out:⟨z, cpz, cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0:=by
          have htmp:⟨z, cpz, cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0:=by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq:rOfW (l0.reverse ++ []) l1.reverse post = r:=by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t:ws.length = k + 4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = mQ:=by
          intro cws hnc hwfc hfc
          have hwr:ws.length ≤ rest.card + 2:=by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1:=Finset.card_union_le ({wa.tt, wb.tt}:Finset ℕ) rest
            have h2:=Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen:cws.length = k + 3:=by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:=split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0:=ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:=split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩:=go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩:=List.mem_map.mp ha_mem
      have hz_props:=Finset.mem_filter.mp hz
      have hzeq:z = M ^^^ a.tt:=Finset.mem_singleton.mp hz_props.1
      have hws_le:ws.length ≤ k + 3:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr:isFreshW M z ws = true:=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u:porOk1 ls a.tt z = true:=porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩:=List.append_of_mem ha_in
      let r:=l0 ++ post
      have hperm:ws.Perm (a :: r):=by rw [hws]; exact List.perm_middle
      have hnd_ar:((a :: r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr:a.tt ∉ r.map W.tt:=(List.nodup_cons.mp hnd_ar).1
      have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
      have hr_len:ws.length = r.length + 1:=by simpa using hperm.length_eq
      have hwf_a:WWF M pairs lanes a:=hwf a ha_in
      have hwf_r:∀ w ∈ r, WWF M pairs lanes w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw:W:=⟨⟨⟨z, mQ ^^^ a.lo⟩, ⟨mQ ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw:WWF M pairs lanes nw:=by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne:∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt:=by
        intro v
        have hbase:(ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:=by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he:v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA:Bool:=decide (a.tt ∈ rest)
      have hli:=laneInv_unary_step (nw:=nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv:=hli.1
      have hpz0_lt:=hli.2.1
      have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
      have hz_na:z ≠ a.tt:=fun he => hout (hs ▸ by simp [he])
      let cws:=if keepA then nw :: a :: r else nw :: r
      let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c:(cws.map W.tt).Nodup:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc:∀ w ∈ cws, WWF M pairs lanes w:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc:(cws.map W.tt).toFinset = insert z rest:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1:v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c:cws.length ≤ k + 3:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd:(pz - a.c) &&& gd = gd:=by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c:=(laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka:keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl:=WWF_c_bitLane hwf_a
          have hsa:=laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut:ncuts true cws = mQ:=ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut:Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r:=by
        simp [r, ncuts_append]
      have hun:⟨z, cpz, cws⟩ ∈ kidsUOne M mQ gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:=by
        unfold kidsUOne
        have hpor':porOk1 ls a.tt (Nat.xor M a.tt) = true:=by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
        have hfr':isFreshW M (Nat.xor M a.tt) ws = true:=by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq:(⟨⟨⟨Nat.xor M a.tt, Nat.xor mQ a.lo⟩, ⟨Nat.xor mQ a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩:W) = nw:=by
          simp [nw, hzeq]
        have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r:=by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka:keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr hws_le
          have hcut_b:Nat.beq (wsep true nw ||| ncuts true r) mQ = true:=by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un:⟨z, cpz, cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws ws [] 0:=by
        have htmp:⟨z, cpz, cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0:=by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap:Nat.beq ws.length (k + 4) = false:=by
        cases hb:Nat.beq ws.length (k + 4)
        · rfl
        · have:=Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M target:ℕ} {avF:ℕ → Finset ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    (ht0:target ≠ 0) (ht1:target ≠ M)
    (hp:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok:∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avF p.1)) :
    ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avF lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (pkG lanes.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)) ls pz ws = true
        have hst:=stepF_eq M target (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg:ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt:ℕ) (lanes:List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0):=by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest:=by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt:ℕ) (lanes:List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1):=by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest:=by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    {ws:List W} (hwf:∀ w ∈ ws, WWF M pairs lanes w) (hlen:ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length:=by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M pairs lanes x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl:=WWF_c_bitLane hwf_w
    have hadd:=laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM:ℕ:=36
def gMF:ℕ:=68719476735
def gTF:ℕ:=6525897758
lemma hCELL_def:gMF = 2 ^ NM - 1:=by decide +kernel
lemma testBit_CELL (r:ℕ):gMF.testBit r = decide (r < NM):=by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells:List (Fin 6 × Fin 6):=[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]
def oneRow (p:Fin 6 × Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def X_FULL:List (List Bool):=allCells.map oneRow
def INP_ALL:List ℕ:=[63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M:ℕ):Finset ℕ:=(INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k:ℕ):Prop:=¬ build (bopM M) (uopM M) (gTF &&& M) k (avM M)
def checkW (M:ℕ) (pairs:List (ℕ × ℕ)) (lanes:List (ℕ × ℕ)) (w:W):Bool:=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs:List (ℕ × ℕ)) (lanes:List (ℕ × ℕ)) (w:ℕ):W:=
  let lo:=loOf pairs w
  let hi:=hiOf pairs w
  let s1:=Nat.xor lo hi
  let s0:=Nat.land lo s1
  let a:=packFlatA w lanes
  let b:=packFlatB w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def dedupNat:List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target:ℕ) (lanes:List (ℕ × ℕ)):List W:=
  let pairs:=mkPairs M target (List.range NM)
  let raw:=(INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal mQ guard binit K:ℕ) (lanes:List (ℕ × ℕ)) (inpw:List W):Bool:=
  let pairs:=mkPairs M target (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq target (Nat.land gTF M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq mQ (2 ^ pairs.length - 1) &&
  Nat.beq guard (pkG lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M:ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)} {w:W}
    (h:checkW M pairs lanes w = true):WWF M pairs lanes w:=by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩:=h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W:List (List Bool)) (i:ℕ):ℕ:=enc (W.map fun w => w.getD i false)
theorem getD_map_row (W:List (List Bool)) (i r:ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W:List (List Bool)) (i r:ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false:=by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W:List (List Bool)} {r:ℕ} (h:r < W.length):W.getD r [] ∈ W:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W:List (List Bool)} {r:ℕ} (h:W.length ≤ r):W.getD r [] = []:=by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w:List Bool} {g:Gate} {i:ℕ} (hi:i ≠ w.length) :
    (step w g).getD i false = w.getD i false:=by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w:List Bool} {g:Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false):=by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W:List (List Bool)) (g:Gate) (r:ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h:r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L) (g:Gate) {i:ℕ}
    (hi:i ≠ L):beh (W.map (fun w => step w g)) i = beh W i:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h:r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L) {i:ℕ}
    (hi:L ≤ i):beh W i = 0:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h:r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W:List (List Bool)} (hN:W.length = NM) (i r:ℕ) (hr:NM ≤ r) :
    (beh W i).testBit r = false:=by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x:ℕ} (hx:∀ r, NM ≤ r → x.testBit r = false):x &&& gMF = x:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x:ℕ} (hx:∀ r, NM ≤ r → x.testBit r = false):x ||| gMF = gMF:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g:Gate):Prop:=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L)
    (hN:W.length = NM) (g:Gate) (z:ℕ)
    (hz:∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h:r < W.length
  · simp only [h, ↓reduceIte]
    have:=getD_step_eq (w:=W.getD r []) (g:=g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L)
    (hN:W.length = NM) (av:Finset ℕ) (hinv:∀ i, inAvailM gMF av (beh W i))
    (g:Gate) (hg:okGateN g) :
    ∃ z, (inAvailM gMF av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM gMF a b) ∨
        (∃ a ∈ av, z ∈ uopM gMF a)) ∧
      beh (W.map (fun w => step w g)) L = z:=by
  obtain ⟨op, inputs⟩:=g
  obtain ⟨hop, hlen⟩:=hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi:=beh_ltNM hN
  have hmk:∀ r, NM ≤ r → gMF.testBit r = false:=fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk':∀ r, r < NM → gMF.testBit r = true:=fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨gMF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨gMF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨gMF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i &&& beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he:beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i ||| beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he:beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨gMF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs:List Gate) (W:List (List Bool)):List (List Bool):=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs:List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w):=by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs:List Gate) (hg:∀ g ∈ gs, okGateN g)
    (ht0:gTF ≠ 0) (ht1:gTF ≠ gMF) :
    ∀ (L:ℕ) (W:List (List Bool)) (av:Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM gMF av (beh W i)) → ∀ o, beh (stepAll gs W) o = gTF →
      build (bopM gMF) (uopM gMF) gTF gs.length av:=by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩:=gate_stepM hl hN av hinv g (hg g (by simp))
    have hl':∀ w ∈ W.map (fun w => step w g), w.length = L + 1:=by
      intro w hw; obtain ⟨w0, hw0, rfl⟩:=List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN':(W.map (fun w => step w g)).length = NM:=by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv':∀ i, inAvailM gMF av (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv':∀ i, inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv':∀ i, inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len:X_FULL.length = NM:=by decide +kernel
lemma hX_wlen:∀ w ∈ X_FULL, w.length = 12:=by decide +kernel
lemma hTARGET_proper:gTF ≠ 0 ∧ gTF ≠ gMF ∧ gTF &&& gMF = gTF:=by decide +kernel
lemma hINP_cov:(List.range 12).all (fun i =>
    let x:=beh X_FULL i
    Nat.beq x 0 || Nat.beq x gMF || (INP_ALL.map (fun u => Nat.land u gMF)).contains x) = true:=by decide +kernel
lemma hGOAL_eq:enc (allCells.map (fun p => (6525897758:ℕ).testBit (6 * p.1.val + p.2.val))) = gTF:=by decide +kernel
def swapGateWord (i j w:Nat):Nat:=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k:Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k):=by
  by_cases eqij:i = j
  · subst j
    simp [swapGateWord]
  by_cases ki:k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h:w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  by_cases kj:k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h:w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex:List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs:List (Nat × Nat)) (w k:Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k):=by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs:List (Nat × Nat)):Function.Injective (permGateWord xs):=by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩:=(permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z:Nat => z.testBit j) eq
theorem permGateWord_and (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs:List (Nat × Nat)):permGateWord xs 0 = 0:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_build (xs:List (Nat × Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)):=by
  let f:=permGateWord xs
  have fi:Function.Injective f:=permGateWord_inj xs
  have z0:f 0 = 0:=permGateWord_zero xs
  have proper {x:Nat} (hn:x ≠ 0 ∧ x ≠ m):f x ≠ 0 ∧ f x ≠ f m:=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (gTF &&& M) k (avMA M A)
def maskList:List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am:ℕ):List ℕ:=maskList INP_ALL am
theorem subRefuteFrom_all {M k:ℕ} (h:SubRefute M k):SubRefuteFrom M INP_ALL k:=h
theorem subRefute_of_all {M k:ℕ} (h:SubRefuteFrom M INP_ALL k):SubRefute M k:=h
theorem avMA_mono {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A, a ∈ A'):avMA M A ⊆ avMA M A':=by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩:=hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A, a ∈ A')
    (h':SubRefuteFrom M A' k):SubRefuteFrom M A k:=
  fun hb => h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k:ℕ} {A A':List ℕ} (h:A.all (fun a => A'.contains a) = true)
    (h':SubRefuteFrom M A' k):SubRefuteFrom M A k:=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L:List ℕ):∀ (am a:ℕ), a ∈ maskList L am → a ∈ L:=by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am:ℕ) {M k:ℕ} (h:SubRefute M k):SubRefuteFrom M (inpA am) k:=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h
theorem ball_full (am:ℕ) {lanes:List (ℕ × ℕ)} (h:∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1):=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def RootFree (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K:ℕ} {A:List ℕ} (h:RootFree M A K []) :
    SubRefuteFrom M A K:=by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
    (hA:A.all (fun a => a == w || A'.contains a) = true)
    (h1:RootFree M A' K req) (h2:RootFree M A K (w :: req)):RootFree M A K req:=by
  intro zs S hle hS hreq hpor
  by_cases hw:w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA:=hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩:=hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb:=List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem
def reqIn (M:ℕ) (req:List ℕ) (l:List W):Bool:=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target:ℕ) (lanes:List (ℕ × ℕ)) (A:List ℕ):List W:=
  let pairs:=mkPairs M target (List.range NM)
  let raw:=(A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (M target ngoal mQ guard binit K:ℕ) (lanes:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let pairs:=mkPairs M target (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq target (Nat.land gTF M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq mQ (2 ^ pairs.length - 1) &&
  Nat.beq guard (pkG lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem transportA (xs:List (ℕ × ℕ)) {M M' k:ℕ} {A A':List ℕ}
    (hM:permGateWord xs M = M')
    (hT:permGateWord xs (gTF &&& M) = gTF &&& M')
    (hA:(avMA M A).image (permGateWord xs) = avMA M' A')
    (h:SubRefuteFrom M' A' k):SubRefuteFrom M A k:=by
  intro hb
  have hb':=permGateWord_build xs M (gTF &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
def checkNodeS (M target ngoal mQ guard binit K:ℕ) (lanes:List (ℕ × ℕ)):Bool:=
  let pairs:=mkPairs M target (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq target (Nat.land gTF M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq mQ (2 ^ pairs.length - 1) &&
  Nat.beq guard (pkG lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal mQ guard binit K:ℕ) (lanes:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeA M target ngoal mQ guard binit K lanes inpw A =
      (checkNodeS M target ngoal mQ guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem dedupNat_mem:∀ (xs acc:List ℕ) (y:ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc:=by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc:acc.contains x = true
    · have hx:x ∈ acc:=List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem dedupNat_nodup:∀ (xs acc:List ℕ), acc.Nodup → (dedupNat xs acc).Nodup:=by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc:acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes:List (ℕ × ℕ)) (w:ℕ):(mkW pairs lanes w).tt = w:=rfl
theorem map_tt_mkW (pairs lanes:List (ℕ × ℕ)) :
    ∀ L:List ℕ, (L.map (mkW pairs lanes)).map W.tt = L:=by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M target:ℕ) (lanes:List (ℕ × ℕ)) (A:List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []:=
  map_tt_mkW _ _ _
theorem checkW_mkW {M:ℕ} {pairs lanes:List (ℕ × ℕ)} {y:ℕ} (hy:Nat.land y M = y)
    (h0:Nat.beq y 0 = false) (h1:Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true:=by
  have e:checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))):=rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M target:ℕ} {lanes:List (ℕ × ℕ)} {A:List ℕ} {w:W}
    (hw:w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false:=by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩:=hw
  have h:=(dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩:=h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeS M target ngoal mQ guard binit K lanes = true) :
    checkNodeA M target ngoal mQ guard binit K lanes (mkInpwA M target lanes A) A = true:=by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x:=ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:SubRefuteFrom M A K) :
    RootFree M A K req:=by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

def unpackSwF:ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)
abbrev unpackSw (h:ℕ):List (ℕ × ℕ):=unpackSwF 96 h

def chkTr (xs:List (ℕ × ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land gTF M)) (Nat.land gTF M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')
theorem transportP (xs:List (ℕ × ℕ)) {M M' k:ℕ} {A A':List ℕ}
    (h:chkTr xs M M' A A' = true) (hs:SubRefuteFrom M' A' k):SubRefuteFrom M A k:=by
  unfold chkTr at h
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b:Bool} (h:(a && b) = true):a = true:=(Bool.and_eq_true a b).mp h |>.1
theorem andR {a b:Bool} (h:(a && b) = true):b = true:=(Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k:ℕ} {A A':List ℕ} (h:A.all (fun a => A'.contains a) = true)
    (hs:SubRefuteFrom M A' k):SubRefuteFrom M A k:=subRefuteFrom_mono h hs

theorem expandR (cell target ngoal mQ guard k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW target s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ guard (k + 2))).all
      (fun (s:St) => !noptF cell target ngoal mQ guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !noptF cell target ngoal mQ guard (k + 3) s.ls s.pz s.ws) = true:=
  expand_refute cell target ngoal mQ guard k L h1 h2
theorem rootFree_reqMono {M K:ℕ} {A req req':List ℕ} (h:req.all (fun r => req'.contains r) = true)
    (h1:RootFree M A K req):RootFree M A K req':=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor
theorem maskList_sublist:∀ (L:List ℕ) (am:ℕ), (maskList L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons₂ x
    · exact (maskList_sublist xs (am / 2)).cons x
lemma inpAll_cell_nodup:(INP_ALL.map (· &&& gMF)).Nodup:=by decide +kernel
def chkKill (Ms Ks K:ℕ) (A:List ℕ):Bool:=
  Nat.beq (Nat.land Ms gMF) Ms && !Nat.beq (Nat.land gTF Ms) 0 &&
  !Nat.beq (Nat.land gTF Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem killP {Ms Ks K m:ℕ} (h:chkKill Ms Ks K (inpA m) = true) (hL:SubRefuteFrom Ms (inpA m) Ks) :
    RootFree gMF (inpA m) K (inpA m):=by
  unfold chkKill at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩:=h
  have hsub:Ms &&& gMF = Ms:=Nat.eq_of_beq_eq_true hsubb
  have ht0:gTF &&& Ms ≠ 0:=fun he => by simp [land_eq, he] at ht0b
  have ht1:gTF &&& Ms ≠ Ms:=fun he => by simp [land_eq, he] at ht1b
  have hlen:K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks:=
    Nat.le_of_ble_eq_true hlenb
  have hcm:∀ u:ℕ, (u &&& gMF) &&& Ms = u &&& Ms:=fun u => by
    rw [Nat.and_assoc, Nat.and_comm gMF Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr:=livePor_to_trace hpor
  have hinv:∀ w ∈ S, inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms):=by
    intro w hw
    have hav:=hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩:=hav
    rw [hcm u]
    by_cases h0:u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1:u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩:=liveTrace_proj_submat (M:=gMF) (M':=Ms)
    (target:=gTF &&& gMF) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard:((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => isFlatOn Ms w = true)).card:=by
    have hsl:(((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& gMF)).Sublist (INP_ALL.map (· &&& gMF)):=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd:=inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f:=(· &&& gMF)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩:=List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩:=List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK:mc ≤ Ks:=by omega
  have hb2:=build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeA M target ngoal mQ guard binit K lanes inpw A = true)
    (hL:∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hR:∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ guard binit K l),
      ∀ zs:List ℕ, zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req:=by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:target ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:target ≠ M:=fun he => by simp [he] at ht1_b
  let pairs:=mkPairs M target (List.range NM)
  have hpairs:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false:=valid_mkPairs M target (List.range NM)
  have hL_props:∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:target &&& p.1 = gTF &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M pairs lanes w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:lanes.getD idx (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:lanes.getD idx (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(binit - sumC l) &&& guard = guard:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < pairs.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ target.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ target.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:target.testBit b = true:=by
                cases h:target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ pairs:=by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ guard binit K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ guard binit K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F:ℕ:=2 ^ (mkPairs gMF gTF (List.range NM)).length - 1
theorem coverTop {K:ℕ} {masks:List ℕ}
    (hcov:(checkNodeS gMF gTF (Nat.xor gMF gTF) m60F 0 0 K [] &&
      (((mkInpwA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all
      (fun (s:St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& gMF)))) = true)
    (every:∀ m ∈ masks, RootFree gMF (inpA m) K (inpA m)):SubRefuteFrom gMF INP_ALL K:=by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩:=hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req:=[]) (checkNodeA_mk (A:=INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl':=List.mem_filter.mp hl
  have hok:okRoot m60F 0 0 K l = true:=((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub:=List.mem_sublists.mp hl'.1
  have hmem:(⟨0, Nat.sub 0 (sumC l), l⟩:St) ∈
      (((mkInpwA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))):=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩:=List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e:l.map W.tt = (inpA m).map (· &&& gMF):=beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx':=hx
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩:=mem_mkInpwA (hlsub.subset hw)
    have htt:w.tt = y &&& gMF:=by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev bank (m a k:Nat):=SubRefuteFrom m (inpA a) k
abbrev root (a:Nat):=RootFree gMF (inpA a) 13 (inpA a)
def cases935:List Nat:=[2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute gMF 13:=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute gMF 13) (C:Circuit) (hF:∀ g ∈ C.gates, okGateN g) (hs:C.size ≤ 13)
    (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6) => (6525897758:ℕ).testBit (6 * u.val + v.val)) C):False:=by
  have hinv:∀ i, inAvailM gMF (avM gMF) (beh X_FULL i):=by
    intro i; by_cases h:i < 12
    · have hm:=List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0:beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1:beh X_FULL i = gMF
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩:=List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin:beh (stepAll C.gates X_FULL) C.output = gTF:=by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:=build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM gMF) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:SubRefute gMF 13) (C:Circuit) (hf:FanInTwo C)
    (_:NestedCover.ReadsBack 12 C)
    (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
      (6525897758:ℕ).testBit (6 * u.val + v.val)) C):14 ≤ C.size:=by
  by_contra h
  exact PEqualNP.Outside.V_meta_125332__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125332__k14_aux
namespace PEqualNP.Outside.V_meta_125332__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E:Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: stepOk (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ stepOk (bopM E) (uopM E) (a.image f) w:=by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E:=by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y:=by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ stepOk (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w:=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [restrict_and,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [restrict_or,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [restrict_xor sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), liveTrace (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ liveTrace (bopM E) (uopM E) y vs (s.image f):=by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [liveTrace]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr:r ⊆ s:=by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=6525897758+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& gMF=gTF) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=6525897758 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=6525897758+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def sFV (Q:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def rFV (Q:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem subRefuteFrom_of_rootFreeV {M K:ℕ} {A:List ℕ} (h:rFV Q M A K []) :
    sFV Q M A K:=by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def checkNodeAV (Q:Nat) (M target ngoal mQ guard binit K:ℕ) (lanes:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let pairs:=mkPairs M target (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq mQ (2 ^ pairs.length - 1) &&
  Nat.beq guard (pkG lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeAV Q M target ngoal mQ guard binit K lanes inpw A = true)
    (hL:∀ p ∈ lanes, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M target ngoal mQ guard K s.ls s.pz s.ws) = true) :
    rFV Q M A K req:=by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:target ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:target ≠ M:=fun he => by simp [he] at ht1_b
  let pairs:=mkPairs M target (List.range NM)
  have hpairs:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false:=valid_mkPairs M target (List.range NM)
  have hL_props:∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:target &&& p.1 = Q &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M pairs lanes w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:lanes.getD idx (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:lanes.getD idx (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(binit - sumC l) &&& guard = guard:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < pairs.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ target.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ target.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:target.testBit b = true:=by
                cases h:target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ pairs:=by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ guard binit K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ guard binit K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1:=noptF_complete (avF:=fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2:=List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal mQ guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nilV (M:ℕ) (p:List W → Bool) (L:List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p:=by
  have h:(fun l => reqIn M [] l && p l) = p:=by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatAV {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    (hchk:checkNodeAV Q M target ngoal mQ guard binit K lanes inpw A = true)
    (hL:∀ p ∈ lanes, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M target ngoal mQ guard K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeV (req:=[]) hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
def checkNodeSV (Q:Nat) (M target ngoal mQ guard binit K:ℕ) (lanes:List (ℕ × ℕ)):Bool:=
  let pairs:=mkPairs M target (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq mQ (2 ^ pairs.length - 1) &&
  Nat.beq guard (pkG lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal mQ guard binit K:ℕ) (lanes:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeAV Q M target ngoal mQ guard binit K lanes inpw A =
      (checkNodeSV Q M target ngoal mQ guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem checkNodeA_mkV {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeSV Q M target ngoal mQ guard binit K lanes = true) :
    checkNodeAV Q M target ngoal mQ guard binit K lanes (mkInpwA M target lanes A) A = true:=by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem ePV {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {A:List ℕ}
    (hchk:checkNodeSV Q M target ngoal mQ guard binit K lanes = true)
    (hL:∀ p ∈ lanes, sFV Q p.1 A (p.2 - 1))
    (hRoots:(((mkInpwA M target lanes A).sublists.filter (okRoot mQ guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M target ngoal mQ guard K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=
  prove_submatAV (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125332__k14_aux
namespace PEqualNP.Outside.V_meta_125332__k14_aux
abbrev V (M T:Nat) (A:List Nat) (k:Nat):=
 ¬build (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool:=
 let f:=permGateWord (unpackSw code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (unpackSw code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop:=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤13 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (13≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkill d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkill,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv:∀ w ∈ U.toFinset, inAvailM m (avMA m U) (w &&& m):=by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=liveTrace_proj_submat sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (build_mono hb (by omega))
lemma extension (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:gMF &&& Ext d=gMF)
    (ok:(inpA a).all (fun w=> f (w &&& gMF) &&& gMF == w &&& gMF)=true)
    (eq: (avMA gMF (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es:S = avMA gMF (inpA a):=by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& gMF=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (livePor_to_trace tr) hok
 have et:gTF &&& gMF=gTF:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125332__k14_aux
namespace PEqualNP.Outside.V_meta_125332__k14_aux
abbrev Entry:=Nat × Nat × List Nat
def validB (M T:Nat) (b:Entry):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ sFV T b.1 b.2.2 b.2.1
def verifyB (M T:Nat) (b:Entry):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(mkPairs m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && checkNodeSV T m t (m ^^^ t) q 0 0 k [] &&
 (((mkInpwA m t [] b.2.2).sublists.filter (okRoot q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !noptF m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:Entry} (h:verifyB M T b=true):validB M T b:=by
 simp only [verifyB,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,ePV hk ball_nil hv⟩
def evB (b:Entry) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (isFlatOn b.1)).length)) &&
 words.all (fun x=>isFlatOn b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → liveTrace (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:Entry} (h:validB M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,inAvailM b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (isFlatOn_iff _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (isFlatOn b.1)).toFinset=xs.toFinset.filter (fun w=>isFlatOn b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (isFlatOn b.1))
  change (xs.filter (isFlatOn b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=liveTrace_proj_submat hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (build_mono hv (by omega))
inductive TreeB where
| leaf:Entry → TreeB
| branch:Nat → TreeB → TreeB → TreeB
def treeOK (M T:Nat):TreeB → Bool
| .leaf b => verifyB M T b
| .branch _ l r => treeOK M T l && treeOK M T r
def pickB (x:Nat):TreeB → Entry
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then pickB x l else pickB x r
lemma goodPick {M T} (t:TreeB) (x:Nat) (h:treeOK M T t=true):validB M T (pickB x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [treeOK,Bool.and_eq_true] at h
  simp only [pickB];split
  · exact il h.1
  · exact ir h.2
def selectB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=> if x=0 then false else evB (pickB x t) k ws
lemma safePick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (selectB t key):=by
 intro k ws zs nd tr hl
 unfold selectB
 rw [st_eq]
 split
 · rfl
 · exact safeB (goodPick t _ h) k ws zs nd tr hl
def packedB (rep mask p q r s lb:Nat) (k:Nat) (ws:List W):Nat:=
 stT (Nat.shiftLeft rep 39) fun hi=>
 stT (Nat.shiftLeft rep 10) fun gate=>
 Nat.land gate (List.rec (motive:=fun _=>Nat)
   (Nat.add lb (Nat.mul rep (Nat.sub 1024 k)))
   (fun w _ prev =>
    stT (Nat.land mask (Nat.mul w.tt rep)) fun v=>
    stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
    stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun allowed=>
    Nat.sub (Nat.add prev (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor flat allowed))) 34)) ws)
def listB:TreeB → List Entry
 | .leaf x => [x]
 | .branch _ a b => listB a ++ listB b
def packB (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def marker (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>
 stT (packB (fun b=>b.2.1) a) fun k=>packedB rep m p q r s k
def vetoF (f:Nat → List W → Bool) (cell target ngoal mQ guard:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (stepF cell target mQ guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target:ℕ} {avF:ℕ → Finset ℕ} {pairs:List (ℕ × ℕ)} {lanes:List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0:target ≠ 0) (ht1:target ≠ M)
    (hp:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok:∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avF p.1)) :
    ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avF lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (pkG lanes.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
    simp [vetoF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (stepF M target (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)
          (vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (livePor_to_trace hpor) hle]
        dsimp only
        have hst:=stepF_eq M target (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)
          (vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (pkG lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg:ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk:checkNodeAV Q M target ngoal mQ guard binit K lanes inpw A = true)
    (hL:∀ p ∈ lanes, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩:St))).all
      (fun (s:St) => !vetoF f M target ngoal mQ guard K s.ls s.pz s.ws) = true) :
    rFV Q M A K req:=by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:target ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:target ≠ M:=fun he => by simp [he] at ht1_b
  let pairs:=mkPairs M target (List.range NM)
  have hpairs:∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false:=valid_mkPairs M target (List.range NM)
  have hL_props:∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:target &&& p.1 = Q &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M pairs lanes w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:lanes.getD idx (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:lanes.getD idx (0, 0) ∈ lanes:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(binit - sumC l) &&& guard = guard:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < pairs.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ target.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ target.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:target.testBit b = true:=by
                cases h:target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ pairs:=by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ guard binit K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ guard binit K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1:=vetoF_complete (avF:=fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2:=List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vetoF f M target ngoal mQ guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk:checkNodeAV Q M target ngoal mQ guard binit K lanes inpw A = true)
    (hL:∀ p ∈ lanes, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩:St))).all
      (fun (s:St) => !vetoF f M target ngoal mQ guard K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeVX (req:=[]) safe hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
theorem ePX {M target ngoal mQ guard binit K:ℕ} {lanes:List (ℕ × ℕ)} {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk:checkNodeSV Q M target ngoal mQ guard binit K lanes = true)
    (hL:∀ p ∈ lanes, sFV Q p.1 A (p.2 - 1))
    (hRoots:(((mkInpwA M target lanes A).sublists.filter (okRoot mQ guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩:St))).all
      (fun (s:St) => !vetoF f M target ngoal mQ guard K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=
  prove_submatAVX safe (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125332__k14_aux
namespace PEqualNP.Outside.V_meta_125332__k14_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (13≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
abbrev qa0:List Nat:=[31,992,31744,1015808,67650,135300,270600,541200]
abbrev qa1:List Nat:=[31,31744,1015808,32505856,2164802,4329604,8659208,17318416]
abbrev qa2:List Nat:=[15,240,3840,61440,8738,17476,34952]
abbrev qa3:List Nat:=[15,240,3840,8738,17476,34952]
abbrev qa4:List Nat:=[31,1040188384,31744,1041203200,34636833,69273666,277094664,554189328]
abbrev qa5:List Nat:=[56,448,3584,1170,2340]
abbrev qa6:List Nat:=[15,240,61440,4369,8738,17476]
abbrev qa7:List Nat:=[56,448,73,146]
abbrev qa8:List Nat:=[240,3840,61440,8738,17476,34952]
abbrev qa9:List Nat:=[15,240,61440,8738,17476,34952]
abbrev qa10:List Nat:=[15,3840,546,1092,2184]
abbrev qa11:List Nat:=[56,448,146,292]
abbrev qa12:List Nat:=[7,56,448,146,292]
abbrev qa13:List Nat:=[15,240,3840,546,1092,2184]
abbrev qa14:List Nat:=[4032,258048,16515072,532610,1065220,2130440,4260880,8521760]
abbrev qa15:List Nat:=[15,15728880,3840,15790080,1118481,4473924,8947848]
abbrev qa16:List Nat:=[2432714754,1644200065,8590004996,34362369040,9830496,17213431846,34519155200,8591523849,5370808640,2151874704]
abbrev qa17:List Nat:=[7,504,4032,4681,18724]
abbrev qa18:List Nat:=[7,448,3584,585,1170]
abbrev qa19:List Nat:=[31,992,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa20:List Nat:=[15,4080,65280,69905,139810,559240]
abbrev qa21:List Nat:=[15,240,61440,4369,17476,34952]
abbrev qa22:List Nat:=[31,31744,2114,4228,8456,16912]
abbrev qa23:List Nat:=[15,240,3840,61440,139810,279620,559240]
abbrev qa24:List Nat:=[63,258048,16515072,1056964608,34087042,68174084,136348168,272696336,545392672]
abbrev qa25:List Nat:=[31,992,31744,67650,135300,270600,541200]
abbrev qa26:List Nat:=[31,992,31744,33825,67650,270600,541200]
abbrev qa27:List Nat:=[15,240,3840,61440,69905,279620,559240]
abbrev qa28:List Nat:=[240,3840,546,1092,2184]
abbrev qa29:List Nat:=[7,56,3584,1170,2340]
abbrev qa30:List Nat:=[7,56,448,3584,1170,2340]
abbrev qa31:List Nat:=[31,992,31744,2114,4228,8456,16912]
abbrev qa32:List Nat:=[240,3840,61440,4369,17476,34952]
abbrev qa33:List Nat:=[15,240,3840,4369,8738,34952]
abbrev qa34:List Nat:=[15,240,3840,983040,139810,279620,559240]
abbrev qa35:List Nat:=[7,448,73,146]
abbrev qa36:List Nat:=[15,3840,273,1092,2184]
abbrev qa37:List Nat:=[7,56,448,1170,2340]
abbrev qa38:List Nat:=[7,448,146,292]
abbrev qa39:List Nat:=[7,448,3584,1170,2340]
abbrev qa40:List Nat:=[12,48,42]
abbrev qa41:List Nat:=[15,240,3840,61440,4369,17476,34952]
abbrev qa42:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa43:List Nat:=[63,4032,258048,532610,1065220,2130440,4260880,8521760]
abbrev qa44:List Nat:=[63,7,73,292]
abbrev qa45:List Nat:=[15,61680,61440,4369,8738,34952]
abbrev qa46:List Nat:=[15,3840,61440,8738,17476,34952]
abbrev qa47:List Nat:=[31,992,31744,1015808,2164802,4329604,8659208,17318416]
abbrev qa48:List Nat:=[15,240,546,1092,2184]
abbrev qa49:List Nat:=[7,56,448,73,292]
abbrev qa50:List Nat:=[15,240,3840,983040,69905,279620,559240]
abbrev qa51:List Nat:=[3,60,240,682]
abbrev qa52:List Nat:=[571736200,8554544,201335105,6817282,436207650,75563528,18383104,541196356,2113681]
abbrev qa53:List Nat:=[3,48,192,85]
abbrev qa54:List Nat:=[56,448,3584,585,2340]
abbrev qa55:List Nat:=[63,258048,16515072,1056964608,17043521,34087042,68174084,272696336,545392672]
abbrev qa56:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev qa57:List Nat:=[992,31744,2114,4228,8456,16912]
abbrev qa58:List Nat:=[63,4032,258048,1056964608,34087042,68174084,136348168,272696336,545392672]
abbrev qa59:List Nat:=[15,240,3840,4369,8738,17476]
abbrev qa60:List Nat:=[7,56,448,28672,9362,18724]
abbrev qa61:List Nat:=[63,504,585,2340]
abbrev qa62:List Nat:=[983055,240,986880,69905,279620,559240]
abbrev qa63:List Nat:=[7,3640,3584,585,2340]
abbrev qa64:List Nat:=[56,448,3584,585,1170]
abbrev qa65:List Nat:=[56,448,73,146,292]
abbrev qa66:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
abbrev qa67:List Nat:=[7,56,448,585,1170,2340]
abbrev qa68:List Nat:=[3,12,48,42]
abbrev qa69:List Nat:=[7,56,73,146]
abbrev qa70:List Nat:=[240,3840,273,546,1092]
abbrev qa71:List Nat:=[15,3840,273,546,1092]
abbrev qa72:List Nat:=[15,240,3840,4369,17476,34952]
abbrev qa73:List Nat:=[31,31744,1015808,67650,135300,270600,541200]
abbrev qa74:List Nat:=[7,504,4032,9362,18724]
abbrev qa75:List Nat:=[255,15,273,1092,2184]
abbrev qa76:List Nat:=[61455,240,61440,4369,17476,34952]
abbrev qa77:List Nat:=[1015839,992,1015808,33825,67650,270600,541200]
abbrev qa78:List Nat:=[56,448,73,292]
abbrev qa79:List Nat:=[15,240,61440,4369,8738,34952]
abbrev qa80:List Nat:=[7,56,73,146,292]
abbrev qa81:List Nat:=[7,56,448,3584,585,2340]
abbrev qa82:List Nat:=[63,448,7,585,2340]
abbrev qa83:List Nat:=[7,504,448,585,2340]
abbrev qa84:List Nat:=[7,229432,448,232960,74898,149796]
abbrev qa85:List Nat:=[31,992,1015808,67650,135300,270600,541200]
abbrev qa86:List Nat:=[240,3840,61440,4369,8738,17476]
abbrev qa87:List Nat:=[31,31744,1015808,33825,67650,270600,541200]
abbrev qa88:List Nat:=[15,240,3840,273,1092,2184]
abbrev qa89:List Nat:=[7,56,448,73,146,292]
abbrev qa90:List Nat:=[15,240,3840,273,546,1092,2184]
abbrev qa91:List Nat:=[15,240,273,546,2184]
abbrev qa92:List Nat:=[61455,61680,4369,8738,34952]
abbrev qa93:List Nat:=[7,3640,3584,585,1170]
abbrev qa94:List Nat:=[15,983280,986880,69905,139810,559240]
abbrev qa95:List Nat:=[3855,3840,273,546,2184]
abbrev qa96:List Nat:=[32505887,992,32537600,1082401,2164802,8659208,17318416]
abbrev qa97:List Nat:=[61455,240,61440,4369,8738,34952]
abbrev qa98:List Nat:=[7,504,4032,4681,9362]
abbrev qa99:List Nat:=[255,4080,4369,8738,34952]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=1073741823
abbrev qn2:Nat:=68719476735
abbrev qn3:Nat:=34359738367
abbrev qn4:Nat:=622732125
abbrev qn5:Nat:=34905131040
abbrev qn6:Nat:=9223372036854775807
abbrev qn7:Nat:=35595512754
abbrev qn8:Nat:=134225921
abbrev qn9:Nat:=2233928386592
abbrev qn10:Nat:=137438957504
abbrev qn11:Nat:=2456721296432
abbrev qn12:Nat:=67645734912
abbrev qn13:Nat:=1090785345
abbrev qn14:Nat:=2181570690
abbrev qn15:Nat:=4363141380
abbrev qn16:Nat:=79228162514264337593543950335
abbrev qn17:Nat:=17452565520
abbrev qn18:Nat:=1056964608
abbrev qn19:Nat:=69810262081
abbrev qn20:Nat:=139620524162
abbrev qn21:Nat:=279241048324
abbrev qn22:Nat:=8726282760
abbrev qn23:Nat:=1116964193296
abbrev qn24:Nat:=68719476799
abbrev qn25:Nat:=274878164992
abbrev qn26:Nat:=549772328960
abbrev qn27:Nat:=1100568592384
abbrev qn28:Nat:=2266668990464
abbrev qn29:Nat:=50163878830
abbrev qn30:Nat:=5368711168
abbrev qn31:Nat:=18446744073709551615
abbrev qn32:Nat:=558482096648
abbrev qn33:Nat:=1243460141056
abbrev qn34:Nat:=1152921504606846975
abbrev qn35:Nat:=2267742735376
abbrev qn36:Nat:=2617782591872
abbrev qn37:Nat:=2553358098442
abbrev qn38:Nat:=1267650600228229401496703205375
abbrev qn39:Nat:=57982283136
abbrev qn40:Nat:=18014398509481983
abbrev qn41:Nat:=2931315179562
abbrev qn42:Nat:=2405190863040
abbrev qn43:Nat:=142971416741920
abbrev qn44:Nat:=3060173250560
abbrev qn45:Nat:=2415919104650
abbrev qn46:Nat:=2199023258640
abbrev qn47:Nat:=1306475367472
abbrev qn48:Nat:=1168231107600
abbrev qn49:Nat:=3378159550474
abbrev qn50:Nat:=1305770721670
abbrev qn51:Nat:=3075209363456
abbrev qn52:Nat:=2199035904000
abbrev qn53:Nat:=2669322399104
abbrev qn54:Nat:=53919893334301279589334030174039261347274288845081144962207220498431
abbrev qn55:Nat:=72057594037927935
abbrev qn56:Nat:=2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575
abbrev qn57:Nat:=585610922974906400
abbrev qn58:Nat:=633825300114114700748351602687
abbrev qn59:Nat:=1427247692705959881058285969449495136382746623
abbrev qn60:Nat:=91343852333181432387730302044767688728495783935
abbrev qn61:Nat:=3369993333393829974333376885877453834204643052817571560137951281151
abbrev qn62:Nat:=11150372599265311570767859136324180752990207
def cvC (d:Nat) (U:List Nat) (L:List CellC):Bool:=
 L.all (chkC d U) && (List.range (2^d)).all (fun j=>L.any (fun b=>Y j &&& b.1 == b.2.1))
lemma coverC {d:Nat} {U:List Nat} {L:List CellC}
 (h:cvC d U L=true) (hs:∀b∈L,V b.1 b.2.1 U b.2.2):
 ∀j∈List.range (2^d),Cut d j U:=by
 simp only [cvC,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
 intro j hj
 obtain ⟨b,hb,eq⟩:=h.2 j hj
 have ok:=h.1 b hb
 apply vcut (m:=b.1) (k:=b.2.2)
 · unfold vkill;rw [eq];exact ok
 · rw [eq];exact hs b hb
lemma subroot {a z:Nat} (hh:(inpA a).all (fun x=>(inpA z).contains x)=true)
 (hb:bank gMF z 13):root a:=rootFree_of_subRefuteFrom _ (subRefuteFrom_mono hh hb)
lemma vlow {m t k n:Nat} {A:List Nat} (h:V m t A n) (le:k≤n):V m t A k:=
 fun x=>h (build_mono x le)
lemma trC (i:Nat) {M T M' T' k} {A A'} (h:V M' T' A' k) (e:vt i M M' T T' A A'=true):
 V M T A k:=vtr i e h
def allowedB (x:Nat):List Nat → Bool:=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):allowedB x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (allowedB x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool:=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (allowedB x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (isFlatOn m)).length ∧
 (ws.map W.tt).all (fun x=>isFlatOn m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (allowedB x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [st_eq,land_eq] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=isFlatOn m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [orB_eq,isFlatOn]
   rw [hh,allowedBeq] at h
   cases hf:isFlatOn m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def speedB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=pickB x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma speedPick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (speedB t key):=by
 intro k ws zs nd tr hl
 unfold speedB
 rw [st_eq]
 cases Nat.beq (key k ws) 0
 · let b:=pickB (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packB (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
abbrev us3071:List Nat:=[63,4032,258048,16515072, qn18, qn12, qn19, qn20, qn21, qn32, qn9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0:V 15 9 [12,5] 3:=ePV (Q:=9) (M:=15) (A:=[12,5]) (K:=3) (target:=9) (ngoal:=6) (mQ:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z1:V 27 17 qa78 3:=trC 0x104103 z0 (by decide +kernel)
lemma z2:V 195 129 qa78 3:=trC 0x1c4183 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3:V 511 177 qa78 6:=ePV (Q:=177) (M:=511) (A:=qa78) (K:=6) (target:=177) (ngoal:=334) (mQ:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(27,4),(195,4)]) (by decide +kernel) (bc z1 (bc z2 ball_nil)) (by decide +kernel)
lemma z4:V 3367254563904 68719545344 us3071 6:=trC 0xa02408285901307304a434492c6 z3 (by decide +kernel)
lemma z5:V 3489661132800 2338609758208 us3071 6:=trC 0xa02a489454014473448838c97c6 z3 (by decide +kernel)
lemma z6:V 3435974041650 2199023321106 us3071 6:=trC 0xa02408a41447144943349a06 z3 (by decide +kernel)
lemma z7:V 3435974044800 137439022080 us3071 6:=trC 0xa02408285941347404a434492c6 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z8:V 15 6 [12,5] 3:=ePV (Q:=6) (M:=15) (A:=[12,5]) (K:=3) (target:=6) (ngoal:=9) (mQ:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z9:V 325 68 qa7 3:=trC 0x82204183 z8 (by decide +kernel)
lemma z10:V 390 132 qa7 3:=trC 0x820812041c3 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z11:V 511 244 qa7 6:=ePV (Q:=244) (M:=511) (A:=qa7) (K:=6) (target:=244) (ngoal:=267) (mQ:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(325,4),(390,4)]) (by decide +kernel) (bc z9 (bc z10 ball_nil)) (by decide +kernel)
lemma z12:V 1535450898432 1105954160640 us3071 6:=trC 0xa038894069417c7344982808385 z11 (by decide +kernel)
lemma z13:V 1535819907072 qn33 us3071 6:=trC 0xa039899467016876448828087c5 z11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z14:V 63 27 [12,48,21] 4:=ePV (Q:=27) (M:=63) (A:=[12,48,21]) (K:=4) (target:=27) (ngoal:=36) (mQ:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z15:V 438 166 qa7 4:=trC 0x822062040811c51c3 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z16:V 511 230 qa7 6:=ePV (Q:=230) (M:=511) (A:=qa7) (K:=6) (target:=230) (ngoal:=281) (mQ:=qn0) (guard:=2080) (binit:=2146) (lanes:=[(325,4),(438,5)]) (by decide +kernel) (bc z9 (bc z15 ball_nil)) (by decide +kernel)
lemma z17:V 1535450809728 1380831986688 us3071 6:=trC 0xa038892869417c71c4982808885 z16 (by decide +kernel)
lemma z18:V 207 78 qa53 4:=trC 0xc21c6081185 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z19:V 255 78 qa53 5:=ePV (Q:=78) (M:=255) (A:=qa53) (K:=5) (target:=78) (ngoal:=177) (mQ:=65535) (guard:=32) (binit:=32) (lanes:=[(207,5)]) (by decide +kernel) (bc z18 ball_nil) (by decide +kernel)
lemma z20:V 2925 556 qa18 5:=trC 0x1442062c8082203185247 z19 (by decide +kernel)
lemma z21:V 63 30 qa53 4:=trC 0xc2081 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22:V 255 94 qa53 5:=ePV (Q:=94) (M:=255) (A:=qa53) (K:=5) (target:=94) (ngoal:=161) (mQ:=32767) (guard:=32) (binit:=32) (lanes:=[(63,5)]) (by decide +kernel) (bc z21 ball_nil) (by decide +kernel)
lemma z23:V 3510 1204 qa18 5:=trC 0x1442062c80821032c52872c1 z22 (by decide +kernel)
lemma z24:V 438 180 qa35 4:=trC 0x1422060841011c5203 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z25:V 511 188 qa35 5:=ePV (Q:=188) (M:=511) (A:=qa35) (K:=5) (target:=188) (ngoal:=323) (mQ:=qn0) (guard:=32) (binit:=32) (lanes:=[(438,5)]) (by decide +kernel) (bc z24 ball_nil) (by decide +kernel)
lemma z26:V 511 188 qa18 5:=trC 0x0 z25 (by decide +kernel)
lemma z27:V 365 108 qa35 4:=trC 0x142206084081185 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z28:V 511 252 qa35 5:=ePV (Q:=252) (M:=511) (A:=qa35) (K:=5) (target:=252) (ngoal:=259) (mQ:=262143) (guard:=32) (binit:=32) (lanes:=[(365,5)]) (by decide +kernel) (bc z27 ball_nil) (by decide +kernel)
lemma z29:V 3647 1596 qa18 5:=trC 0x2c9247288 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z30:V 4095 1724 qa18 7:=ePV (Q:=1724) (M:=4095) (A:=qa18) (K:=7) (target:=1724) (ngoal:=2371) (mQ:=qn3) (guard:=8521760) (binit:=8788065) (lanes:=[(2925,6),(3510,6),(511,6),(3647,6)]) (by decide +kernel) (bc z20 (bc z23 (bc z26 (bc z29 ball_nil)))) (by decide +kernel)
lemma z31:V 1535819908480 1518338049024 us3071 7:=trC 0xa0670988c2839446477ca1c198568880b702 z30 (by decide +kernel)
lemma z32:V 3848290930176 549755882496 us3071 6:=trC 0xa024082859c13c7244a434492c6 z3 (by decide +kernel)
lemma z33:V 54 34 qa7 3:=trC 0x82081144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z34:V 511 226 qa7 6:=ePV (Q:=226) (M:=511) (A:=qa7) (K:=6) (target:=226) (ngoal:=285) (mQ:=qn0) (guard:=32) (binit:=34) (lanes:=[(54,4)]) (by decide +kernel) (bc z33 ball_nil) (by decide +kernel)
lemma z35:V 1535450809728 281320358912 us3071 6:=trC 0xa038892869417c71c4982808885 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z36:V 4095 1952 qa64 7:=ePV (Q:=1952) (M:=4095) (A:=qa64) (K:=7) (target:=1952) (ngoal:=2143) (mQ:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z37:V 1535450899840 6442533888 us3071 7:=trC 0xa0388c2864099417ca1c434798280b405388 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071:root 3071:=extension 3071 6 us3071 (fun w:Nat=>if w=qn13 then qn19 else if w=qn14 then qn20 else if w=qn15 then qn21 else if w=qn22 then qn32 else if w=qn5 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3367254563904,68719545344,6),(3489661132800,2338609758208,6),(3435974041650,2199023321106,6),(3435974044800,137439022080,6),(1535450898432,1105954160640,6),(1535819907072, qn33,6),(1535450809728,1380831986688,6),(1535819908480,1518338049024,7),(3848290930176,549755882496,6),(1535450809728,281320358912,6),(1535450899840,6442533888,7)]) (by decide +kernel) (bc z4 (bc z5 (bc z6 (bc z7 (bc z12 (bc z13 (bc z17 (bc z31 (bc z32 (bc z35 (bc z37 ball_nil))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072, qn18, qn12, qn19, qn20, qn21, qn23, qn9]
lemma z38:V 2817509296704 68729964544 us3583 6:=trC 0x9c3a499062412c72c45425c8485 z34 (by decide +kernel)
lemma z39:V 2817509296704 618485778432 us3583 6:=trC 0x9c3a499062412c72c45425c8485 z16 (by decide +kernel)
lemma z40:V 3848290930176 2748779138048 us3583 6:=trC 0x9c3a09a463c14074442422882c5 z11 (by decide +kernel)
lemma z41:V 3023657156652 2199023271948 us3583 6:=trC 0x9c3989a463c13874444429c8a45 z34 (by decide +kernel)
lemma z42:V 1954210234368 1653562490880 us3583 6:=trC 0x9c3989a068418078843c2388405 z11 (by decide +kernel)
lemma z43:V 3848290926648 2199023321112 us3583 6:=trC 0x9c3a09a463c1407444442108a45 z34 (by decide +kernel)
lemma z44:V 3848290700856 549755816984 us3583 6:=trC 0x9c32490c6a412c7a02288 z11 (by decide +kernel)
lemma z45:V qn41 2201170739210 us3583 6:=trC 0x9c3949a468417c78c48c28c8a45 z34 (by decide +kernel)
lemma z46:V qn41 2750926553098 us3583 6:=trC 0x9c3949a468417c78c48c28c8a45 z16 (by decide +kernel)
lemma z47:V 2061584426880 412316943360 us3583 7:=trC 0x9c3a0c94698924128a1c49873c240b345388 z36 (by decide +kernel)
lemma z48:V 2094299873280 qn33 us3583 7:=trC 0x9c398ca069496c168a70464784280b8857c8 z36 (by decide +kernel)
lemma z49:V 2817498548841 2267742734344 us3583 6:=trC 0x9c2908a450c10c71442431492c6 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z50:V 63 19 [12,48,21] 3:=ePV (Q:=19) (M:=63) (A:=[12,48,21]) (K:=3) (target:=19) (ngoal:=44) (mQ:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z51:V 219 67 qa54 3:=trC 0x1041c6103185 z50 (by decide +kernel)
lemma z52:V 1563 515 qa54 3:=trC 0x104286103245 z50 (by decide +kernel)
lemma z53:V 3126 38 qa54 3:=trC 0x2841060812c3 z50 (by decide +kernel)
lemma z54:V 3462 262 qa54 3:=trC 0x2841c60812c3205 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z55:V 4095 871 qa54 7:=ePV (Q:=871) (M:=4095) (A:=qa54) (K:=7) (target:=871) (ngoal:=3224) (mQ:=qn3) (guard:=8521760) (binit:=9320675) (lanes:=[(219,4),(1563,4),(3126,4),(3462,4)]) (by decide +kernel) (bc z51 (bc z52 (bc z53 (bc z54 ball_nil)))) (by decide +kernel)
lemma z56:V 1954210236160 1928440398848 us3583 7:=trC 0x9c224584b3c898120480a387a0384688c409 z55 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z57:V 511 386 [7,448,73,292] 4:=ePV (Q:=386) (M:=511) (A:=[7,448,73,292]) (K:=4) (target:=386) (ngoal:=125) (mQ:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z58:V 56589 49156 qa79 4:=trC 0x2850823882043072c62033c9 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z59:V 511 99 [7,56,73,292] 5:=ePV (Q:=99) (M:=511) (A:=[7,56,73,292]) (K:=5) (target:=99) (ngoal:=412) (mQ:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z60:V 3822 646 qa79 5:=trC 0x2882c9247245286284082283281 z59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61:V 65535 57990 qa79 8:=ePV (Q:=57990) (M:=65535) (A:=qa79) (K:=8) (target:=57990) (ngoal:=7545) (mQ:=qn6) (guard:=2080) (binit:=2211) (lanes:=[(56589,5),(3822,6)]) (by decide +kernel) (bc z58 (bc z60 ball_nil)) (by decide +kernel)
lemma z62:V 3092388252525 274889443340 us3583 8:=trC 0x9cb2470c354f90924548da4ca481445d098a90690250e z61 (by decide +kernel)
lemma z63:V 2954948774635 137449965578 us3583 8:=trC 0x9cb2470c354f90924548da4ca481445d094aa464ce z61 (by decide +kernel)
lemma z64:V 2570 2050 qa21 3:=trC 0x2422c1244243 z0 (by decide +kernel)
lemma z65:V 30576 1344 qa21 4:=trC 0x245202288344301387243389 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z66:V 65535 3399 qa21 8:=ePV (Q:=3399) (M:=65535) (A:=qa21) (K:=8) (target:=3399) (ngoal:=62136) (mQ:=qn6) (guard:=2080) (binit:=2276) (lanes:=[(2570,4),(30576,5)]) (by decide +kernel) (bc z64 (bc z65 ball_nil)) (by decide +kernel)
lemma z67:V 3986702966842 3435973902362 us3583 8:=trC 0x9caa4c949a0b6ce75064d70f7464486c54070c27447416c3 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z68:V 15 6 [12,5,10] 3:=ePV (Q:=6) (M:=15) (A:=[12,5,10]) (K:=3) (target:=6) (ngoal:=9) (mQ:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z69:V 325 68 qa65 3:=trC 0x82183204 z68 (by decide +kernel)
lemma z70:V 54 20 qa65 3:=trC 0x41082103144 z68 (by decide +kernel)
lemma z71:V 390 132 qa65 3:=trC 0x410821c3204 z68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z72:V 511 212 qa65 6:=ePV (Q:=212) (M:=511) (A:=qa65) (K:=6) (target:=212) (ngoal:=299) (mQ:=qn0) (guard:=133152) (binit:=141474) (lanes:=[(325,4),(54,4),(390,4)]) (by decide +kernel) (bc z69 (bc z70 (bc z71 ball_nil))) (by decide +kernel)
lemma z73:V 374867328 101712896 qa55 6:=trC 0x1c12022834c4505586647688709 z72 (by decide +kernel)
lemma z74:V 26425 24584 qa66 4:=trC 0x2050c2348144287246203389 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z75:V 511 208 qa7 3:=ePV (Q:=208) (M:=511) (A:=qa7) (K:=3) (target:=208) (ngoal:=303) (mQ:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z76:V 4039 1664 qa64 3:=trC 0x2061841c52c9247288 z75 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z77:V 4095 1720 qa64 4:=ePV (Q:=1720) (M:=4095) (A:=qa64) (K:=4) (target:=1720) (ngoal:=2375) (mQ:=qn2) (guard:=32) (binit:=32) (lanes:=[(4039,4)]) (by decide +kernel) (bc z76 ball_nil) (by decide +kernel)
lemma z78:V 61166 25824 qa86 4:=trC 0xc32c93cc1c604124734a1c41c228838b345 z77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z79:V 65535 25824 qa86 6:=ePV (Q:=25824) (M:=65535) (A:=qa86) (K:=6) (target:=25824) (ngoal:=39711) (mQ:=qn34) (guard:=32) (binit:=33) (lanes:=[(61166,5)]) (by decide +kernel) (bc z78 ball_nil) (by decide +kernel)
lemma z80:V 16236000 6436864 qa66 6:=trC 0x20448c5d03481415c950d28518240a54e48654344b58f507 z79 (by decide +kernel)
lemma z81:V 32441310 6422542 qa66 6:=trC 0x20448c5d02082414c960d18240a54e1864c344b58f4c7 z79 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z82:V 33554431 6453262 qa66 9:=ePV (Q:=6453262) (M:=33554431) (A:=qa66) (K:=9) (target:=6453262) (ngoal:=27101169) (mQ:=qn59) (guard:=133152) (binit:=141476) (lanes:=[(26425,5),(16236000,7),(32441310,7)]) (by decide +kernel) (bc z74 (bc z80 (bc z81 ball_nil))) (by decide +kernel)
lemma z83:V 801045487 101900302 qa55 9:=trC 0x2495536d83ce18655061530b2ca6d475918544f1c76d165664c64875269774d z82 (by decide +kernel)
lemma z84:V 3003 2562 qa36 4:=trC 0x1452481442072462432c9 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z85:V 4095 3654 qa36 5:=ePV (Q:=3654) (M:=4095) (A:=qa36) (K:=5) (target:=3654) (ngoal:=441) (mQ:=qn2) (guard:=32) (binit:=32) (lanes:=[(3003,5)]) (by decide +kernel) (bc z84 ball_nil) (by decide +kernel)
lemma z86:V 30653 28940 qa87 5:=trC 0x1c61c524820708224424330a28938c34b z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z87:V qn0 96526 qa87 8:=ePV (Q:=96526) (M:=qn0) (A:=qa87) (K:=8) (target:=96526) (ngoal:=952049) (mQ:=qn58) (guard:=32) (binit:=34) (lanes:=[(30653,6)]) (by decide +kernel) (bc z86 ball_nil) (by decide +kernel)
lemma z88:V 990101243 33793050 qa55 8:=trC 0x2481862ca2c72896d26107546517130c32c52c460d60b6cf34c64e z87 (by decide +kernel)
lemma z89:V 16244605 1295388 qa55 8:=trC 0x2481862ca2072895524905d45115930c32850c228458d58b54f54c50e z87 (by decide +kernel)
def tc90:TreeB:=(.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (639275392,6,[167936,34078848,68157696,637665280,639242240])) (.leaf (509085440,6,[5767168,34078720,68157696,274203648,503316480]))) (.branch 120 (.leaf (766958400,4,[49920,184320,28577856,68174080,763496448])) (.branch 160 (.leaf (766958400,4,[49920,184320,68174080,548800512,755241024])) (.leaf (503842560,6,[524288,34078720,67109120,268436480,503840768]))))) (.branch 280 (.branch 240 (.leaf (301991040,3,[268436480,301989888])) (.leaf (537039368,3,[33288,167936,537001984,537001992]))) (.branch 320 (.leaf (5244160,3,[4195328,5242880])) (.branch 360 (.leaf (168296456,3,[524288,34078720,167772160])) (.leaf (1039654720,6,[249856,68174080,552994816,1023676480,1027937344])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (460064448,5,[23855168,57409728,272630784,452984832])) (.leaf (15978300,6,[60,1065220,4441104,8521760,15728640]))) (.branch 520 (.leaf (537040384,4,[167936,537001984,537003008,537006080])) (.branch 560 (.leaf (440436352,6,[32768,4194304,4228736,33554560,272630784])) (.leaf (988286592,5,[272630784,552077312,585631872,973078528]))))) (.branch 720 (.branch 640 (.leaf (511182750,6,[7864320,34078850,68157700,238551936,503316480])) (.branch 680 (.leaf (10652200,4,[40,8521760,10485760,10649600])) (.leaf (604148224,3,[167936,67142144,604110848,604110848])))) (.branch 760 (.leaf (1039654720,6,[249856,32772160,68174080,1031931904,1036192768])) (.branch 800 (.leaf (766958445,6,[184320,68174084,545392672,755241069,766775361])) (.leaf (1039654720,6,[32772160,33017920,68174080,272696320,1031931904])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc90:treeOK qn1 101966878 tc90=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z90:V qn1 101966878 qa55 11:=ePX (Q:=101966878) (M:=qn1) (A:=qa55) (K:=11) (target:=101966878) (ngoal:=971774945) (mQ:=qn61) (guard:=8521760) (binit:=9054308) (lanes:=[(374867328,7),(801045487,10),(990101243,9),(16244605,9)]) (speedPick (marker5 tc90) oc90) (by decide +kernel) (bc z73 (bc z83 (bc z88 (bc z89 ball_nil)))) (by decide +kernel)
lemma z91:V 4398046249023 1106037440542 us3583 11:=trC 0x9ca907a4c948989a0b6d661375865469571785c7998de7da81b89d85078d8d27ce80f891 z90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z92:V 4095 179 qa37 6:=ePV (Q:=179) (M:=4095) (A:=qa37) (K:=6) (target:=179) (ngoal:=3916) (mQ:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z93:V 921326 1222 qa27 6:=trC 0x44a4471440414cc4c91c61c348b488445482 z92 (by decide +kernel)
def tc94:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (329536,3,[1792,65856,263232])) (.branch 80 (.leaf (264016,3,[80,272,1792,263232])) (.leaf (333568,3,[1792,69888,267264])))) (.branch 160 (.leaf (170,3,[10,136])) (.branch 200 (.leaf (209667,4,[768,771,12288,69889])) (.leaf (87808,3,[1792,17408,20480,69888]))))) (.branch 360 (.branch 280 (.leaf (790190,6,[14,160,3584,263172,789644])) (.branch 320 (.leaf (329536,3,[1792,65856,263232,327744])) (.leaf (921326,6,[14,224,3584,263236,528008])))) (.branch 400 (.leaf (921326,6,[224,3584,3598,263236,526472])) (.branch 440 (.leaf (329536,3,[1792,65856,263232,263680])) (.leaf (262382,4,[14,34,136,224,262212])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (333568,3,[1792,69888,263168,267264])) (.branch 560 (.leaf (917742,4,[224,262212,524424,524430])) (.leaf (1048335,6,[15,3840,69889,279556,587784])))) (.branch 640 (.leaf (89856,5,[2048,3840,19456,20480,69888])) (.branch 680 (.leaf (170,3,[136,160])) (.leaf (917742,5,[14,224,524424,655530]))))) (.branch 840 (.branch 760 (.leaf (73472,4,[3840,6144,7168,69888])) (.branch 800 (.leaf (397034,6,[10,224,3584,263232,394850])) (.leaf (78602,5,[8,778,12298,69888])))) (.branch 920 (.branch 880 (.leaf (265440,3,[224,3072,3200,263232])) (.leaf (335616,5,[2048,3840,69888,269312]))) (.branch 960 (.leaf (786660,3,[224,262212,262244,524420])) (.leaf (786658,4,[224,262208,524418,524512])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc94:treeOK qn0 5575 tc94=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z94:V qn0 5575 qa27 9:=ePX (Q:=5575) (M:=qn0) (A:=qa27) (K:=9) (target:=5575) (ngoal:=1043000) (mQ:=qn16) (guard:=32) (binit:=34) (lanes:=[(921326,7)]) (speedPick (marker5 tc94) oc94) (by decide +kernel) (bc z93 ball_nil) (by decide +kernel)
lemma z95:V 4124175486780 67193884 us3583 9:=trC 0x9d26ce3ca3c60c2a547509cc9c8744a1370f40b40710399168d709705701 z94 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583:root 3583:=extension 3583 6 us3583 (fun w:Nat=>if w=qn13 then qn19 else if w=qn14 then qn20 else if w=qn15 then qn21 else if w=qn17 then qn23 else if w=qn5 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2817509296704,68729964544,6),(2817509296704,618485778432,6),(3848290930176,2748779138048,6),(3023657156652,2199023271948,6),(1954210234368,1653562490880,6),(3848290926648,2199023321112,6),(3848290700856,549755816984,6),(qn41,2201170739210,6),(qn41,2750926553098,6),(2061584426880,412316943360,7),(2094299873280, qn33,7),(2817498548841,2267742734344,6),(1954210236160,1928440398848,7),(3092388252525,274889443340,8),(2954948774635,137449965578,8),(3986702966842,3435973902362,8),(4398046249023,1106037440542,11),(4124175486780,67193884,9)]) (by decide +kernel) (bc z38 (bc z39 (bc z40 (bc z41 (bc z42 (bc z43 (bc z44 (bc z45 (bc z46 (bc z47 (bc z48 (bc z49 (bc z56 (bc z62 (bc z63 (bc z67 (bc z91 (bc z95 ball_nil)))))))))))))))))))
abbrev us3839:List Nat:=[63,4032,258048,16515072, qn18, qn12, qn19, qn20, qn32, qn23, qn9]
lemma z96:V 3629247581440 4295052288 us3839 7:=trC 0x98320c806389a4138a8c4447a02885408 z36 (by decide +kernel)
lemma z97:V 3573413006592 274877991936 us3839 6:=trC 0x983386a412c7444a02288405 z11 (by decide +kernel)
lemma z98:V 3629247368448 1103806598144 us3839 6:=trC 0x983806a412c78c4a02288885 z34 (by decide +kernel)
lemma z99:V 3574285208832 1374456646656 us3839 6:=trC 0x983686a412c7744a02288705 z16 (by decide +kernel)
lemma z100:V 2652142460928 2205465722880 us3839 6:=trC 0x982388805a414478c49433497c6 z3 (by decide +kernel)
lemma z101:V 3574285208832 2473968274432 us3839 6:=trC 0x983686a01287704a422c8745 z16 (by decide +kernel)
lemma z102:V 3574285418496 2199090446336 us3839 6:=trC 0x982688385a41747444a03709406 z3 (by decide +kernel)
lemma z103:V 1563 531 qa5 4:=trC 0x20c6244283 z14 (by decide +kernel)
lemma z104:V 365 101 qa5 4:=trC 0x20c6184081185203 z14 (by decide +kernel)
lemma z105:V 2605 549 qa5 4:=trC 0x20c62440812452c3 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z106:V 4095 759 qa5 7:=ePV (Q:=759) (M:=4095) (A:=qa5) (K:=7) (target:=759) (ngoal:=3336) (mQ:=4294967295) (guard:=133152) (binit:=141474) (lanes:=[(1563,5),(365,5),(2605,5)]) (by decide +kernel) (bc z103 (bc z104 (bc z105 ball_nil))) (by decide +kernel)
lemma z107:V 3574285421824 3573479984128 us3839 7:=trC 0x98120468a387a432c674c449a0228570b408 z106 (by decide +kernel)
lemma z108:V 1954210121472 1653562409984 us3839 6:=trC 0x9829c8a05801847884203249286 z3 (by decide +kernel)
lemma z109:V 3023657156652 2199023271948 us3839 6:=trC 0x982388085a414471449c33c9 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839:root 3839:=extension 3839 6 us3839 (fun w:Nat=>if w=qn13 then qn19 else if w=qn14 then qn20 else if w=qn22 then qn32 else if w=qn17 then qn23 else if w=qn5 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3629247581440,4295052288,7),(3573413006592,274877991936,6),(3629247368448,1103806598144,6),(3574285208832,1374456646656,6),(2652142460928,2205465722880,6),(3574285208832,2473968274432,6),(3574285418496,2199090446336,6),(3574285421824,3573479984128,7),(1954210121472,1653562409984,6),(3023657156652,2199023271948,6)]) (by decide +kernel) (bc z96 (bc z97 (bc z98 (bc z99 (bc z100 (bc z101 (bc z102 (bc z107 (bc z108 (bc z109 ball_nil)))))))))))
abbrev us3967:List Nat:=[63,4032,258048,16515072, qn18, qn12, qn19, qn21, qn32, qn23, qn9]
lemma z110:V 488552558592 212600897536 us3967 6:=trC 0x9439899063413873047c2808785 z16 (by decide +kernel)
lemma z111:V qn42 68728391680 us3967 6:=trC 0x943a499061c12c72c44c25c8485 z34 (by decide +kernel)
lemma z112:V 2652142460928 2205465722880 us3967 6:=trC 0x943989a463413874447c28088c5 z34 (by decide +kernel)
lemma z113:V 1512197678464 1511895680000 us3967 7:=trC 0x9421c564b34898120468a387a0364670c409 z55 (by decide +kernel)
lemma z114:V 3489660931200 2338609695744 us3967 6:=trC 0x9431c97c6a01287884a422c88c5 z16 (by decide +kernel)
lemma z115:V 3435973840050 137438956562 us3967 6:=trC 0x9431c9046a412c7044a02288 z11 (by decide +kernel)
lemma z116:V 3489660931200 1101659114496 us3967 6:=trC 0x9431c97c6a412c78c4a02288885 z34 (by decide +kernel)
lemma z117:V 2931315182208 2750926555136 us3967 6:=trC 0x9429c8a457c18478c49c32492c6 z3 (by decide +kernel)
lemma z118:V 1535819907072 qn33 us3967 6:=trC 0x943989a066416877047c2808885 z16 (by decide +kernel)
lemma z119:V qn41 2201170739210 us3967 6:=trC 0x9427c8945a418c71449c3849 z3 (by decide +kernel)
lemma z120:V 3489660931250 2147486738 us3967 7:=trC 0x9431cc7c6049a411ca8c47c7a02885888 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967:root 3967:=extension 3967 6 us3967 (fun w:Nat=>if w=qn13 then qn19 else if w=qn15 then qn21 else if w=qn22 then qn32 else if w=qn17 then qn23 else if w=qn5 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(488552558592,212600897536,6),(qn42,68728391680,6),(2652142460928,2205465722880,6),(1512197678464,1511895680000,7),(3489660931200,2338609695744,6),(3435973840050,137438956562,6),(3489660931200,1101659114496,6),(2931315182208,2750926555136,6),(1535819907072, qn33,6),(qn41,2201170739210,6),(3489660931250,2147486738,7)]) (by decide +kernel) (bc z110 (bc z111 (bc z112 (bc z113 (bc z114 (bc z115 (bc z116 (bc z117 (bc z118 (bc z119 (bc z120 ball_nil))))))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072, qn18, qn12, qn20, qn21, qn32, qn23, qn9]
lemma z121:V qn42 206167345152 us4031 6:=trC 0x903a499461812c71c44825c84c5 z11 (by decide +kernel)
lemma z122:V 2442771824640 2269899128832 us4031 6:=trC 0x903949a467817c78c44824c85c5 z11 (by decide +kernel)
lemma z123:V 2405190863075 2405190600706 us4031 7:=trC 0x90218500b48894148490a4c7a432c65c9 z55 (by decide +kernel)
lemma z124:V 1580548060608 412316943360 us4031 7:=trC 0x903a0c94698918128a1c498730240b345388 z36 (by decide +kernel)
lemma z125:V 1046898339840 693637234688 us4031 7:=trC 0x90398c9c694930138a3c434778280b8457c8 z36 (by decide +kernel)
lemma z126:V 2542630340928 343606822912 us4031 6:=trC 0x903a499861812c7a444825c8505 z11 (by decide +kernel)
lemma z127:V 3559454146611 3300682366994 us4031 7:=trC 0x90394ca46a097817ca8c488778278ba45a48 z36 (by decide +kernel)
lemma z128:V 1992864945984 824633803776 us4031 7:=trC 0x903a0c9c698918128a28498730240b3c5388 z36 (by decide +kernel)
lemma z129:V 1605629902848 qn33 us4031 7:=trC 0x90398ca0694960168a70464778280b8857c8 z36 (by decide +kernel)
lemma z130:V 767728287744 620625395712 us4031 6:=trC 0x9039499c67817c78444824c8545 z11 (by decide +kernel)
lemma z131:V 2024003457024 1653562490880 us4031 7:=trC 0x90398c9c6a0978180a84488730238b3c5408 z36 (by decide +kernel)
lemma z132:V 3504693525696 2336462277632 us4031 7:=trC 0x903a0c946a4930140a3444474421c5a08 z36 (by decide +kernel)
lemma z133:V 3917010411072 2748779138048 us4031 7:=trC 0x903a0c9c6a4930140a3c4447442405a08 z36 (by decide +kernel)
lemma z134:V 1326071152659 1170378588178 us4031 6:=trC 0x903949a067817c7884782788 z11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z135:V 4095 1614 qa28 5:=ePV (Q:=1614) (M:=4095) (A:=qa28) (K:=5) (target:=1614) (ngoal:=2481) (mQ:=qn2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z136:V 65520 25824 qa46 5:=trC 0x1011c41421832052c82462873093cc34a38b z135 (by decide +kernel)
lemma z137:V 1911 1120 qa46 4:=trC 0x142188004141087206243289 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z138:V 511 180 qa38 4:=ePV (Q:=180) (M:=511) (A:=qa38) (K:=4) (target:=180) (ngoal:=331) (mQ:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z139:V 53469 16584 qa46 4:=trC 0x1041851c60821833073883c9 z138 (by decide +kernel)
lemma z140:V 511 52 qa39 4:=trC 0xc50c2148184141207203 z57 (by decide +kernel)
lemma z141:V 3647 1076 qa39 4:=trC 0x2472882c9 z138 (by decide +kernel)
lemma z142:V 4088 1072 qa39 4:=trC 0xc51420c81842012462c3289 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z143:V 4095 1076 qa39 6:=ePV (Q:=1076) (M:=4095) (A:=qa39) (K:=6) (target:=1076) (ngoal:=3019) (mQ:=4294967295) (guard:=133152) (binit:=137313) (lanes:=[(511,5),(3647,5),(4088,5)]) (by decide +kernel) (bc z140 (bc z141 (bc z142 ball_nil))) (by decide +kernel)
lemma z144:V 48059 8360 qa46 6:=trC 0x10420730a14530834b3062c93033cc z143 (by decide +kernel)
lemma z145:V 1911 1120 qa10 4:=trC 0x142188004141087206243289 z57 (by decide +kernel)
lemma z146:V 3003 168 qa10 4:=trC 0x1422042412c7246243 z57 (by decide +kernel)
lemma z147:V 3549 1224 qa10 4:=trC 0x1041851c60821832072882c9 z138 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z148:V 4095 1256 qa10 6:=ePV (Q:=1256) (M:=4095) (A:=qa10) (K:=6) (target:=1256) (ngoal:=2839) (mQ:=qn3) (guard:=133152) (binit:=137313) (lanes:=[(1911,5),(3003,5),(3549,5)]) (by decide +kernel) (bc z145 (bc z146 (bc z147 ball_nil))) (by decide +kernel)
lemma z149:V 4095 1256 qa46 6:=trC 0x0 z148 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z150:V 65535 25832 qa46 8:=ePV (Q:=25832) (M:=65535) (A:=qa46) (K:=8) (target:=25832) (ngoal:=39703) (mQ:=qn6) (guard:=545392672) (binit:=562444514) (lanes:=[(65520,6),(1911,5),(53469,5),(48059,7),(4095,7)]) (by decide +kernel) (bc z136 (bc z137 (bc z139 (bc z144 (bc z149 ball_nil))))) (by decide +kernel)
lemma z151:V 1605629904320 1518338049024 us4031 8:=trC 0x905946a0898760964a70c68b981a0268460378d7ce89080f z150 (by decide +kernel)
lemma z152:V 57582 32838 qa3 6:=trC 0x3413823c31441851c63873c83c9 z72 (by decide +kernel)
lemma z153:V 65520 36416 qa3 6:=trC 0x30a3473843c110c1493461c334b308345342 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z154:V 65535 36422 qa3 8:=ePV (Q:=36422) (M:=65535) (A:=qa3) (K:=8) (target:=36422) (ngoal:=29113) (mQ:=qn6) (guard:=2080) (binit:=2145) (lanes:=[(57582,7),(65520,7)]) (by decide +kernel) (bc z152 (bc z153 ball_nil)) (by decide +kernel)
lemma z155:V 3917025349689 2199038001176 us4031 8:=trC 0x90d9cea0fa50905a464074480c2903a4448954a58b5cc z154 (by decide +kernel)
lemma z156:V 1605635932160 1106026954752 us4031 8:=trC 0x90d94e98fa106056466877087817c28038844894ca50b58c z154 (by decide +kernel)
lemma z157:V 1580939964416 137511911424 us4031 8:=trC 0x90da0e98f950605706687648901402983a0448958a50b4cc z154 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z158:V 4095 644 qa28 6:=ePV (Q:=644) (M:=4095) (A:=qa28) (K:=6) (target:=644) (ngoal:=3451) (mQ:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z159:V 61695 8324 qa8 6:=trC 0x30934a3cc38b z158 (by decide +kernel)
lemma z160:V 4095 3716 qa8 6:=trC 0xa04708110c1491c60431cb048 z92 (by decide +kernel)
lemma z161:V 65295 11780 qa8 6:=trC 0xa0c704408130c3c93463833cb3083853c2 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z162:V 65535 11908 qa8 8:=ePV (Q:=11908) (M:=65535) (A:=qa8) (K:=8) (target:=11908) (ngoal:=53627) (mQ:=qn34) (guard:=133152) (binit:=137313) (lanes:=[(61695,7),(4095,7),(65295,7)]) (by decide +kernel) (bc z159 (bc z160 (bc z161 ball_nil))) (by decide +kernel)
lemma z163:V 3001119673024 551914309632 us4031 8:=trC 0x901942a449c31851c62c824778d7ce8d084f4894ca5cc54b z162 (by decide +kernel)
lemma z164:V 51 33 qa40 3:=trC 0x2104143 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z165:V 63 33 qa40 4:=ePV (Q:=33) (M:=63) (A:=qa40) (K:=4) (target:=33) (ngoal:=30) (mQ:=255) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z164 ball_nil) (by decide +kernel)
lemma z166:V 219 129 qa11 4:=trC 0xc31851841c6 z165 (by decide +kernel)
lemma z167:V 15 9 qa40 3:=trC 0x2084 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z168:V 63 41 qa40 4:=ePV (Q:=41) (M:=63) (A:=qa40) (K:=4) (target:=41) (ngoal:=22) (mQ:=511) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z167 ball_nil) (by decide +kernel)
lemma z169:V 365 289 qa11 4:=trC 0xc31850c2144206 z168 (by decide +kernel)
lemma z170:V 63 33 qa11 4:=trC 0x430450c2 z165 (by decide +kernel)
lemma z171:V 455 385 qa11 4:=trC 0x430451821c4206 z168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z172:V 511 417 qa11 6:=ePV (Q:=417) (M:=511) (A:=qa11) (K:=6) (target:=417) (ngoal:=94) (mQ:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(365,5),(63,5),(455,5)]) (by decide +kernel) (bc z166 (bc z169 (bc z170 (bc z171 ball_nil)))) (by decide +kernel)
lemma z173:V qn42 68728391680 us4031 6:=trC 0x901942a431841c52c64874c85c9 z172 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z174:V 4095 1736 qa10 6:=ePV (Q:=1736) (M:=4095) (A:=qa10) (K:=6) (target:=1736) (ngoal:=2359) (mQ:=qn3) (guard:=32) (binit:=33) (lanes:=[(3549,5)]) (by decide +kernel) (bc z147 ball_nil) (by decide +kernel)
lemma z175:V 15855 6536 qa22 6:=trC 0x1451861c72082892ca30b34c z174 (by decide +kernel)
lemma z176:V 30653 4504 qa22 6:=trC 0x14524620728138234330428930b34c z174 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z177:V 32767 6552 qa22 8:=ePV (Q:=6552) (M:=32767) (A:=qa22) (K:=8) (target:=6552) (ngoal:=26215) (mQ:=qn40) (guard:=2080) (binit:=2145) (lanes:=[(15855,7),(30653,7)]) (by decide +kernel) (bc z175 (bc z176 ball_nil)) (by decide +kernel)
lemma z178:V 3838627024320 1380831988736 us4031 8:=trC 0x906947a4a988a099419822c5a0328478b7cc8cf80d88e z177 (by decide +kernel)
lemma z179:V 28791 70 qa3 3:=trC 0x303341382106104185349387308 z75 (by decide +kernel)
lemma z180:V 30576 1600 qa3 3:=trC 0x303341382106104185247288 z75 (by decide +kernel)
lemma z181:V 47883 2562 qa3 3:=trC 0x3033c13423c63452c7248 z75 (by decide +kernel)
lemma z182:V 56589 3076 qa3 3:=trC 0x3033c13823c63052c7288 z75 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z183:V 65535 3654 qa3 6:=ePV (Q:=3654) (M:=65535) (A:=qa3) (K:=6) (target:=3654) (ngoal:=61881) (mQ:=qn34) (guard:=8521760) (binit:=9054370) (lanes:=[(28791,4),(30576,4),(47883,4),(56589,4)]) (by decide +kernel) (bc z179 (bc z180 (bc z181 (bc z182 ball_nil)))) (by decide +kernel)
lemma z184:V 29223963 860170 qa47 6:=trC 0x50d61054e5cf2855c82c65472842836094cc40a48b z183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z185:V 4095 710 qa48 6:=ePV (Q:=710) (M:=4095) (A:=qa48) (K:=6) (target:=710) (ngoal:=3385) (mQ:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z186:V 30409661 4195084 qa47 6:=trC 0x50960c5cb58a104103102145588507586 z185 (by decide +kernel)
lemma z187:V 16220640 4653312 qa47 6:=trC 0x50a5475c458114c5495461c33cb408485442 z92 (by decide +kernel)
lemma z188:V 24871648 4915712 qa47 6:=trC 0x50a54760458114c5495061c33cb4084c5442 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z189:V 511 19 qa80 3:=ePV (Q:=19) (M:=511) (A:=qa80) (K:=3) (target:=19) (ngoal:=492) (mQ:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z190:V 4039 131 qa67 3:=trC 0x2c92472882c6244285 z189 (by decide +kernel)
lemma z191:V 4088 176 qa67 3:=trC 0x2492c72882c62442852432c1282 z189 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z192:V 511 51 qa80 4:=ePV (Q:=51) (M:=511) (A:=qa80) (K:=4) (target:=51) (ngoal:=460) (mQ:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z193:V 3647 51 qa67 4:=trC 0x2c9247288 z192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z194:V 4095 179 qa67 6:=ePV (Q:=179) (M:=4095) (A:=qa67) (K:=6) (target:=179) (ngoal:=3916) (mQ:=qn3) (guard:=133152) (binit:=137378) (lanes:=[(4039,4),(4088,4),(3647,5)]) (by decide +kernel) (bc z190 (bc z191 (bc z193 ball_nil))) (by decide +kernel)
lemma z195:V 61166 1222 qa3 6:=trC 0x34a3471440413cc3c91c61c338b388345382 z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z196:V 65535 1222 qa3 6:=ePV (Q:=1222) (M:=65535) (A:=qa3) (K:=6) (target:=1222) (ngoal:=64313) (mQ:=36028797018963967) (guard:=32) (binit:=31) (lanes:=[(61166,7)]) (by decide +kernel) (bc z195 ball_nil) (by decide +kernel)
lemma z197:V 987135 1222 qa23 6:=trC 0x40d4d044e48f z196 (by decide +kernel)
lemma z198:V 3647 38 qa37 3:=trC 0x2432812c20c61042892c7248 z75 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z199:V 4095 422 qa37 4:=ePV (Q:=422) (M:=4095) (A:=qa37) (K:=4) (target:=422) (ngoal:=3673) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(3647,4)]) (by decide +kernel) (bc z198 ball_nil) (by decide +kernel)
lemma z200:V 487543 24646 qa23 4:=trC 0x40a10430744b14534848c306389 z199 (by decide +kernel)
lemma z201:V 766128 41088 qa23 3:=trC 0x4034414c21061041c53093473c8 z75 (by decide +kernel)
lemma z202:V 852189 196 qa23 3:=trC 0x4034c14824c64054091c7 z75 (by decide +kernel)
lemma z203:V 908544 50176 qa23 3:=trC 0x4034c14822062c42853093c7388 z75 (by decide +kernel)
lemma z204:V 30583 1606 qa3 4:=trC 0x30a10420734b14530838c206349 z199 (by decide +kernel)
lemma z205:V 4039 386 qa37 3:=trC 0x2432c12822c6244285189 z75 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z206:V 4095 418 qa37 4:=ePV (Q:=418) (M:=4095) (A:=qa37) (K:=4) (target:=418) (ngoal:=3677) (mQ:=4294967295) (guard:=32) (binit:=32) (lanes:=[(4039,4)]) (by decide +kernel) (bc z205 ball_nil) (by decide +kernel)
lemma z207:V 48059 2690 qa3 4:=trC 0x30a10420734b1453083cc3063033c9 z206 (by decide +kernel)
lemma z208:V 56797 3268 qa3 4:=trC 0x30a0041012073cb1c22c838c0862033c9 z199 (by decide +kernel)
lemma z209:V 61695 198 qa3 4:=trC 0x30a3c434138734b3c50883cc086389 z206 (by decide +kernel)
lemma z210:V 65295 3590 qa3 4:=trC 0x30a3c434138734b3c508820c206303349 z199 (by decide +kernel)
lemma z211:V 65520 3776 qa3 4:=trC 0x30a3443813c710b1453c220c306303 z199 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z212:V 65535 3782 qa3 6:=ePV (Q:=3782) (M:=65535) (A:=qa3) (K:=6) (target:=3782) (ngoal:=61753) (mQ:=qn6) (guard:=qn5) (binit:=35995916385) (lanes:=[(30583,5),(48059,5),(56797,5),(61695,5),(65295,5),(65520,5)]) (by decide +kernel) (bc z204 (bc z207 (bc z208 (bc z209 (bc z210 (bc z211 ball_nil)))))) (by decide +kernel)
lemma z213:V 1044735 57542 qa23 6:=trC 0x40d4d044e48f4094cc44a48b z212 (by decide +kernel)
lemma z214:V 1048335 58374 qa23 6:=trC 0x40d4d044e48f2052c82462874094cc44a48b z183 (by decide +kernel)
lemma z215:V 1048560 58560 qa23 6:=trC 0x40d4504ce48f2052482c62872012c42422834094cc44a48b z183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z216:V qn0 58566 qa23 8:=ePV (Q:=58566) (M:=qn0) (A:=qa23) (K:=8) (target:=58566) (ngoal:=990009) (mQ:=qn16) (guard:=qn43) (binit:=147439324645601) (lanes:=[(987135,7),(487543,5),(766128,4),(852189,4),(908544,4),(1044735,7),(1048335,7),(1048560,7)]) (by decide +kernel) (bc z197 (bc z200 (bc z201 (bc z202 (bc z203 (bc z213 (bc z214 (bc z215 ball_nil)))))))) (by decide +kernel)
lemma z217:V 29224827 860938 qa47 8:=trC 0x5112891453cd5522ca18650e61438c3881846105d350b5075035cf z216 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z218:V 33554431 5190414 qa47 10:=ePV (Q:=5190414) (M:=33554431) (A:=qa47) (K:=10) (target:=5190414) (ngoal:=28364017) (mQ:=qn60) (guard:=545392672) (binit:=562968803) (lanes:=[(29223963,7),(30409661,7),(16220640,7),(24871648,7),(29224827,9)]) (by decide +kernel) (bc z184 (bc z186 (bc z187 (bc z188 (bc z217 ball_nil))))) (by decide +kernel)
lemma z219:V 3779585867255 274892147734 us4031 10:=trC 0x915956a59a1899730b34c44f40e44d1861c740a4494484454444904d1a14993912 z218 (by decide +kernel)
lemma z220:V 10385895 9977862 qa24 6:=trC 0x18d2d01ce20f1854484462074444895cc4ca50b z183 (by decide +kernel)
lemma z221:V 903089525 80740372 qa24 6:=trC 0x18d2d028e20f6057487066877046024895cc58a50b z183 (by decide +kernel)
lemma z222:V 11895136 2424832 qa1 3:=trC 0x1432011825065c45453c9487408 z75 (by decide +kernel)
lemma z223:V 13741 4108 qa1 3:=trC 0x1432011c2286344305347288 z75 (by decide +kernel)
lemma z224:V 22708896 4849664 qa1 3:=trC 0x1432411c25066045853c94c7448 z75 (by decide +kernel)
lemma z225:V 15744495 6295566 qa1 6:=trC 0x14d21018e1cf2851882c62c75015c45425835095cc54a58b z183 (by decide +kernel)
lemma z226:V 16236000 6754304 qa1 6:=trC 0x14d21018e1cf2851882c62c75015c454258348c40a44b z183 (by decide +kernel)
lemma z227:V 777975 724998 qa1 6:=trC 0x14d25018e1cf2852c62c72842494cc40a44b z183 (by decide +kernel)
lemma z228:V 29197179 2949130 qa1 6:=trC 0x14d25020e18f5056085c65475045025032494cc48a40b z183 (by decide +kernel)
lemma z229:V 31359933 5111820 qa1 6:=trC 0x14d25020e1cf5056085c65875045022494cc48a44b z183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z230:V 33554431 7278606 qa1 9:=ePV (Q:=7278606) (M:=33554431) (A:=qa1) (K:=9) (target:=7278606) (ngoal:=26275825) (mQ:=qn59) (guard:=qn43) (binit:=151907130300773) (lanes:=[(11895136,4),(13741,4),(22708896,4),(15744495,7),(16236000,7),(777975,7),(29197179,7),(31359933,7)]) (by decide +kernel) (bc z222 (bc z223 (bc z224 (bc z225 (bc z226 (bc z227 (bc z228 (bc z229 ball_nil)))))))) (by decide +kernel)
lemma z231:V 801045487 112738318 qa24 9:=trC 0x1862ca2c91c72c830b44f3ce3cc44d6157596d86566973c54906d46536d1752 z230 (by decide +kernel)
lemma z232:V 1039654781 82919452 qa24 9:=trC 0x1862ca2c92872c860b74f6ce70c68d6954593d8416757445442490494413751692 z230 (by decide +kernel)
lemma z233:V 7569632 2293760 qa1 3:=trC 0x1431c11825065845453c9447408 z75 (by decide +kernel)
lemma z234:V 11627 8202 qa1 3:=trC 0x1431812022862c43451892c8 z75 (by decide +kernel)
lemma z235:V 688821 655364 qa1 3:=trC 0x1432411c22461042453c94c7448 z75 (by decide +kernel)
lemma z236:V 24871671 2818054 qa1 6:=trC 0x14d2501ce18f5056085865475040822494cc44a40b z183 (by decide +kernel)
lemma z237:V 913275 860170 qa1 6:=trC 0x14d25018e20f2852082c62842832494cc40a48b z183 (by decide +kernel)
lemma z238:V 980925 925708 qa1 6:=trC 0x14d2501ce20f2852082072840822832494cc44a48b z183 (by decide +kernel)
lemma z239:V 15744015 2105358 qa1 6:=trC 0x28a3072c434150c5895465c334b5c8045502 z194 (by decide +kernel)
lemma z240:V 16235520 2564096 qa1 6:=trC 0x28a3072c434150c5895465c33cb448405482 z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z241:V 33554431 3088398 qa1 9:=ePV (Q:=3088398) (M:=33554431) (A:=qa1) (K:=9) (target:=3088398) (ngoal:=30466033) (mQ:=22300745198530623141535718272648361505980415) (guard:=9150170671482912) (binit:=9722056338463077) (lanes:=[(7569632,4),(11627,4),(688821,4),(24871671,7),(913275,7),(29197179,7),(980925,7),(15744015,7),(16235520,7)]) (by decide +kernel) (bc z233 (bc z234 (bc z235 (bc z236 (bc z237 (bc z228 (bc z238 (bc z239 (bc z240 ball_nil))))))))) (by decide +kernel)
lemma z242:V 1005567739 48824346 qa24 9:=trC 0x18630b6154902ca44f7591855d42c848d6d70c35522c734c6565d14895ce7187046d3 z241 (by decide +kernel)
lemma z243:V 520222687 100745246 qa24 8:=trC 0x1912491c528124d2523ca34618238e6146cc64870469029370b64364f z216 (by decide +kernel)
lemma z244:V 528349120 108609536 qa24 8:=trC 0x1912491c528124d2523ca34618238e6146cc64870469054b60758350f z216 (by decide +kernel)
lemma z245:V 937393600 114900992 qa24 8:=trC 0x1912c91c52812cd2d22ca34618238e61474c6487046905cb60758350f z216 (by decide +kernel)
def tc246:TreeB:=(.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (1859840,3,[24576,532480,1065216,1835008])) (.branch 80 (.leaf (9699620,3,[36,1048836,8388640,9699328])) (.leaf (341049600,3,[5505024,68157696,272629760,335544320])))) (.branch 200 (.branch 160 (.leaf (10750472,3,[2097672,8390664,10747904])) (.leaf (9699620,4,[36,1048836,1310980,9699328]))) (.branch 240 (.leaf (3457280,3,[1065216,2146304,3407872,3408128])) (.leaf (1859840,3,[548864,1065216,1835008]))))) (.branch 400 (.branch 320 (.leaf (613679360,4,[9699328,9699584,68157696,545259520])) (.branch 360 (.leaf (204734720,3,[3407872,3408128,68157696,203423744])) (.leaf (323826880,6,[4980736,34087040,272696320,318767104,318844928])))) (.branch 480 (.branch 440 (.leaf (323826880,6,[77824,4980736,34087040,272696320,318844928])) (.leaf (9847040,4,[1065216,8519680,9699328,9699584]))) (.branch 520 (.leaf (341049600,3,[5505024,68157696,335544320,339738624])) (.leaf (9320675,5,[35,143360,532610,8521760,9318400])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (613679360,3,[1310976,9699328,68157696,612368384])) (.branch 640 (.leaf (13042688,3,[4260864,4457472,8585216,12845056])) (.leaf (9183394,5,[8192,8226,532610,8388640,9175040])))) (.branch 760 (.branch 720 (.leaf (9183362,4,[532610,8396800,8396802,9175040])) (.leaf (281281584,5,[8388640,12845056,268435456,268435504,272630800]))) (.branch 800 (.leaf (12846128,4,[48,1072,4195344,8388640])) (.leaf (281281552,4,[12845056,272630800,276824064,276824080]))))) (.branch 960 (.branch 880 (.leaf (834931825,5,[49,272630800,545261600,822083584,834928640])) (.branch 920 (.leaf (16685,4,[45,16416,16424,16644])) (.leaf (579600512,4,[786560,9175040,34078848,570425344])))) (.branch 1040 (.branch 1000 (.leaf (33554603,4,[43,33554464,33554472,33554562])) (.leaf (3981568,4,[573440,1065216,2146304,3932160]))) (.branch 1080 (.leaf (66611,4,[51,65568,65570,66576])) (.leaf (10371328,4,[671744,1065216,8536064,10223616])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc246:treeOK qn1 116998174 tc246=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z246:V qn1 116998174 qa24 11:=ePX (Q:=116998174) (M:=qn1) (A:=qa24) (K:=11) (target:=116998174) (ngoal:=956743649) (mQ:=qn61) (guard:=qn43) (binit:=151907113244964) (lanes:=[(10385895,7),(903089525,7),(801045487,10),(1039654781,10),(1005567739,10),(520222687,9),(528349120,9),(937393600,9)]) (speedPick (marker5 tc246) oc246) (by decide +kernel) (bc z220 (bc z221 (bc z231 (bc z232 (bc z242 (bc z243 (bc z244 (bc z245 ball_nil)))))))) (by decide +kernel)
lemma z247:V 4396989542463 6458785822 us4031 11:=trC 0x907a4c9ca948a0b9897998de85c7da89d81b z246 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031:root 4031:=extension 4031 6 us4031 (fun w:Nat=>if w=qn14 then qn20 else if w=qn15 then qn21 else if w=qn22 then qn32 else if w=qn17 then qn23 else if w=qn5 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn42,206167345152,6),(2442771824640,2269899128832,6),(2405190863075,2405190600706,7),(1580548060608,412316943360,7),(1046898339840,693637234688,7),(2542630340928,343606822912,6),(3559454146611,3300682366994,7),(1992864945984,824633803776,7),(1605629902848, qn33,7),(767728287744,620625395712,6),(2024003457024,1653562490880,7),(3504693525696,2336462277632,7),(3917010411072,2748779138048,7),(1326071152659,1170378588178,6),(1605629904320,1518338049024,8),(3917025349689,2199038001176,8),(1605635932160,1106026954752,8),(1580939964416,137511911424,8),(3001119673024,551914309632,8),(qn42,68728391680,6),(3838627024320,1380831988736,8),(3779585867255,274892147734,10),(4396989542463,6458785822,11)]) (by decide +kernel) (bc z121 (bc z122 (bc z123 (bc z124 (bc z125 (bc z126 (bc z127 (bc z128 (bc z129 (bc z130 (bc z131 (bc z132 (bc z133 (bc z134 (bc z151 (bc z155 (bc z156 (bc z157 (bc z163 (bc z173 (bc z178 (bc z219 (bc z247 ball_nil))))))))))))))))))))))))
abbrev us4063:List Nat:=[qn24, qn10, qn25, qn26, qn27, qn13, qn14, qn15, qn22, qn17, qn5]
lemma z248:V 2634962527616 6442533888 us4063 7:=trC 0xa4388c7c680994128a1c480798240b345388 z36 (by decide +kernel)
lemma z249:V 2630667543680 139586503680 us4063 6:=trC 0xa438897c6981407344942288285 z34 (by decide +kernel)
lemma z250:V qn44 277034303488 us4063 6:=trC 0xa439c99868c15c74447c24c8345 z34 (by decide +kernel)
lemma z251:V 2924882168064 2203327662080 us4063 6:=trC 0xa438c98069412c78c49c25c8505 z11 (by decide +kernel)
lemma z252:V qn45 2338609692682 us4063 6:=trC 0xa439099468410c72447c27c87c5 z16 (by decide +kernel)
lemma z253:V 2465311231544 2405181688856 us4063 7:=trC 0xa428c584b88890114414a8c79432c6849 z55 (by decide +kernel)
lemma z254:V 2647847479424 414464346112 us4063 6:=trC 0xa429889457c13479848c34492c6 z3 (by decide +kernel)
lemma z255:V qn11 qn46 us4063 6:=trC 0xa418c28839041459472c8289 z172 (by decide +kernel)
lemma z256:V qn11 qn35 us4063 6:=trC 0xa439499068c12c7904882288 z11 (by decide +kernel)
lemma z257:V 2630667543680 277025457152 us4063 6:=trC 0xa438897c69412871c4982408345 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063:root 4063:=extension 4063 6 us4063 (fun w:Nat=>if w=63 then qn24 else if w=4032 then qn10 else if w=258048 then qn25 else if w=16515072 then qn26 else if w=qn18 then qn27 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2634962527616,6442533888,7),(2630667543680,139586503680,6),(qn44,277034303488,6),(2924882168064,2203327662080,6),(qn45,2338609692682,6),(2465311231544,2405181688856,7),(2647847479424,414464346112,6),(qn11, qn46,6),(qn11, qn35,6),(2630667543680,277025457152,6)]) (by decide +kernel) (bc z248 (bc z249 (bc z250 (bc z251 (bc z252 (bc z253 (bc z254 (bc z255 (bc z256 (bc z257 ball_nil)))))))))))
abbrev us4079:List Nat:=[qn24, qn10, qn25, qn26, qn28, qn13, qn14, qn15, qn22, qn17, qn5]
lemma z258:V 3442516951424 143948513280 us4079 6:=trC 0xa03a499466417c71c4682808a45 z34 (by decide +kernel)
lemma z259:V 1718566256674 1099520540674 us4079 6:=trC 0xa017426439041457469c75c84c9 z172 (by decide +kernel)
lemma z260:V qn47 qn48 us4079 6:=trC 0xa039499067412c7904702288 z11 (by decide +kernel)
lemma z261:V 1306609585720 1305670061080 us4079 7:=trC 0xa027456cb70890114414a7479432c66c9 z55 (by decide +kernel)
lemma z262:V 1786910868224 137509208064 us4079 6:=trC 0xa039c99466c15472446825089c5 z34 (by decide +kernel)
lemma z263:V qn49 1101659111434 us4079 6:=trC 0xa016c2643a448457c6907a486c9 z172 (by decide +kernel)
lemma z264:V 3557038230576 qn35 us4079 7:=trC 0xa0394ca4690974194a8c4a47702885888 z36 (by decide +kernel)
lemma z265:V qn49 3300682366986 us4079 6:=trC 0xa03909a466c10c78446426487c5 z11 (by decide +kernel)
lemma z266:V 1581487722040 274877975576 us4079 8:=trC 0xa019429049836c52469083c774d2ce25044f70928a6cc40b z162 (by decide +kernel)
lemma z267:V qn50 137506062342 us4079 6:=trC 0xa039099466410471c4682a08905 z34 (by decide +kernel)
lemma z268:V 2131326390076 82922524 us4079 10:=trC 0xa156d675971869798b3cc44f40e44d9462473ca9899889010c29459449d06d1714693a12 z218 (by decide +kernel)
lemma z269:V 1856056330597 618551838724 us4079 8:=trC 0xa0b9479039cf60994548d74c7481445d068a60690250e z61 (by decide +kernel)
lemma z270:V 1993546563624 343607869448 us4079 7:=trC 0xa039cc9869097415ca4449876c254b3c5448 z36 (by decide +kernel)
lemma z271:V 2061805867840 962142945280 us4079 8:=trC 0xa0a94c9899cb60e19048f6c6a08185547682984481503 z66 (by decide +kernel)
lemma z272:V 4026088556864 2753150584832 us4079 8:=trC 0xa0b947a439cf60994578148d74c7488c45d068a60680250e z61 (by decide +kernel)
lemma z273:V 15 9 [3,48,42] 3:=trC 0x820c1 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z274:V 63 57 [3,48,42] 4:=ePV (Q:=57) (M:=63) (A:=[3,48,42]) (K:=4) (target:=57) (ngoal:=6) (mQ:=255) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z273 ball_nil) (by decide +kernel)
lemma z275:V 1731 1665 qa29 4:=trC 0x1832451c4286 z274 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z276:V 63 41 [3,12,42] 3:=ePV (Q:=41) (M:=63) (A:=[3,12,42]) (K:=3) (target:=41) (ngoal:=22) (mQ:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z277:V 219 145 [7,56,146,292] 3:=trC 0x1850c31c6184 z276 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z278:V 511 181 [7,56,146,292] 5:=ePV (Q:=181) (M:=511) (A:=[7,56,146,292]) (K:=5) (target:=181) (ngoal:=330) (mQ:=qn0) (guard:=32) (binit:=33) (lanes:=[(219,4)]) (by decide +kernel) (bc z277 ball_nil) (by decide +kernel)
lemma z279:V 511 181 qa29 5:=trC 0x0 z278 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z280:V 4095 1717 qa29 7:=ePV (Q:=1717) (M:=4095) (A:=qa29) (K:=7) (target:=1717) (ngoal:=2378) (mQ:=qn3) (guard:=2080) (binit:=2146) (lanes:=[(1731,5),(511,6)]) (by decide +kernel) (bc z275 (bc z279 ball_nil)) (by decide +kernel)
lemma z281:V 3732662207744 2340824368128 us4079 7:=trC 0xa07984a4a94170940688c28368838580b702 z280 (by decide +kernel)
lemma z282:V 45243 8323 qa3 5:=trC 0x3083c9347306304002303 z59 (by decide +kernel)
lemma z283:V 65520 9920 qa3 6:=trC 0x3093cc38b34a3013c4383342 z185 (by decide +kernel)
lemma z284:V 56797 1221 qa3 6:=trC 0x30a2071043cc3c91c610338b3883c53c2 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z285:V 65535 9927 qa3 8:=ePV (Q:=9927) (M:=65535) (A:=qa3) (K:=8) (target:=9927) (ngoal:=55608) (mQ:=qn31) (guard:=133152) (binit:=137314) (lanes:=[(45243,6),(65520,7),(56797,7)]) (by decide +kernel) (bc z282 (bc z283 (bc z284 ball_nil))) (by decide +kernel)
lemma z286:V 1581420596532 68786670612 us4079 8:=trC 0xa0d75070f68e98944c40b70a945448407986901984943942 z285 (by decide +kernel)
lemma z287:V 913248 76544 qa25 6:=trC 0x3c94cc48b40a4813843434c21454083c73c6 z185 (by decide +kernel)
lemma z288:V 492015 65806 qa25 6:=trC 0x3ca44748440114c1c91c644340b448485 z92 (by decide +kernel)
def tc289:TreeB:=(.branch 240 (.branch 120 (.branch 40 (.leaf (274445,3,[13,4100,12288,270344])) (.branch 80 (.leaf (401421,3,[13,139268,270344])) (.leaf (393485,3,[13,131332,262153,262408])))) (.branch 160 (.leaf (328000,3,[320,65600])) (.branch 200 (.leaf (492015,5,[15,480,131556,197094,262408])) (.leaf (787240,3,[800,262408,524288,524808]))))) (.branch 360 (.branch 280 (.leaf (328000,3,[320,262144,262400])) (.branch 320 (.leaf (590400,3,[576,65600])) (.leaf (328569,6,[528,864,65600,65625,262408])))) (.branch 440 (.branch 400 (.leaf (337216,4,[9216,65856,270592,270656])) (.leaf (492015,6,[15,480,65602,131556,262408]))) (.branch 480 (.leaf (492015,5,[15,480,66018,131556,262408])) (.leaf (795424,3,[800,270592,524288,532992]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc289:treeOK qn0 76558 tc289=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z289:V qn0 76558 qa25 9:=ePX (Q:=76558) (M:=qn0) (A:=qa25) (K:=9) (target:=76558) (ngoal:=972017) (mQ:=qn16) (guard:=2080) (binit:=2210) (lanes:=[(913248,7),(492015,7)]) (speedPick (marker5 tc289) oc289) (by decide +kernel) (bc z287 (bc z288 ball_nil)) (by decide +kernel)
lemma z290:V 1581554847548 67193884 us4079 9:=trC 0xa106d275471369198ba0d6cf68e6cc9462486ca9899879010c3945944942 z289 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079:root 4079:=extension 4079 6 us4079 (fun w:Nat=>if w=63 then qn24 else if w=4032 then qn10 else if w=258048 then qn25 else if w=16515072 then qn26 else if w=qn12 then qn28 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3442516951424,143948513280,6),(1718566256674,1099520540674,6),(qn47, qn48,6),(1306609585720,1305670061080,7),(1786910868224,137509208064,6),(qn49,1101659111434,6),(3557038230576, qn35,7),(qn49,3300682366986,6),(1581487722040,274877975576,8),(qn50,137506062342,6),(2131326390076,82922524,10),(1856056330597,618551838724,8),(1993546563624,343607869448,7),(2061805867840,962142945280,8),(4026088556864,2753150584832,8),(3732662207744,2340824368128,7),(1581420596532,68786670612,8),(1581554847548,67193884,9)]) (by decide +kernel) (bc z258 (bc z259 (bc z260 (bc z261 (bc z262 (bc z263 (bc z264 (bc z265 (bc z266 (bc z267 (bc z268 (bc z269 (bc z270 (bc z271 (bc z272 (bc z281 (bc z286 (bc z290 ball_nil)))))))))))))))))))
abbrev us4087:List Nat:=[qn24, qn10, qn25, qn27, qn28, qn13, qn14, qn15, qn22, qn17, qn5]
lemma z291:V 2896958063232 139589058560 us4087 6:=trC 0x9c25484c5941247544a438497c6 z3 (by decide +kernel)
lemma z292:V 962083326464 274888394752 us4087 6:=trC 0x9c25485c59813c74449432492c6 z3 (by decide +kernel)
lemma z293:V qn51 qn52 us4087 6:=trC 0x9c25c8585a418c7884983449406 z3 (by decide +kernel)
lemma z294:V 3182576092416 554056107008 us4087 7:=trC 0x9c2945a4b98850120480a387583a4688c409 z55 (by decide +kernel)
lemma z295:V 2967825548044 691492880396 us4087 7:=trC 0x9c6a4990c94354484754a54150580894ba42 z30 (by decide +kernel)
lemma z296:V 2062402391040 1924158000128 us4087 7:=trC 0x9c1944a0a9875c32c674c44958228570b408 z106 (by decide +kernel)
lemma z297:V 3212648320000 2748791720960 us4087 7:=trC 0x9c698994ca435c444794a8c1585408882 z30 (by decide +kernel)
lemma z298:V 2965677539978 2888368128010 us4087 7:=trC 0x9c190494aa4754390694c8494c24c51cb7c8 z106 (by decide +kernel)
lemma z299:V 893363847208 274888392712 us4087 6:=trC 0x9c25c85459814473c49031493c6 z3 (by decide +kernel)
lemma z300:V 3167539978624 693638807552 us4087 7:=trC 0x9c6989a4c9434c43477ca1c150538880b982 z30 (by decide +kernel)
lemma z301:V 3212648320000 3023669627904 us4087 7:=trC 0x9c1944a4a9875c32c68cc44958228588b408 z106 (by decide +kernel)
lemma z302:V 1787387972096 1099522115584 us4087 6:=trC 0x9c25485c5a016c77449432492c6 z3 (by decide +kernel)
lemma z303:V 4009726838144 6515328000 us4087 8:=trC 0x9c54c6588507a0964a70c68b941582684a03a4d7ce89080f z150 (by decide +kernel)
lemma z304:V 3103116533770 826783825930 us4087 7:=trC 0x9c6a4990c98354484754a3c14c57c804b342 z30 (by decide +kernel)
lemma z305:V 3992274338176 693705900032 us4087 7:=trC 0x9c6a09a4c9434c46477ca1c150568880ba02 z30 (by decide +kernel)
lemma z306:V 1786910868224 137509208064 us4087 6:=trC 0x9c2548505941247204a036c9686 z3 (by decide +kernel)
lemma z307:V 219 153 qa39 4:=trC 0xc21860041011c51c3 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z308:V 4095 1721 qa39 7:=ePV (Q:=1721) (M:=4095) (A:=qa39) (K:=7) (target:=1721) (ngoal:=2374) (mQ:=qn3) (guard:=32) (binit:=34) (lanes:=[(219,5)]) (by decide +kernel) (bc z307 ball_nil) (by decide +kernel)
lemma z309:V 3998819025664 2890583244800 us4087 7:=trC 0x9c4a07941a4a5466c9a4384c5056886c280b z308 (by decide +kernel)
lemma z310:V 3128892727330 895509594114 us4087 7:=trC 0x9c4a4798190a5c68c94435cc4c57c834234b z308 (by decide +kernel)
lemma z311:V 1993682911280 1717999566864 us4087 7:=trC 0x9c4987a0190a5c64497435cc58540870258b z308 (by decide +kernel)
lemma z312:V 219 83 qa38 4:=trC 0xc31811851841c21c6 z274 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z313:V 63 25 [3,48,42] 4:=ePV (Q:=25) (M:=63) (A:=[3,48,42]) (K:=4) (target:=25) (ngoal:=38) (mQ:=511) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z273 ball_nil) (by decide +kernel)
lemma z314:V 365 97 qa38 4:=trC 0xc3185144142206 z313 (by decide +kernel)
lemma z315:V 63 51 qa38 4:=trC 0xc3141144142 z274 (by decide +kernel)
lemma z316:V 504 112 qa38 4:=trC 0xc31011451841c2206 z313 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z317:V 511 115 qa38 6:=ePV (Q:=115) (M:=511) (A:=qa38) (K:=6) (target:=115) (ngoal:=396) (mQ:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(365,5),(63,5),(504,5)]) (by decide +kernel) (bc z312 (bc z314 (bc z315 (bc z316 ball_nil)))) (by decide +kernel)
lemma z318:V 1718804807728 1168243687440 us4087 6:=trC 0x9c45c6585a077497089015c3582 z317 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z319:V 511 380 qa35 4:=ePV (Q:=380) (M:=511) (A:=qa35) (K:=4) (target:=380) (ngoal:=131) (mQ:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z320:V 22041621 17847312 qa19 4:=trC 0x386305284303302609588507 z319 (by decide +kernel)
lemma z321:V 22042272 17847808 qa19 4:=trC 0x3863052842431c2381609588507 z319 (by decide +kernel)
lemma z322:V 947072 553728 qa19 4:=trC 0x3863053444c3442481249247 z319 (by decide +kernel)
lemma z323:V 45243 37048 qa56 4:=trC 0x1c61c51c41c33c9348307 z319 (by decide +kernel)
lemma z324:V 48048 39088 qa56 4:=trC 0x1c61c51c42c32422013c9348307 z319 (by decide +kernel)
lemma z325:V 3549 2268 qa56 4:=trC 0x1c61842c32022811892882c7 z319 (by decide +kernel)
lemma z326:V 3822 2284 qa56 4:=trC 0x1c61c51842c32422811892482c7 z319 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z327:V 65535 39164 qa56 7:=ePV (Q:=39164) (M:=65535) (A:=qa56) (K:=7) (target:=39164) (ngoal:=26371) (mQ:=qn6) (guard:=8521760) (binit:=9054370) (lanes:=[(45243,5),(48048,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z323 (bc z324 (bc z325 (bc z326 ball_nil)))) (by decide +kernel)
lemma z328:V 31388701 18379800 qa19 7:=trC 0x3883062853474cc44a3c948b48408248361058e50d5cf z327 (by decide +kernel)
lemma z329:V 31389600 18380544 qa19 7:=trC 0x3883062853474cc44a3c948b4443823013c361058e50d5cf z327 (by decide +kernel)
lemma z330:V 3003 2984 qa6 4:=trC 0x2c62052442430021c92c7 z319 (by decide +kernel)
lemma z331:V 56589 40200 qa6 4:=trC 0x2c62852042032023c9388307 z319 (by decide +kernel)
lemma z332:V 56784 40320 qa6 4:=trC 0x2c62852041c31822813c9388307 z319 (by decide +kernel)
lemma z333:V 3822 3752 qa6 4:=trC 0x2c62852442432422411c91882c7 z319 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z334:V 65535 49064 qa6 7:=ePV (Q:=49064) (M:=65535) (A:=qa6) (K:=7) (target:=49064) (ngoal:=16471) (mQ:=qn34) (guard:=8521760) (binit:=9054370) (lanes:=[(3003,5),(56589,5),(56784,5),(3822,5)]) (by decide +kernel) (bc z330 (bc z331 (bc z332 (bc z333 ball_nil)))) (by decide +kernel)
lemma z335:V 24141559 19947088 qa19 7:=trC 0x38c30b30938a10438838714538661058f50d54e z334 (by decide +kernel)
lemma z336:V 24894487 20536336 qa19 7:=trC 0x38c30b30938a1044c84473c540661058f50d54e z334 (by decide +kernel)
lemma z337:V 47883 43784 qa6 4:=trC 0x2c62052442430023c9308347 z319 (by decide +kernel)
lemma z338:V 56784 36288 qa6 4:=trC 0x2c62052843c33023811c9 z319 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z339:V 65535 45036 qa6 7:=ePV (Q:=45036) (M:=65535) (A:=qa6) (K:=7) (target:=45036) (ngoal:=20499) (mQ:=36028797018963967) (guard:=133152) (binit:=141474) (lanes:=[(3003,5),(47883,5),(56784,5)]) (by decide +kernel) (bc z330 (bc z337 (bc z338 ball_nil))) (by decide +kernel)
lemma z340:V 913275 618328 qa19 7:=trC 0x38c28938a34b1041034d04cd40e48f488145186407 z339 (by decide +kernel)
lemma z341:V 1014750 621400 qa19 7:=trC 0x38c30938a34b1040811034d044d40e48f488485186447 z339 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z342:V 33554431 20545368 qa19 10:=ePV (Q:=20545368) (M:=33554431) (A:=qa19) (K:=10) (target:=20545368) (ngoal:=13009063) (mQ:=qn59) (guard:=9150170671482912) (binit:=9722056338463077) (lanes:=[(22041621,5),(22042272,5),(947072,5),(31388701,8),(31389600,8),(24141559,8),(24894487,8),(913275,8),(1014750,8)]) (by decide +kernel) (bc z320 (bc z321 (bc z322 (bc z328 (bc z329 (bc z335 (bc z336 (bc z340 (bc z341 ball_nil))))))))) (by decide +kernel)
lemma z343:V 4293331117952 4267125064704 us4087 10:=trC 0x9cf54d4cb58e50ca146d26507136919452431c1a0420298a6485866899c7a598577d5898816 z342 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087:root 4087:=extension 4087 6 us4087 (fun w:Nat=>if w=63 then qn24 else if w=4032 then qn10 else if w=258048 then qn25 else if w=qn18 then qn27 else if w=qn12 then qn28 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2896958063232,139589058560,6),(962083326464,274888394752,6),(qn51, qn52,6),(3182576092416,554056107008,7),(2967825548044,691492880396,7),(2062402391040,1924158000128,7),(3212648320000,2748791720960,7),(2965677539978,2888368128010,7),(893363847208,274888392712,6),(3167539978624,693638807552,7),(3212648320000,3023669627904,7),(1787387972096,1099522115584,6),(4009726838144,6515328000,8),(3103116533770,826783825930,7),(3992274338176,693705900032,7),(1786910868224,137509208064,6),(3998819025664,2890583244800,7),(3128892727330,895509594114,7),(1993682911280,1717999566864,7),(1718804807728,1168243687440,6),(4293331117952,4267125064704,10)]) (by decide +kernel) (bc z291 (bc z292 (bc z293 (bc z294 (bc z295 (bc z296 (bc z297 (bc z298 (bc z299 (bc z300 (bc z301 (bc z302 (bc z303 (bc z304 (bc z305 (bc z306 (bc z309 (bc z310 (bc z311 (bc z318 (bc z343 ball_nil))))))))))))))))))))))
abbrev us4091:List Nat:=[qn24, qn10, qn26, qn27, qn28, qn13, qn14, qn15, qn22, qn17, qn5]
lemma z344:V qn53 6442535936 us4091 8:=trC 0x98634744a3884099413822c5403284a4b7cc8cf80d88e z177 (by decide +kernel)
lemma z345:V qn36 143881420800 us4091 6:=trC 0x983a499463417c71c4382808a45 z34 (by decide +kernel)
lemma z346:V qn44 277034303488 us4091 6:=trC 0x981442343a448c57c69c75c84c9 z172 (by decide +kernel)
lemma z347:V qn51 qn52 us4091 6:=trC 0x9839c9a464415c78c4402588885 z34 (by decide +kernel)
lemma z348:V qn37 2476048646154 us4091 6:=trC 0x983909a463c10c78443423487c5 z11 (by decide +kernel)
lemma z349:V qn37 277025390602 us4091 6:=trC 0x9813c2343a448457c6907a483c9 z172 (by decide +kernel)
lemma z350:V 3034397057024 2476051267584 us4091 6:=trC 0x9839c9a463c15478443424c87c5 z11 (by decide +kernel)
lemma z351:V 2662879923200 2199023324160 us4091 6:=trC 0x983949a464412c78c4402288885 z34 (by decide +kernel)
lemma z352:V 1512633994240 1374389603328 us4091 6:=trC 0x983949a064412c7744402288705 z16 (by decide +kernel)
lemma z353:V 481036362118 137438969862 us4091 6:=trC 0x9839099463410471c4382988905 z34 (by decide +kernel)
lemma z354:V 3145002848305 2817511194640 us4091 8:=trC 0x98aa4c9099cb30e79000d48f4468c84455c7402884441583 z66 (by decide +kernel)
lemma z355:V qn36 418759327744 us4091 6:=trC 0x983a499463417c71c4382808a45 z16 (by decide +kernel)
lemma z356:V 2662879923200 2473901231104 us4091 6:=trC 0x983949a464412c78c4402288885 z16 (by decide +kernel)
lemma z357:V 2992 912 qa10 4:=trC 0x1021c42012452c3 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z358:V 4095 2009 qa10 6:=ePV (Q:=2009) (M:=4095) (A:=qa10) (K:=6) (target:=2009) (ngoal:=2086) (mQ:=4294967295) (guard:=32) (binit:=33) (lanes:=[(2992,5)]) (by decide +kernel) (bc z357 ball_nil) (by decide +kernel)
lemma z359:V 15855 7593 qa22 6:=trC 0x1451861c72082892ca30b34c z358 (by decide +kernel)
lemma z360:V 759 177 qa22 5:=trC 0x144186248242003245247 z19 (by decide +kernel)
lemma z361:V 28512 3360 qa22 5:=trC 0x1442461882022833852c7341 z19 (by decide +kernel)
lemma z362:V 30653 5561 qa22 6:=trC 0x14524620728138234330428930b34c z358 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z363:V 32767 7609 qa22 8:=ePV (Q:=7609) (M:=32767) (A:=qa22) (K:=8) (target:=7609) (ngoal:=25158) (mQ:=qn40) (guard:=8521760) (binit:=8792225) (lanes:=[(15855,7),(759,6),(28512,6),(30653,7)]) (by decide +kernel) (bc z359 (bc z360 (bc z361 (bc z362 ball_nil)))) (by decide +kernel)
lemma z364:V qn53 2617782651904 us4091 8:=trC 0x98634744a3884099413822c5403284a4b7cc8cf80d88e z363 (by decide +kernel)
lemma z365:V 816 528 qa10 3:=trC 0x102141204243 z8 (by decide +kernel)
lemma z366:V 221 21 qa10 3:=trC 0x1021c41861c31c5 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z367:V 4095 535 qa10 7:=ePV (Q:=535) (M:=4095) (A:=qa10) (K:=7) (target:=535) (ngoal:=3560) (mQ:=qn3) (guard:=2080) (binit:=2275) (lanes:=[(816,4),(221,4)]) (by decide +kernel) (bc z365 (bc z366 ball_nil)) (by decide +kernel)
lemma z368:V 2587717967914 345744867338 us4091 7:=trC 0x9854483c7346a498cc84b7ca901344343 z367 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091:root 4091:=extension 4091 6 us4091 (fun w:Nat=>if w=63 then qn24 else if w=4032 then qn10 else if w=16515072 then qn26 else if w=qn18 then qn27 else if w=qn12 then qn28 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn53,6442535936,8),(qn36,143881420800,6),(qn44,277034303488,6),(qn51, qn52,6),(qn37,2476048646154,6),(qn37,277025390602,6),(3034397057024,2476051267584,6),(2662879923200,2199023324160,6),(1512633994240,1374389603328,6),(481036362118,137438969862,6),(3145002848305,2817511194640,8),(qn36,418759327744,6),(2662879923200,2473901231104,6),(qn53,2617782651904,8),(2587717967914,345744867338,7)]) (by decide +kernel) (bc z344 (bc z345 (bc z346 (bc z347 (bc z348 (bc z349 (bc z350 (bc z351 (bc z352 (bc z353 (bc z354 (bc z355 (bc z356 (bc z364 (bc z368 ball_nil))))))))))))))))
abbrev us4094:List Nat:=[qn10, qn25, qn26, qn27, qn28, qn13, qn14, qn15, qn22, qn17, qn5]
lemma z369:V 755923159202 68728391682 us4094 6:=trC 0x9031490469412c71c49c25c84c5 z11 (by decide +kernel)
lemma z370:V qn45 139586437130 us4094 6:=trC 0x9020c8905941247a438497c6 z3 (by decide +kernel)
lemma z371:V qn11 qn46 us4094 6:=trC 0x903949a46a412c78c4102288885 z34 (by decide +kernel)
lemma z372:V qn45 2338609692682 us4094 6:=trC 0x904906045947249a418437c2 z317 (by decide +kernel)
lemma z373:V 2465311231544 2405181688856 us4094 7:=trC 0x90414790110aa468c984388c945888942 z308 (by decide +kernel)
lemma z374:V qn37 277025390602 us4094 6:=trC 0x9020c89059813c7344a438497c6 z3 (by decide +kernel)
lemma z375:V qn47 qn48 us4094 6:=trC 0x903949a06a012c7744102288705 z16 (by decide +kernel)
lemma z376:V 1306609585720 1305670061080 us4094 7:=trC 0x90414790110aa067496c370c945708942 z308 (by decide +kernel)
lemma z377:V 1581353471024 68719545360 us4094 7:=trC 0x905a0898794694974c44b74a901704403442 z367 (by decide +kernel)
lemma z378:V qn49 1101659111434 us4094 6:=trC 0x9020c8905a016c7644a438497c6 z3 (by decide +kernel)
lemma z379:V 1580749341452 481103462412 us4094 7:=trC 0x904a0794198a9066c99833cc9856886c238b z308 (by decide +kernel)
lemma z380:V qn11 qn35 us4094 6:=trC 0x903949a46a412c78c4102288885 z16 (by decide +kernel)
lemma z381:V 1030795346700 206161592332 us4094 7:=trC 0x9069899cc9433c754a54194538850b982 z30 (by decide +kernel)
lemma z382:V 28539 2826 qa57 6:=trC 0x50060c70482813823432c4289 z174 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z383:V 4095 646 qa28 6:=ePV (Q:=646) (M:=4095) (A:=qa28) (K:=6) (target:=646) (ngoal:=3449) (mQ:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z384:V 24311 2566 qa57 6:=trC 0x10428938c30b38a145388387386 z383 (by decide +kernel)
lemma z385:V 15855 2318 qa57 6:=trC 0x50860470c80810c20c320428930a2cb34c z148 (by decide +kernel)
lemma z386:V 1911 70 qa28 4:=trC 0x5088204241287246243289 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z387:V 4095 198 qa28 6:=ePV (Q:=198) (M:=4095) (A:=qa28) (K:=6) (target:=198) (ngoal:=3897) (mQ:=4294967295) (guard:=32) (binit:=33) (lanes:=[(1911,5)]) (by decide +kernel) (bc z386 ball_nil) (by decide +kernel)
lemma z388:V 30653 780 qa57 6:=trC 0x10408210328938c30a34b145308306347 z387 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z389:V 32767 2830 qa57 8:=ePV (Q:=2830) (M:=32767) (A:=qa57) (K:=8) (target:=2830) (ngoal:=29937) (mQ:=qn40) (guard:=8521760) (binit:=8788065) (lanes:=[(28539,7),(24311,7),(15855,7),(30653,7)]) (by decide +kernel) (bc z382 (bc z384 (bc z385 (bc z388 ball_nil)))) (by decide +kernel)
lemma z390:V 2469606199100 4294970396 us4094 8:=trC 0x9011450c3144142a4b8cf84d88e80c94680a808a49a47 z389 (by decide +kernel)
lemma z391:V 219 139 qa11 4:=trC 0x21861c51c3 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z392:V 511 171 qa11 6:=ePV (Q:=171) (M:=511) (A:=qa11) (K:=6) (target:=171) (ngoal:=340) (mQ:=qn0) (guard:=32) (binit:=33) (lanes:=[(219,5)]) (by decide +kernel) (bc z391 ball_nil) (by decide +kernel)
lemma z393:V 481036486948 206158448644 us4094 6:=trC 0x9011431429874493889442c6445 z392 (by decide +kernel)
lemma z394:V 1755 1091 qa5 5:=trC 0x4006248182183287241 z19 (by decide +kernel)
lemma z395:V 2605 33 qa5 4:=trC 0x2430c52422c4 z165 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z396:V 63 25 qa40 3:=ePV (Q:=25) (M:=63) (A:=qa40) (K:=3) (target:=25) (ngoal:=38) (mQ:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z397:V 365 97 qa11 3:=trC 0xc31850c2144206 z396 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z398:V 511 99 qa11 5:=ePV (Q:=99) (M:=511) (A:=qa11) (K:=5) (target:=99) (ngoal:=412) (mQ:=qn0) (guard:=32) (binit:=33) (lanes:=[(365,4)]) (by decide +kernel) (bc z397 ball_nil) (by decide +kernel)
lemma z399:V 511 99 qa5 5:=trC 0x0 z398 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z400:V 511 139 qa11 5:=ePV (Q:=139) (M:=511) (A:=qa11) (K:=5) (target:=139) (ngoal:=372) (mQ:=qn0) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z391 ball_nil) (by decide +kernel)
lemma z401:V 4039 1091 qa5 5:=trC 0x2472442c92c6288285 z400 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z402:V 4095 1123 qa5 7:=ePV (Q:=1123) (M:=4095) (A:=qa5) (K:=7) (target:=1123) (ngoal:=2972) (mQ:=qn3) (guard:=8521760) (binit:=8788129) (lanes:=[(1755,6),(2605,5),(511,6),(4039,6)]) (by decide +kernel) (bc z394 (bc z395 (bc z399 (bc z401 ball_nil)))) (by decide +kernel)
lemma z403:V 2716566956194 345744869378 us4094 7:=trC 0x901a4a9449871438cc8c64497cb1c5348 z402 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094:root 4094:=extension 4094 6 us4094 (fun w:Nat=>if w=4032 then qn10 else if w=258048 then qn25 else if w=16515072 then qn26 else if w=qn18 then qn27 else if w=qn12 then qn28 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(755923159202,68728391682,6),(qn45,139586437130,6),(qn11, qn46,6),(qn45,2338609692682,6),(2465311231544,2405181688856,7),(qn37,277025390602,6),(qn47, qn48,6),(1306609585720,1305670061080,7),(1581353471024,68719545360,7),(qn49,1101659111434,6),(1580749341452,481103462412,7),(qn11, qn35,6),(1030795346700,206161592332,7),(2469606199100,4294970396,8),(481036486948,206158448644,6),(2716566956194,345744869378,7)]) (by decide +kernel) (bc z369 (bc z370 (bc z371 (bc z372 (bc z373 (bc z374 (bc z375 (bc z376 (bc z377 (bc z378 (bc z379 (bc z380 (bc z381 (bc z390 (bc z393 (bc z403 ball_nil)))))))))))))))))
abbrev us4095:List Nat:=[qn24, qn10, qn25, qn26, qn27, qn28, qn13, qn14, qn15, qn22, qn17, qn5]
lemma z404:V qn36 143881420800 us4095 6:=trC 0x981a429433447c51c6387808 z72 (by decide +kernel)
lemma z405:V qn44 277034303488 us4095 6:=trC 0xa419c29838c45c54467c74c8349 z72 (by decide +kernel)
lemma z406:V qn11 qn46 us4095 6:=trC 0x901942a431442c58c62c7288889 z72 (by decide +kernel)
lemma z407:V qn51 qn52 us4095 6:=trC 0x9819c2a434445c58c6407588889 z72 (by decide +kernel)
lemma z408:V 1512633994240 1099511696384 us4095 6:=trC 0x981942a034442c5746407288709 z72 (by decide +kernel)
lemma z409:V qn37 277025390602 us4095 6:=trC 0xa419029838448453c67c7908349 z72 (by decide +kernel)
lemma z410:V qn50 137506062342 us4095 6:=trC 0xa019029436449051c6687948 z72 (by decide +kernel)
lemma z411:V 45 33 qa12 3:=trC 0xc10c2143144 z68 (by decide +kernel)
lemma z412:V 360 96 qa12 3:=trC 0xc1182143204 z68 (by decide +kernel)
lemma z413:V 15 9 qa68 3:=trC 0x810820c3 z68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z414:V 63 57 qa68 4:=ePV (Q:=57) (M:=63) (A:=qa68) (K:=4) (target:=57) (ngoal:=6) (mQ:=255) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z413 ball_nil) (by decide +kernel)
lemma z415:V 219 209 qa12 4:=trC 0xc31851841c6 z414 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z416:V 511 241 qa12 6:=ePV (Q:=241) (M:=511) (A:=qa12) (K:=6) (target:=241) (ngoal:=270) (mQ:=qn0) (guard:=133152) (binit:=137378) (lanes:=[(45,4),(360,4),(219,5)]) (by decide +kernel) (bc z411 (bc z412 (bc z415 ball_nil))) (by decide +kernel)
lemma z417:V 3034397057024 2476051267584 us4095 6:=trC 0x9c4981a475463c38494c53427c8 z416 (by decide +kernel)
lemma z418:V qn11 qn35 us4095 6:=trC 0x944a419072c68c32c9285882288 z416 (by decide +kernel)
lemma z419:V qn50 1237017690118 us4095 6:=trC 0x904941a070461c36491c5642688 z416 (by decide +kernel)
lemma z420:V qn36 418759327744 us4095 6:=trC 0xa449419877c61c3349805342388 z416 (by decide +kernel)
lemma z421:V qn47 qn48 us4095 6:=trC 0x944a019072c67432c9285702288 z416 (by decide +kernel)
lemma z422:V 219 83 qa49 4:=trC 0x1c3101045184182186 z414 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z423:V 511 375 qa49 5:=ePV (Q:=375) (M:=511) (A:=qa49) (K:=5) (target:=375) (ngoal:=136) (mQ:=16383) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z422 ball_nil) (by decide +kernel)
lemma z424:V 511 375 qa81 5:=trC 0x0 z423 (by decide +kernel)
lemma z425:V 54 20 [7,56,9,36] 3:=trC 0x41102144 z68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z426:V 63 29 [7,56,9,36] 4:=ePV (Q:=29) (M:=63) (A:=[7,56,9,36]) (K:=4) (target:=29) (ngoal:=34) (mQ:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z425 ball_nil) (by decide +kernel)
lemma z427:V 4032 1856 qa81 4:=trC 0x2852c62441c2203181 z426 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z428:V 4095 1911 qa81 6:=ePV (Q:=1911) (M:=4095) (A:=qa81) (K:=6) (target:=1911) (ngoal:=2184) (mQ:=134217727) (guard:=2080) (binit:=2144) (lanes:=[(511,6),(4032,5)]) (by decide +kernel) (bc z424 (bc z427 ball_nil)) (by decide +kernel)
lemma z429:V 30583 13671 qa41 6:=trC 0x24814534b20714430a34934638c z428 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z430:V 511 115 qa49 5:=ePV (Q:=115) (M:=511) (A:=qa49) (K:=5) (target:=115) (ngoal:=396) (mQ:=qn0) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z422 ball_nil) (by decide +kernel)
lemma z431:V 3003 419 qa41 5:=trC 0x2481452c90c32462c7244 z430 (by decide +kernel)
lemma z432:V 48048 12704 qa41 5:=trC 0x2483421452c93c32462c7301244 z430 (by decide +kernel)
lemma z433:V 27 10 [7,56,18,36] 3:=trC 0xc20c3104 z68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z434:V 63 10 [7,56,18,36] 4:=ePV (Q:=10) (M:=63) (A:=[7,56,18,36]) (K:=4) (target:=10) (ngoal:=53) (mQ:=255) (guard:=32) (binit:=32) (lanes:=[(27,4)]) (by decide +kernel) (bc z433 ball_nil) (by decide +kernel)
lemma z435:V 60928 9216 qa41 4:=trC 0x3443c63852412c3282 z434 (by decide +kernel)
lemma z436:V 219 83 qa12 4:=trC 0xc31811851841c21c6 z414 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z437:V 511 83 qa12 5:=ePV (Q:=83) (M:=511) (A:=qa12) (K:=5) (target:=83) (ngoal:=428) (mQ:=qn0) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z436 ball_nil) (by decide +kernel)
lemma z438:V 60942 9222 qa41 5:=trC 0x2443470412c63c9243285388242 z437 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z439:V 511 243 qa49 4:=ePV (Q:=243) (M:=511) (A:=qa49) (K:=4) (target:=243) (ngoal:=268) (mQ:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z440:V 3003 931 qa88 4:=trC 0x2481450c32c92462c7244 z439 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z441:V 4095 999 qa88 6:=ePV (Q:=999) (M:=4095) (A:=qa88) (K:=6) (target:=999) (ngoal:=3096) (mQ:=4294967295) (guard:=32) (binit:=33) (lanes:=[(3003,5)]) (by decide +kernel) (bc z440 ball_nil) (by decide +kernel)
lemma z442:V 61695 12519 qa41 6:=trC 0x34a3cc38b309 z441 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z443:V 65535 13799 qa41 8:=ePV (Q:=13799) (M:=65535) (A:=qa41) (K:=8) (target:=13799) (ngoal:=51736) (mQ:=qn34) (guard:=qn5) (binit:=36013222049) (lanes:=[(30583,7),(3003,6),(48048,6),(60928,5),(60942,6),(61695,7)]) (by decide +kernel) (bc z429 (bc z431 (bc z432 (bc z435 (bc z438 (bc z442 ball_nil)))))) (by decide +kernel)
lemma z444:V 2735894383924 2409476738068 us4095 8:=trC 0x98aa4e90294644c8d094444840b88f10340788980d101885 z443 (by decide +kernel)
lemma z445:V 709653 151568 qa0 4:=trC 0x93c72884413021064c4385 z192 (by decide +kernel)
lemma z446:V 4095 3656 qa2 6:=trC 0xa04708408110c1490461c304b045 z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z447:V 65535 28232 qa2 7:=ePV (Q:=28232) (M:=65535) (A:=qa2) (K:=7) (target:=28232) (ngoal:=37303) (mQ:=qn6) (guard:=32) (binit:=32) (lanes:=[(4095,7)]) (by decide +kernel) (bc z446 ball_nil) (by decide +kernel)
lemma z448:V 777975 219280 qa0 7:=trC 0x1453cd28918640e2ca2c81844d038c38744f4cb z447 (by decide +kernel)
lemma z449:V 913275 92440 qa0 7:=trC 0x1453c13cd2892464c224e38a1884044d028748340f40b z447 (by decide +kernel)
lemma z450:V 511 416 qa30 3:=trC 0x90c70c8046104041 z189 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z451:V 4095 3488 qa30 4:=ePV (Q:=3488) (M:=4095) (A:=qa30) (K:=4) (target:=3488) (ngoal:=607) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(511,4)]) (by decide +kernel) (bc z450 ball_nil) (by decide +kernel)
lemma z452:V 30583 26176 qa2 4:=trC 0x10420730a14530834b20634938c z451 (by decide +kernel)
lemma z453:V 48048 10880 qa2 4:=trC 0x1093071081433412421063c42c5 z192 (by decide +kernel)
lemma z454:V 56589 19464 qa2 4:=trC 0x93070083812820c63c42c5 z192 (by decide +kernel)
lemma z455:V 1911 1600 qa13 3:=trC 0x9107008046044245241282 z189 (by decide +kernel)
lemma z456:V 3549 1224 qa13 4:=trC 0x90071082812820c62c4 z192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z457:V 4095 1736 qa13 6:=ePV (Q:=1736) (M:=4095) (A:=qa13) (K:=6) (target:=1736) (ngoal:=2359) (mQ:=qn3) (guard:=2080) (binit:=2146) (lanes:=[(1911,4),(3549,5)]) (by decide +kernel) (bc z455 (bc z456 ball_nil)) (by decide +kernel)
lemma z458:V 61695 24776 qa2 6:=trC 0x30934a38b3cc z457 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z459:V 65535 28360 qa2 7:=ePV (Q:=28360) (M:=65535) (A:=qa2) (K:=7) (target:=28360) (ngoal:=37175) (mQ:=qn31) (guard:=8521760) (binit:=8530082) (lanes:=[(30583,5),(48048,5),(56589,5),(61695,7)]) (by decide +kernel) (bc z452 (bc z453 (bc z454 (bc z458 ball_nil)))) (by decide +kernel)
lemma z460:V 507375 211336 qa0 7:=trC 0x1453cd28918640e2ca1c744f3cb3c849040c z459 (by decide +kernel)
lemma z461:V 980925 160152 qa0 7:=trC 0x3c11453cd2894c224624e38a4832870cf0cb44449048c z459 (by decide +kernel)
lemma z462:V 492015 197000 qa0 6:=trC 0x1451861c72083c940a44b48c z457 (by decide +kernel)
lemma z463:V 24311 22672 qa0 6:=trC 0xa04708410114c0491c6103305382 z194 (by decide +kernel)
lemma z464:V 913248 92416 qa0 6:=trC 0x14a1471442013cc4c94064833883c5342 z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z465:V qn0 227736 qa0 9:=ePV (Q:=227736) (M:=qn0) (A:=qa0) (K:=9) (target:=227736) (ngoal:=820839) (mQ:=qn38) (guard:=qn43) (binit:=151907113244772) (lanes:=[(709653,5),(777975,8),(913275,8),(507375,8),(980925,8),(492015,7),(24311,7),(913248,7)]) (by decide +kernel) (bc z445 (bc z448 (bc z449 (bc z460 (bc z461 (bc z462 (bc z463 (bc z464 ball_nil)))))))) (by decide +kernel)
lemma z466:V 3219092368768 6456691712 us4095 9:=trC 0x98634744a3884099413822c5403284a507d18d48128939cb8cc5cf50d58e z465 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z467:V 4095 1881 qa13 6:=ePV (Q:=1881) (M:=4095) (A:=qa13) (K:=6) (target:=1881) (ngoal:=2214) (mQ:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z468:V 24311 7345 qa31 6:=trC 0x1451862482472442892ca38c30b z467 (by decide +kernel)
lemma z469:V 28539 3385 qa31 6:=trC 0x1452461882072813822c434328938c38b z467 (by decide +kernel)
lemma z470:V 15855 7593 qa31 6:=trC 0xa04c08b0c91421841c31811c6307345 z441 (by decide +kernel)
lemma z471:V 30653 5561 qa31 6:=trC 0x28a38c34b3091423443031c11c6108347305 z441 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z472:V 32767 7609 qa31 8:=ePV (Q:=7609) (M:=32767) (A:=qa31) (K:=8) (target:=7609) (ngoal:=25158) (mQ:=qn40) (guard:=8521760) (binit:=8788065) (lanes:=[(24311,7),(28539,7),(15855,7),(30653,7)]) (by decide +kernel) (bc z468 (bc z469 (bc z470 (bc z471 ball_nil)))) (by decide +kernel)
lemma z473:V qn53 2617782651904 us4095 8:=trC 0x98634744a3884099413822c5403284a4b7cc8cf80d88e z472 (by decide +kernel)
lemma z474:V 13056 8448 qa2 3:=trC 0x301202343244 z68 (by decide +kernel)
lemma z475:V 153 129 qa2 3:=trC 0x1011021c3 z68 (by decide +kernel)
lemma z476:V 2448 384 qa2 3:=trC 0x1012021c32c4 z68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z477:V 511 163 qa12 5:=ePV (Q:=163) (M:=511) (A:=qa12) (K:=5) (target:=163) (ngoal:=348) (mQ:=qn0) (guard:=32) (binit:=33) (lanes:=[(45,4)]) (by decide +kernel) (bc z411 ball_nil) (by decide +kernel)
lemma z478:V 45243 8323 qa2 5:=trC 0x3071043c91c6103348345 z477 (by decide +kernel)
lemma z479:V 13059 8451 qa2 4:=trC 0x303201205344242246 z414 (by decide +kernel)
lemma z480:V 504 96 qa12 4:=trC 0x1841c62051812031c2 z434 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z481:V 63 25 qa68 3:=ePV (Q:=25) (M:=63) (A:=qa68) (K:=3) (target:=25) (ngoal:=38) (mQ:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z482:V 365 97 qa12 3:=trC 0xc3185144142206 z481 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z483:V 511 99 qa12 5:=ePV (Q:=99) (M:=511) (A:=qa12) (K:=5) (target:=99) (ngoal:=412) (mQ:=qn0) (guard:=2080) (binit:=2144) (lanes:=[(504,5),(365,4)]) (by decide +kernel) (bc z480 (bc z482 ball_nil)) (by decide +kernel)
lemma z484:V 511 99 qa30 5:=trC 0x0 z483 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z485:V 4095 99 qa30 6:=ePV (Q:=99) (M:=4095) (A:=qa30) (K:=6) (target:=99) (ngoal:=3996) (mQ:=4294967295) (guard:=32) (binit:=32) (lanes:=[(511,6)]) (by decide +kernel) (bc z484 ball_nil) (by decide +kernel)
lemma z486:V 56797 389 qa2 6:=trC 0x30a10420738b2053880823cc3863c93c3 z485 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z487:V 65535 8583 qa2 8:=ePV (Q:=8583) (M:=65535) (A:=qa2) (K:=8) (target:=8583) (ngoal:=56952) (mQ:=qn34) (guard:=qn5) (binit:=36029745444) (lanes:=[(13056,4),(153,4),(2448,4),(45243,6),(13059,5),(56797,7)]) (by decide +kernel) (bc z474 (bc z475 (bc z476 (bc z478 (bc z479 (bc z486 ball_nil)))))) (by decide +kernel)
lemma z488:V 2725156924074 345744869386 us4095 8:=trC 0xa4d94598990184f2473cb0c38d02c844c1447ce4467ca z487 (by decide +kernel)
lemma z489:V 3549 1157 qa2 5:=trC 0x2071042c91c61032882c52c2 z477 (by decide +kernel)
lemma z490:V 53469 16517 qa2 5:=trC 0x3071043c91c6103388305302 z477 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z491:V 65535 25735 qa2 7:=ePV (Q:=25735) (M:=65535) (A:=qa2) (K:=7) (target:=25735) (ngoal:=39800) (mQ:=qn6) (guard:=2080) (binit:=2145) (lanes:=[(3549,6),(53469,6)]) (by decide +kernel) (bc z489 (bc z490 ball_nil)) (by decide +kernel)
lemma z492:V 777975 201223 qa0 7:=trC 0x2893cd14538c4d024814438a40e1864cb44f447 z491 (by decide +kernel)
lemma z493:V 825 777 qa0 4:=trC 0x5006002243201 z426 (by decide +kernel)
lemma z494:V 3003 643 qa13 5:=trC 0x2071042c91c6103248245 z477 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z495:V 4095 711 qa13 6:=ePV (Q:=711) (M:=4095) (A:=qa13) (K:=6) (target:=711) (ngoal:=3384) (mQ:=qn2) (guard:=32) (binit:=32) (lanes:=[(3003,6)]) (by decide +kernel) (bc z494 ball_nil) (by decide +kernel)
lemma z496:V 885627 66315 qa0 6:=trC 0x3c94cc48b40a1454083c73c63c43c3 z495 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z497:V 4095 1735 qa13 6:=ePV (Q:=1735) (M:=4095) (A:=qa13) (K:=6) (target:=1735) (ngoal:=2360) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(3003,6)]) (by decide +kernel) (bc z494 ball_nil) (by decide +kernel)
lemma z498:V 30653 13069 qa0 6:=trC 0x28938c30a34b145308306347304082303 z497 (by decide +kernel)
lemma z499:V 30653 4504 qa31 6:=trC 0x28138234330414524620728930b34c z457 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z500:V 32767 6552 qa31 7:=ePV (Q:=6552) (M:=32767) (A:=qa31) (K:=7) (target:=6552) (ngoal:=26215) (mQ:=qn40) (guard:=32) (binit:=32) (lanes:=[(30653,7)]) (by decide +kernel) (bc z499 ball_nil) (by decide +kernel)
lemma z501:V 1048544 209664 qa0 7:=trC 0x2862c738a3083492812c23853033443cb40c4cf44d48e z500 (by decide +kernel)
lemma z502:V 4088 1440 qa30 4:=trC 0xc92472481032812422c42c5 z192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z503:V 4095 1447 qa30 5:=ePV (Q:=1447) (M:=4095) (A:=qa30) (K:=5) (target:=1447) (ngoal:=2648) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(4088,5)]) (by decide +kernel) (bc z502 ball_nil) (by decide +kernel)
lemma z504:V 56797 19597 qa2 5:=trC 0x10430a20720538b3880823863cc3c93c3 z503 (by decide +kernel)
lemma z505:V 65520 27776 qa2 6:=trC 0x1011421831c42052462872c830934a38b3cc z457 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z506:V 65535 27791 qa2 7:=ePV (Q:=27791) (M:=65535) (A:=qa2) (K:=7) (target:=27791) (ngoal:=37744) (mQ:=qn6) (guard:=2080) (binit:=2081) (lanes:=[(56797,6),(65520,7)]) (by decide +kernel) (bc z504 (bc z505 ball_nil)) (by decide +kernel)
lemma z507:V 507375 209167 qa0 7:=trC 0x1452893cd1862ca40e1c73cb44f3c840c490 z506 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z508:V qn0 209679 qa0 9:=ePV (Q:=209679) (M:=qn0) (A:=qa0) (K:=9) (target:=209679) (ngoal:=838896) (mQ:=qn38) (guard:=qn5) (binit:=35996182817) (lanes:=[(777975,8),(825,5),(885627,7),(30653,7),(1048544,8),(507375,8)]) (by decide +kernel) (bc z492 (bc z493 (bc z496 (bc z498 (bc z501 (bc z507 ball_nil)))))) (by decide +kernel)
lemma z509:V 2738041875894 75162012694 us4095 9:=trC 0x98b44f34c40e44da508d47d18938129467ca1c7989988901945944 z508 (by decide +kernel)
lemma z510:V 3003 650 qa13 4:=trC 0x1091070081432412462c42c5 z192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z511:V 4095 1742 qa13 5:=ePV (Q:=1742) (M:=4095) (A:=qa13) (K:=5) (target:=1742) (ngoal:=2353) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(3003,5)]) (by decide +kernel) (bc z510 ball_nil) (by decide +kernel)
lemma z512:V 506895 208910 qa0 5:=trC 0x2852c63483073c940a48c44b z511 (by decide +kernel)
lemma z513:V 507375 209166 qa0 7:=trC 0x1412853cd1491822c640e18a1c33c744f1cb2c4408490 z459 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z514:V 63 25 [3,12,48,21,42] 3:=ePV (Q:=25) (M:=63) (A:=[3,12,48,21,42]) (K:=3) (target:=25) (ngoal:=38) (mQ:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z515:V 438 162 qa89 3:=trC 0x822062040811c51c3 z514 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z516:V 511 163 qa89 5:=ePV (Q:=163) (M:=511) (A:=qa89) (K:=5) (target:=163) (ngoal:=348) (mQ:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc z515 ball_nil) (by decide +kernel)
lemma z517:V 3003 643 qa90 5:=trC 0x2072c9248104246245243 z516 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z518:V 4095 1735 qa90 6:=ePV (Q:=1735) (M:=4095) (A:=qa90) (K:=6) (target:=1735) (ngoal:=2360) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(3003,6)]) (by decide +kernel) (bc z517 ball_nil) (by decide +kernel)
lemma z519:V 31710 13070 qa0 6:=trC 0x2c938c30a34b185308306387041384082383 z518 (by decide +kernel)
lemma z520:V 744128 201216 qa0 5:=trC 0x2c73893082c42463054014c3442 z516 (by decide +kernel)
lemma z521:V 885627 66314 qa0 6:=trC 0x3c14c24834043c53c64074c83c93cb40c z457 (by decide +kernel)
lemma z522:V 951229 131852 qa0 6:=trC 0x3c14c24834443c53c64474883c93cb48c z457 (by decide +kernel)
lemma z523:V 980896 144128 qa0 6:=trC 0x3c14c248344428538634730838938b30c z457 (by decide +kernel)
lemma z524:V 507360 209152 qa0 6:=trC 0x1411821c32042852c63073483c940a44b48c z457 (by decide +kernel)
def tc525:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (406912,4,[384,13312,135296,270592,393216])) (.branch 80 (.leaf (235648,3,[6144,67584,135296,229376])) (.leaf (337920,3,[270336,327680])))) (.branch 160 (.leaf (24311,6,[736,2114,4228,16912,23552])) (.branch 200 (.leaf (337931,4,[11,10240,67586,270344,335880])) (.leaf (507360,6,[68064,135296,270592,491520]))))) (.branch 360 (.branch 280 (.leaf (6279,3,[7,2178,4228,6144])) (.branch 320 (.leaf (24311,6,[23,2114,4228,16912,23552])) (.leaf (21120,3,[640,4224])))) (.branch 400 (.leaf (24311,5,[23,736,4228,16912,23618])) (.branch 440 (.leaf (507360,6,[480,67648,135648,270592,491520])) (.leaf (328011,4,[11,65858,262153,262408,327680])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (262541,3,[13,388,388,262408])) (.branch 560 (.leaf (337931,4,[11,10240,67586,327680,335880])) (.leaf (393613,4,[13,131460,262408,393216,393604])))) (.branch 640 (.leaf (777952,6,[736,23552,67648,135296,541184])) (.branch 680 (.leaf (6279,3,[7,2050,4228,6144])) (.leaf (328011,4,[11,65858,262408,262472,327680]))))) (.branch 840 (.branch 760 (.leaf (7399,4,[224,2114,4324,7168])) (.branch 800 (.leaf (236768,4,[7168,7392,67648,135392])) (.leaf (405888,4,[384,270592,393216])))) (.branch 920 (.branch 880 (.leaf (405888,4,[384,135296,393216])) (.leaf (507360,6,[480,68064,135296,270592,491520]))) (.branch 960 (.leaf (507360,6,[480,15840,67648,135296,270592])) (.leaf (6275,4,[128,2178,4224,6144])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc525:treeOK qn0 209678 tc525=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z525:V qn0 209678 qa0 9:=ePX (Q:=209678) (M:=qn0) (A:=qa0) (K:=9) (target:=209678) (ngoal:=838897) (mQ:=qn58) (guard:=qn43) (binit:=151907130550371) (lanes:=[(506895,6),(507375,8),(31710,7),(744128,6),(885627,7),(951229,7),(980896,7),(507360,7)]) (speedPick (marker5 tc525) oc525) (by decide +kernel) (bc z512 (bc z513 (bc z519 (bc z520 (bc z521 (bc z522 (bc z523 (bc z524 ball_nil)))))))) (by decide +kernel)
lemma z526:V 2738041875894 6442535958 us4095 9:=trC 0x98b44f34c40e44da508d47d18938129467ca1c7989988901945944 z525 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095:root 4095:=extension 4095 6 us4095 (fun w:Nat=>if w=63 then qn24 else if w=4032 then qn10 else if w=258048 then qn25 else if w=16515072 then qn26 else if w=qn18 then qn27 else if w=qn12 then qn28 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn36,143881420800,6),(qn44,277034303488,6),(qn11, qn46,6),(qn51, qn52,6),(1512633994240,1099511696384,6),(qn37,277025390602,6),(qn50,137506062342,6),(3034397057024,2476051267584,6),(qn11, qn35,6),(qn50,1237017690118,6),(qn36,418759327744,6),(qn47, qn48,6),(2735894383924,2409476738068,8),(3219092368768,6456691712,9),(qn53,2617782651904,8),(2725156924074,345744869386,8),(2738041875894,75162012694,9),(2738041875894,6442535958,9)]) (by decide +kernel) (bc z404 (bc z405 (bc z406 (bc z407 (bc z408 (bc z409 (bc z410 (bc z417 (bc z418 (bc z419 (bc z420 (bc z421 (bc z444 (bc z466 (bc z473 (bc z488 (bc z509 (bc z526 ball_nil)))))))))))))))))))
lemma z527:V 11983725 11552780 qa58 8:=trC 0x4855465c85073093ca44c38b5013c244430350d44e55050f z150 (by decide +kernel)
lemma z528:V 732695275 44566538 qa58 8:=trC 0x4855465c84c76096ca74c64b4c16c27445c34cd74e5506cf z150 (by decide +kernel)
lemma z529:V 30576 9792 qa9 4:=trC 0x204245286241282183307348389 z138 (by decide +kernel)
lemma z530:V 3003 2562 qa9 4:=trC 0x2052c22482042411472462032c9 z57 (by decide +kernel)
lemma z531:V 56589 3076 qa9 4:=trC 0x2052c22883043c13873c6303309 z57 (by decide +kernel)
lemma z532:V 65520 11840 qa9 6:=trC 0x2052c62472882012822c32443093ca34b38c z148 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z533:V 65535 11846 qa9 8:=ePV (Q:=11846) (M:=65535) (A:=qa9) (K:=8) (target:=11846) (ngoal:=53689) (mQ:=qn6) (guard:=8521760) (binit:=8796387) (lanes:=[(30576,5),(3003,5),(56589,5),(65520,7)]) (by decide +kernel) (bc z529 (bc z530 (bc z531 (bc z532 ball_nil)))) (by decide +kernel)
lemma z534:V 869216307 46727186 qa58 8:=trC 0x4895cc4ca58b30544834640760d75064e70f644603 z533 (by decide +kernel)
lemma z535:V 494262080 74531840 qa58 8:=trC 0x48954c50a58b18550848658760d6d068e70f6016c4702403 z533 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z536:V qn1 117001246 qa58 12:=ePV (Q:=117001246) (M:=qn1) (A:=qa58) (K:=12) (target:=117001246) (ngoal:=956740577) (mQ:=qn54) (guard:=8521760) (binit:=9320675) (lanes:=[(11983725,9),(732695275,9),(869216307,9),(494262080,9)]) (by decide +kernel) (bc z527 (bc z528 (bc z534 (bc z535 ball_nil)))) (by decide +kernel)
lemma z537:V 67662512127 6458788894 (inpA 4023) 12:=trC 0x79985c8de7da89d81b z536 (by decide +kernel)
lemma sol4023:root 4023:=killP (Ms:=67662512127) (Ks:=12) (by decide +kernel) z537
lemma z538:V 37008 4224 qa59 3:=trC 0x3c23011c4103 z0 (by decide +kernel)
lemma z539:V 48048 12928 qa59 6:=trC 0x3c23083453013471442c3246 z3 (by decide +kernel)
lemma z540:V 53469 4229 qa59 6:=trC 0x3c30c91c63813c73c4302388 z34 (by decide +kernel)
lemma z541:V 57582 8326 qa59 6:=trC 0x3c30c91c63813c73c4342348345 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z542:V 65535 12935 qa59 9:=ePV (Q:=12935) (M:=65535) (A:=qa59) (K:=9) (target:=12935) (ngoal:=52600) (mQ:=qn6) (guard:=8521760) (binit:=9054373) (lanes:=[(37008,4),(48048,7),(53469,7),(57582,7)]) (by decide +kernel) (bc z538 (bc z539 (bc z540 (bc z541 ball_nil)))) (by decide +kernel)
lemma z543:V qn29 6509561870 (inpA 2015) 9:=trC 0x8d074c14474884f6cb1432477cd64904174580e68a142646 z542 (by decide +kernel)
lemma sol2015:root 2015:=killP (Ms:=qn29) (Ks:=9) (by decide +kernel) z543
lemma z544:V 325 68 qa69 3:=trC 0x202181084183 z0 (by decide +kernel)
lemma z545:V 360 96 qa69 3:=trC 0x202181144143 z0 (by decide +kernel)
lemma z546:V 390 132 qa69 3:=trC 0x2021c1084203 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z547:V 511 244 qa69 7:=ePV (Q:=244) (M:=511) (A:=qa69) (K:=7) (target:=244) (ngoal:=267) (mQ:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(325,4),(360,4),(390,4)]) (by decide +kernel) (bc z544 (bc z545 (bc z546 ball_nil))) (by decide +kernel)
lemma z548:V 23622411648 6442533888 (inpA 3039) 7:=trC 0x8897c7808283801882406344385 z547 (by decide +kernel)
lemma sol3039:root 3039:=killP (Ms:=23622411648) (Ks:=7) (by decide +kernel) z548
lemma z549:V 872418612 67111956 (inpA 3837) 7:=trC 0x2c7288683741702686684 z547 (by decide +kernel)
lemma sol3837:root 3837:=killP (Ms:=872418612) (Ks:=7) (by decide +kernel) z549
lemma z550:V 53687094450 2147486738 (inpA 3965) 7:=trC 0x1c92c72887c38c1882886884 z547 (by decide +kernel)
lemma sol3965:root 3965:=killP (Ms:=53687094450) (Ks:=7) (by decide +kernel) z550
lemma z551:V 54 20 qa7 3:=trC 0x82081144103 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z552:V 511 212 qa7 7:=ePV (Q:=212) (M:=511) (A:=qa7) (K:=7) (target:=212) (ngoal:=299) (mQ:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(325,4),(54,4),(390,4)]) (by decide +kernel) (bc z9 (bc z551 (bc z10 ball_nil))) (by decide +kernel)
lemma z553:V 23991420288 6509560832 (inpA 3069) 7:=trC 0x2831c12027066446858897c7808 z552 (by decide +kernel)
lemma sol3069:root 3069:=killP (Ms:=23991420288) (Ks:=7) (by decide +kernel) z553
lemma z554:V 53687299200 2147552256 (inpA 3935) 7:=trC 0x7c38c18823464444051c92c7288 z552 (by decide +kernel)
lemma sol3935:root 3935:=killP (Ms:=53687299200) (Ks:=7) (by decide +kernel) z554
lemma z555:V 47244643116 4294969356 (inpA 2045) 7:=trC 0x2c32412028c68448058c98472c8 z552 (by decide +kernel)
lemma sol2045:root 2045:=killP (Ms:=47244643116) (Ks:=7) (by decide +kernel) z555
lemma z556:V 15744480 6304000 qa1 6:=trC 0x14918c1cb14a1c11843033425055485875c6 z185 (by decide +kernel)
lemma z557:V 24895200 7016960 qa1 8:=trC 0x14d18e1cf2502852c62c750154258360424940a44b4cc z154 (by decide +kernel)
lemma z558:V 777975 725510 qa1 8:=trC 0x14d18e1cf2502852c62c728424940a44b4cc z154 (by decide +kernel)
lemma z559:V 30409661 4195084 qa1 7:=trC 0x1431cc24650158a6045c750258b608 z36 (by decide +kernel)
lemma z560:V 28312443 2097930 qa1 7:=trC 0x14318c24650154a6045c750250b608 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z561:V 33554431 7287566 qa1 11:=ePV (Q:=7287566) (M:=33554431) (A:=qa1) (K:=11) (target:=7287566) (ngoal:=26266865) (mQ:=qn60) (guard:=545392672) (binit:=596519076) (lanes:=[(15744480,7),(24895200,9),(777975,9),(30409661,8),(28312443,8)]) (by decide +kernel) (bc z556 (bc z557 (bc z558 (bc z559 (bc z560 ball_nil))))) (by decide +kernel)
lemma z562:V 59070447095 6456691734 (inpA 4029) 11:=trC 0x1861c72082ca28930b34c38d44f40e7957d68178d98984454444904d1792894813 z561 (by decide +kernel)
lemma sol4029:root 4029:=killP (Ms:=59070447095) (Ks:=11) (by decide +kernel) z562
lemma z563:V 170 40 qa36 3:=trC 0x1421c1144143 z8 (by decide +kernel)
lemma z564:V 3822 620 qa36 6:=trC 0x1430492461c10c72c42c2248285 z16 (by decide +kernel)
lemma z565:V 1911 868 qa36 6:=trC 0x141103182149108244285 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z566:V 4095 876 qa36 8:=ePV (Q:=876) (M:=4095) (A:=qa36) (K:=8) (target:=876) (ngoal:=3219) (mQ:=qn2) (guard:=133152) (binit:=137316) (lanes:=[(170,4),(3822,7),(1911,7)]) (by decide +kernel) (bc z563 (bc z564 (bc z565 ball_nil))) (by decide +kernel)
lemma z567:V qn39 6442535936 (inpA 3835) 8:=trC 0x38644834540780a8cc7c988b7c28c4441883 z566 (by decide +kernel)
lemma sol3835:root 3835:=killP (Ms:=qn39) (Ks:=8) (by decide +kernel) z567
lemma z568:V qn39 6442535936 (inpA 3067) 8:=trC 0x40634844538728a34c34934b8827c48c1803 z566 (by decide +kernel)
lemma sol3067:root 3067:=killP (Ms:=qn39) (Ks:=8) (by decide +kernel) z568
lemma z569:V 3003 643 qa6 6:=trC 0x2c30c91c60c10c7104242248245 z34 (by decide +kernel)
lemma z570:V 48048 12928 qa6 6:=trC 0x2c33c91c63c1307104242348345 z34 (by decide +kernel)
lemma z571:V 3822 646 qa6 6:=trC 0x2c30c91c62812c72c4242248245 z34 (by decide +kernel)
lemma z572:V 53469 4229 qa6 6:=trC 0x3c10c21c33841c51863073c83c9 z72 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z573:V 65535 12935 qa6 9:=ePV (Q:=12935) (M:=65535) (A:=qa6) (K:=9) (target:=12935) (ngoal:=52600) (mQ:=qn6) (guard:=8521760) (binit:=9054370) (lanes:=[(3003,7),(48048,7),(3822,7),(53469,7)]) (by decide +kernel) (bc z569 (bc z570 (bc z571 (bc z572 ball_nil)))) (by decide +kernel)
lemma z574:V qn29 6509561870 (inpA 2031) 9:=trC 0x74c8d01447486cb84f1432476497cd04174568a80e142646 z573 (by decide +kernel)
lemma sol2031:root 2031:=killP (Ms:=qn29) (Ks:=9) (by decide +kernel) z574
lemma z575:V qn29 6509561870 (inpA 3581) 9:=trC 0x24c1d02042486cb64f6837478497cd8018c584a04e682 z573 (by decide +kernel)
lemma sol3581:root 3581:=killP (Ms:=qn29) (Ks:=9) (by decide +kernel) z575
lemma z576:V 170 130 qa32 3:=trC 0xc11441c3 z8 (by decide +kernel)
lemma z577:V 57582 8390 qa32 6:=trC 0x431493460c11c73c4385 z16 (by decide +kernel)
lemma z578:V 30583 9799 qa32 7:=trC 0x4414734134610930310c305348382 z308 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z579:V 65535 9927 qa32 9:=ePV (Q:=9927) (M:=65535) (A:=qa32) (K:=9) (target:=9927) (ngoal:=55608) (mQ:=qn31) (guard:=133152) (binit:=137381) (lanes:=[(170,4),(57582,7),(30583,8)]) (by decide +kernel) (bc z576 (bc z577 (bc z578 ball_nil))) (by decide +kernel)
lemma z580:V 906194358 67193878 (inpA 3838) 9:=trC 0x8220668e38a0811c564d6896842c875044c44328770f40b z579 (by decide +kernel)
lemma sol3838:root 3838:=killP (Ms:=906194358) (Ks:=9) (by decide +kernel) z580
lemma z581:V 221 197 qa70 4:=trC 0xc30c51c41c2186 z274 (by decide +kernel)
lemma z582:V 170 130 qa70 3:=trC 0xc20c11c4143 z0 (by decide +kernel)
lemma z583:V 3003 387 qa70 6:=trC 0xc20c80050c11472c3249246 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z584:V 4095 455 qa70 8:=ePV (Q:=455) (M:=4095) (A:=qa70) (K:=8) (target:=455) (ngoal:=3640) (mQ:=qn2) (guard:=133152) (binit:=137507) (lanes:=[(221,5),(170,4),(3003,7)]) (by decide +kernel) (bc z581 (bc z582 (bc z583 ball_nil))) (by decide +kernel)
lemma z585:V 64424513340 4294970396 (inpA 2046) 8:=trC 0x1441421031018cc84a88b8098c8846887805 z584 (by decide +kernel)
lemma sol2046:root 2046:=killP (Ms:=64424513340) (Ks:=8) (by decide +kernel) z585
lemma z586:V 170 40 qa71 3:=trC 0x1c21411c3 z0 (by decide +kernel)
lemma z587:V 3549 332 qa71 5:=trC 0x1092c52c6284282003 z59 (by decide +kernel)
lemma z588:V 3003 808 qa71 6:=trC 0x1c32c90c61012c7104102248 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z589:V 4095 876 qa71 8:=ePV (Q:=876) (M:=4095) (A:=qa71) (K:=8) (target:=876) (ngoal:=3219) (mQ:=qn2) (guard:=133152) (binit:=137380) (lanes:=[(170,4),(3549,6),(3003,7)]) (by decide +kernel) (bc z586 (bc z587 (bc z588 ball_nil))) (by decide +kernel)
lemma z590:V qn39 6442535936 (inpA 2043) 8:=trC 0x4483453864072c44412022838cc7c980a88b z589 (by decide +kernel)
lemma sol2043:root 2043:=killP (Ms:=qn39) (Ks:=8) (by decide +kernel) z590
lemma z591:V qn39 6442535936 (inpA 3963) 8:=trC 0x3484454063877c48c188280334c34928a34b z589 (by decide +kernel)
lemma sol3963:root 3963:=killP (Ms:=qn39) (Ks:=8) (by decide +kernel) z591
lemma z592:V 1904 320 qa48 4:=trC 0x201243285282144186 z165 (by decide +kernel)
lemma z593:V 2448 384 qa48 3:=trC 0x2022c11041c3 z8 (by decide +kernel)
lemma z594:V 3549 453 qa48 6:=trC 0x2031090062c11c7282 z11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z595:V 4095 455 qa48 8:=ePV (Q:=455) (M:=4095) (A:=qa48) (K:=8) (target:=455) (ngoal:=3640) (mQ:=qn2) (guard:=133152) (binit:=137507) (lanes:=[(1904,5),(2448,4),(3549,7)]) (by decide +kernel) (bc z592 (bc z593 (bc z594 ball_nil))) (by decide +kernel)
lemma z596:V 64424513340 4294970396 (inpA 3807) 8:=trC 0x80984a8cc88b8058468c88870810c2844803 z595 (by decide +kernel)
lemma sol3807:root 3807:=killP (Ms:=64424513340) (Ks:=8) (by decide +kernel) z596
lemma z597:V 1006636860 67111964 (inpA 3823) 8:=trC 0x6896ca74c70b6856c67487070810c26c4683 z595 (by decide +kernel)
lemma sol3823:root 3823:=killP (Ms:=1006636860) (Ks:=8) (by decide +kernel) z597
lemma z598:V 2730 2600 qa21 4:=trC 0x2422462442c12451c3 z14 (by decide +kernel)
lemma z599:V 43530 10760 qa21 4:=trC 0x2422463442c13453c3 z14 (by decide +kernel)
lemma z600:V 61166 11884 qa21 7:=trC 0x24104434a1472c30463cc1c92823c538b388 z106 (by decide +kernel)
lemma z601:V 30583 10084 qa21 7:=trC 0x24404734114a20634930310c28530838238b z308 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z602:V 65535 12140 qa21 9:=ePV (Q:=12140) (M:=65535) (A:=qa21) (K:=9) (target:=12140) (ngoal:=53395) (mQ:=qn6) (guard:=8521760) (binit:=8788260) (lanes:=[(2730,5),(43530,5),(61166,8),(30583,8)]) (by decide +kernel) (bc z598 (bc z599 (bc z600 (bc z601 ball_nil)))) (by decide +kernel)
lemma z603:V 920350080 81349632 (inpA 3831) 9:=trC 0x50a4c95cc58b68e64d75070f7066854484074c24415c4583 z602 (by decide +kernel)
lemma sol3831:root 3831:=killP (Ms:=920350080) (Ks:=9) (by decide +kernel) z603
lemma z604:V 41120 8320 qa42 3:=trC 0x3c11c2343144 z68 (by decide +kernel)
lemma z605:V 3003 643 qa42 6:=trC 0x2c10c21c32042c52c62472082c9 z72 (by decide +kernel)
lemma z606:V 48048 12928 qa42 6:=trC 0x2c13c21c3204305306247348309 z72 (by decide +kernel)
lemma z607:V 53469 4229 qa42 6:=trC 0x3c10c21c33841c51863073c83c9 z72 (by decide +kernel)
lemma z608:V 3822 646 qa42 6:=trC 0x2c10c21c32841c5186247288249 z72 (by decide +kernel)
lemma z609:V 57582 8326 qa42 6:=trC 0x3c10c21c33841c5186347388349 z72 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z610:V 65535 12935 qa42 9:=ePV (Q:=12935) (M:=65535) (A:=qa42) (K:=9) (target:=12935) (ngoal:=52600) (mQ:=qn6) (guard:=qn5) (binit:=37086701733) (lanes:=[(41120,4),(3003,7),(48048,7),(53469,7),(3822,7),(57582,7)]) (by decide +kernel) (bc z604 (bc z605 (bc z606 (bc z607 (bc z608 (bc z609 ball_nil)))))) (by decide +kernel)
lemma z611:V qn29 6509561870 (inpA 2047) 9:=trC 0x74c8d01447486cb84f1432476497cd04174568a80e142646 z610 (by decide +kernel)
lemma sol2047:root 2047:=killP (Ms:=qn29) (Ks:=9) (by decide +kernel) z611
lemma z612:V qn29 6509561870 (inpA 4093) 9:=trC 0x24c1d02042486cb64f6837478497cd8018c584a04e682 z610 (by decide +kernel)
lemma sol4093:root 4093:=killP (Ms:=qn29) (Ks:=9) (by decide +kernel) z612
lemma z613:V 45 33 qa5 3:=trC 0x2081143 z8 (by decide +kernel)
lemma z614:V 3647 563 qa5 6:=trC 0x30c92462472c4108285 z16 (by decide +kernel)
lemma z615:V 1731 643 qa5 4:=trC 0x21862441c5283 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z616:V 4095 691 qa5 8:=ePV (Q:=691) (M:=4095) (A:=qa5) (K:=8) (target:=691) (ngoal:=3404) (mQ:=qn2) (guard:=133152) (binit:=145508) (lanes:=[(45,4),(3647,7),(1731,5)]) (by decide +kernel) (bc z613 (bc z614 (bc z615 ball_nil))) (by decide +kernel)
lemma z617:V 53687299250 2147552274 (inpA 3966) 8:=trC 0x413471c47ca1434492c68cc10240828588b z616 (by decide +kernel)
lemma sol3966:root 3966:=killP (Ms:=53687299250) (Ks:=8) (by decide +kernel) z617
lemma z618:V 2605 556 qa18 4:=trC 0x1422c6084081245 z14 (by decide +kernel)
lemma z619:V 438 180 qa18 4:=trC 0x1422060841011c5203 z14 (by decide +kernel)
lemma z620:V 3126 1076 qa18 4:=trC 0x1422c60841012852c3 z14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z621:V 4095 1724 qa18 8:=ePV (Q:=1724) (M:=4095) (A:=qa18) (K:=8) (target:=1724) (ngoal:=2371) (mQ:=qn3) (guard:=133152) (binit:=145635) (lanes:=[(2605,5),(438,5),(3126,5)]) (by decide +kernel) (bc z618 (bc z619 (bc z620 ball_nil))) (by decide +kernel)
lemma z622:V 23997187456 6515328000 (inpA 3063) 8:=trC 0x58670988c2834c46477ca1c150568880b702 z621 (by decide +kernel)
lemma sol3063:root 3063:=killP (Ms:=23997187456) (Ks:=8) (by decide +kernel) z622
lemma z623:V 23991420310 6509560854 (inpA 3070) 8:=trC 0x10670988c2830446477ca1c128568880b702 z621 (by decide +kernel)
lemma sol3070:root 3070:=killP (Ms:=23991420310) (Ks:=8) (by decide +kernel) z623
lemma z624:V 53700406400 2160659456 (inpA 3959) 8:=trC 0x4c63491cc7c35c44471ca8c1585408882 z621 (by decide +kernel)
lemma sol3959:root 3959:=killP (Ms:=53700406400) (Ks:=8) (by decide +kernel) z624
lemma z625:V 10119590 9979910 (inpA 2039) 8:=trC 0x5c64495cc5c34c434704a1c15053885cb442 z621 (by decide +kernel)
lemma sol2039:root 2039:=killP (Ms:=10119590) (Ks:=8) (by decide +kernel) z625
lemma z626:V 61166 1222 qa32 7:=trC 0x453482470c93cc3cb34a0813843c3342 z367 (by decide +kernel)
lemma z627:V 30583 5447 qa32 7:=trC 0x14534b24814430a20720638c349 z55 (by decide +kernel)
def tc628:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (786,3,[16,272,768])) (.leaf (170,3,[34,160]))) (.branch 120 (.leaf (12306,3,[16,4112,12288])) (.branch 160 (.leaf (170,3,[10,136])) (.leaf (3003,5,[176,273,2184,2992]))))) (.branch 320 (.branch 240 (.leaf (20565,4,[80,16452,20480])) (.branch 280 (.leaf (17922,3,[1536,16384,17408])) (.leaf (45243,5,[176,4113,32904,32952,45056])))) (.branch 360 (.leaf (45243,5,[176,4113,32904,45232])) (.branch 400 (.leaf (17922,3,[16384,17408,17920])) (.leaf (30583,6,[112,1792,4369,17476,28672])))))) (.branch 680 (.branch 560 (.branch 480 (.leaf (3002,6,[176,272,2184,2992])) (.branch 520 (.leaf (61166,5,[102,224,17476,36488])) (.leaf (57582,5,[224,16612,49356,57344])))) (.branch 600 (.leaf (61166,6,[224,3584,17476,61064])) (.branch 640 (.leaf (61166,5,[224,3584,17476,59528,61160])) (.leaf (57582,6,[224,16452,49356,57344]))))) (.branch 800 (.branch 720 (.leaf (18146,4,[224,1538,16512,16610,17472])) (.branch 760 (.leaf (61166,5,[224,17476,36488,60942,61064])) (.leaf (3003,5,[176,273,2184,2232,2816])))) (.branch 840 (.leaf (30583,6,[1792,1904,4465,17476,28672])) (.branch 880 (.leaf (61166,5,[224,17476,36488,57344,61160])) (.leaf (30583,6,[1792,4465,17476,28672,28784])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc628:treeOK 65535 5575 tc628=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z628:V 65535 5575 qa32 9:=ePX (Q:=5575) (M:=65535) (A:=qa32) (K:=9) (target:=5575) (ngoal:=59960) (mQ:=qn31) (guard:=133152) (binit:=137317) (lanes:=[(170,4),(61166,8),(30583,8)]) (speedPick (marker5 tc628) oc628) (by decide +kernel) (bc z576 (bc z626 (bc z627 ball_nil))) (by decide +kernel)
lemma z629:V 64424759100 4295052316 (inpA 3582) 9:=trC 0xc214410310184e8d088f80d8ca44c40b8898c6448407885 z628 (by decide +kernel)
lemma sol3582:root 3582:=killP (Ms:=64424759100) (Ks:=9) (by decide +kernel) z629
lemma z630:V 721622 66054 qa26 5:=trC 0x4484c9407445246404082443441 z59 (by decide +kernel)
lemma z631:V 1014720 76544 qa26 6:=trC 0x4494cc48b40a3013843434c21c5408447446 z185 (by decide +kernel)
lemma z632:V 507360 108800 qa26 7:=trC 0x44348c3c64091c140a3c430234b345488 z36 (by decide +kernel)
lemma z633:V 45243 4227 qa72 5:=trC 0x3483c9307145346344343 z59 (by decide +kernel)
lemma z634:V 56784 5312 qa72 6:=trC 0x3c13823032c42852061c7289 z72 (by decide +kernel)
lemma z635:V 61166 1222 qa72 6:=trC 0x34a3471440413cc3c91c61c338b388345382 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z636:V 65535 5319 qa72 8:=ePV (Q:=5319) (M:=65535) (A:=qa72) (K:=8) (target:=5319) (ngoal:=60216) (mQ:=qn6) (guard:=133152) (binit:=137314) (lanes:=[(45243,6),(56784,7),(61166,7)]) (by decide +kernel) (bc z633 (bc z634 (bc z635 ball_nil))) (by decide +kernel)
lemma z637:V 980925 41741 qa26 8:=trC 0x44e4d048f4cd4ca48c44b4491c64c84474c50824c44c3 z636 (by decide +kernel)
lemma z638:V 1014750 76558 qa26 8:=trC 0x44d4d048f40e44948c40b48a1c5488447446081484483 z285 (by decide +kernel)
lemma z639:V 53469 4229 qa33 5:=trC 0x3883c9307305386304082303 z59 (by decide +kernel)
lemma z640:V 57582 8326 qa33 5:=trC 0x3883c9347345386384082383381 z59 (by decide +kernel)
lemma z641:V 65520 12928 qa33 6:=trC 0x3813c4303342289185 z383 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z642:V 65535 12935 qa33 8:=ePV (Q:=12935) (M:=65535) (A:=qa33) (K:=8) (target:=12935) (ngoal:=52600) (mQ:=qn6) (guard:=133152) (binit:=137378) (lanes:=[(53469,6),(57582,6),(65520,7)]) (by decide +kernel) (bc z639 (bc z640 (bc z641 ball_nil))) (by decide +kernel)
lemma z643:V 777975 100871 qa26 8:=trC 0x44f4d04cd40e4cb44c4c944a1c7448145446444 z642 (by decide +kernel)
def tc644:TreeB:=(.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (660,3,[528,640])) (.leaf (795520,3,[896,262144,270592,532992]))) (.branch 120 (.leaf (197204,5,[20,528,576,66112])) (.branch 160 (.leaf (980896,6,[928,34720,270592,554496])) (.leaf (304128,3,[9216,33792]))))) (.branch 280 (.branch 240 (.leaf (507360,6,[480,15360,33824,67648,270592])) (.leaf (980896,6,[928,62496,270592,554496]))) (.branch 320 (.leaf (164500,5,[20,528,640,33408])) (.branch 360 (.leaf (263068,5,[28,528,262172,262408])) (.leaf (1014720,4,[960,68544,270592,458752,555520])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (557600,3,[544,524800])) (.leaf (328000,3,[320,65600]))) (.branch 520 (.leaf (960416,6,[928,33824,270592,426400,534016])) (.branch 560 (.leaf (660,3,[20,528])) (.leaf (1014720,7,[30720,31680,67648,270592,541184]))))) (.branch 720 (.branch 640 (.leaf (721622,5,[704,726,66242,524816])) (.branch 680 (.leaf (688821,5,[672,693,33441,524816])) (.leaf (507360,6,[15360,15840,33824,68064,270592])))) (.branch 760 (.leaf (980896,6,[928,270592,554496,587296])) (.branch 800 (.leaf (951229,6,[928,32829,295229,524816])) (.leaf (984030,6,[960,65630,328030,524816])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc644:treeOK qn0 109327 tc644=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z644:V qn0 109327 qa26 10:=ePX (Q:=109327) (M:=qn0) (A:=qa26) (K:=10) (target:=109327) (ngoal:=939248) (mQ:=qn38) (guard:=qn5) (binit:=35995920612) (lanes:=[(721622,6),(1014720,7),(507360,8),(980925,9),(1014750,9),(777975,9)]) (speedPick (marker5 tc644) oc644) (by decide +kernel) (bc z630 (bc z631 (bc z632 (bc z637 (bc z638 (bc z643 ball_nil)))))) (by decide +kernel)
lemma z645:V 66572251070 6442535966 (inpA 3551) 10:=trC 0x8528d48937d08117cd84f80e80b84c24884a8098468070c3845844041842 z644 (by decide +kernel)
lemma sol3551:root 3551:=killP (Ms:=66572251070) (Ks:=10) (by decide +kernel) z645
lemma z646:V 208944 77824 qa50 3:=trC 0x342144446301103405 z50 (by decide +kernel)
lemma z647:V 13104 12544 qa50 3:=trC 0x342144246301103205 z50 (by decide +kernel)
lemma z648:V 41130 41090 qa50 4:=trC 0x3423443c11c5343 z14 (by decide +kernel)
lemma z649:V 2925 2593 qa60 5:=trC 0x2441862480022c32052c1 z19 (by decide +kernel)
lemma z650:V 23085 2593 qa60 5:=trC 0x2443062480022c33853072c1 z19 (by decide +kernel)
lemma z651:V 1752 208 qa29 3:=trC 0x1822442461c1283 z50 (by decide +kernel)
lemma z652:V 365 324 qa29 3:=trC 0x182006201203205 z50 (by decide +kernel)
lemma z653:V 2885 324 qa29 3:=trC 0x1822440062012c32c5 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z654:V 4095 470 qa29 6:=ePV (Q:=470) (M:=4095) (A:=qa29) (K:=6) (target:=470) (ngoal:=3625) (mQ:=qn2) (guard:=133152) (binit:=141474) (lanes:=[(1752,4),(365,4),(2885,4)]) (by decide +kernel) (bc z651 (bc z652 (bc z653 ball_nil))) (by decide +kernel)
lemma z655:V 32760 3760 qa60 6:=trC 0x24730a3043012c938c38638328834b345342 z654 (by decide +kernel)
lemma z656:V 14016 1664 qa60 3:=trC 0x2423041862813431c5 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z657:V 32767 3763 qa60 8:=ePV (Q:=3763) (M:=32767) (A:=qa60) (K:=8) (target:=3763) (ngoal:=29004) (mQ:=qn55) (guard:=8521760) (binit:=9574562) (lanes:=[(2925,6),(23085,6),(32760,7),(14016,4)]) (by decide +kernel) (bc z649 (bc z650 (bc z655 (bc z656 ball_nil)))) (by decide +kernel)
lemma z658:V 978670 58566 qa50 8:=trC 0x34a44d3471440413cc4cf3c91c61c34cb48e4c84854c2 z657 (by decide +kernel)
lemma z659:V 489328 95552 qa50 7:=trC 0x34214544b24830114440a20738320648c449 z55 (by decide +kernel)
def tc660:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (170,3,[136,160])) (.leaf (41194,5,[74,224,224,32904]))) (.branch 120 (.leaf (48048,5,[176,2992,4368,34944])) (.leaf (766139,6,[176,69659,557192,720896])))) (.branch 240 (.branch 200 (.leaf (170,3,[10,136])) (.leaf (48059,6,[11,176,2816,4529,34952]))) (.branch 280 (.leaf (41130,4,[10,160,8226])) (.branch 320 (.leaf (45832,4,[768,4360,32776])) (.leaf (766128,5,[176,69648,557184,721072])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (58888,4,[1536,17416,32776])) (.leaf (43690,5,[160,2560,34952,43680]))) (.branch 480 (.leaf (48059,6,[176,2816,4379,4539,34952])) (.branch 520 (.leaf (41514,4,[10,512,8706,32776])) (.leaf (43690,5,[10,160,2570,34952]))))) (.branch 640 (.branch 600 (.leaf (48059,6,[176,2992,4379,34952])) (.leaf (766139,6,[11,176,69809,557192,720896]))) (.branch 680 (.leaf (24744,5,[136,16392,16552])) (.branch 720 (.leaf (487536,6,[112,278592,348240,458752])) (.leaf (838656,3,[3072,279552,786432])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc660:treeOK qn0 128455 tc660=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z660:V qn0 128455 qa50 10:=ePX (Q:=128455) (M:=qn0) (A:=qa50) (K:=10) (target:=128455) (ngoal:=920120) (mQ:=qn16) (guard:=545392672) (binit:=579230118) (lanes:=[(208944,4),(13104,4),(41130,5),(978670,9),(489328,8)]) (speedPick (marker5 tc660) oc660) (by decide +kernel) (bc z646 (bc z647 (bc z648 (bc z658 (bc z659 ball_nil))))) (by decide +kernel)
lemma z661:V 64440487740 4310780956 (inpA 3575) 10:=trC 0x54e8523ca3c60c25d08d484c8485c458f89340b40710350d811589585581 z660 (by decide +kernel)
lemma sol3575:root 3575:=killP (Ms:=64440487740) (Ks:=10) (by decide +kernel) z661
lemma z662:V 30576 12864 qa9 5:=trC 0x208289247246244302383341 z59 (by decide +kernel)
lemma z663:V 3003 643 qa9 5:=trC 0x2082c92472c62c40022c3 z59 (by decide +kernel)
lemma z664:V 48048 12928 qa9 5:=trC 0x2082c92472c62c43023c3341 z59 (by decide +kernel)
lemma z665:V 56797 4293 qa9 7:=trC 0x20310c3060091011ca3c43c72823cb385388 z36 (by decide +kernel)
def tc666:TreeB:=(.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (37008,3,[144,32896])) (.branch 80 (.leaf (2720,3,[160,2176])) (.leaf (153,3,[136,144])))) (.branch 200 (.branch 160 (.leaf (30576,5,[112,8816,17472,28672])) (.leaf (20749,4,[13,16388,16396,20480]))) (.branch 240 (.leaf (1632,3,[96,1088])) (.leaf (30583,6,[112,8743,17476,28672]))))) (.branch 400 (.branch 320 (.leaf (937,5,[9,136,160,672])) (.branch 360 (.leaf (20560,3,[16448,20480])) (.leaf (1244,3,[12,136,208,1092])))) (.branch 480 (.branch 440 (.leaf (30576,5,[112,1904,8736,17472])) (.leaf (56797,7,[208,221,17476,34952,53248]))) (.branch 520 (.leaf (3003,5,[11,176,546,819])) (.leaf (3003,5,[176,546,2184,2187])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (56589,4,[13,17412,34824,53248])) (.branch 640 (.leaf (20560,3,[80,16448])) (.leaf (3003,6,[11,187,546,2184])))) (.branch 760 (.branch 720 (.leaf (56797,6,[13,208,17476,34952,53248])) (.leaf (56589,4,[13,34824,52236,53248]))) (.branch 800 (.leaf (48048,5,[176,8736,34944,47232])) (.leaf (3003,5,[11,546,2184,2827]))))) (.branch 960 (.branch 880 (.leaf (30583,6,[112,8738,17476,28672,28679])) (.branch 920 (.leaf (4095,6,[15,240,2730,3276])) (.leaf (30576,4,[112,1360,17472])))) (.branch 1040 (.branch 1000 (.leaf (30576,5,[8736,17472,28672,30464])) (.leaf (4095,6,[15,240,1638,3276]))) (.branch 1080 (.leaf (3003,4,[176,2184,2448])) (.leaf (1632,3,[96,544])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc666:treeOK 65535 12999 tc666=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z666:V 65535 12999 qa9 9:=ePX (Q:=12999) (M:=65535) (A:=qa9) (K:=9) (target:=12999) (ngoal:=52536) (mQ:=qn31) (guard:=8521760) (binit:=8796387) (lanes:=[(30576,6),(3003,6),(48048,6),(56797,8)]) (speedPick (marker5 tc666) oc666) (by decide +kernel) (bc z662 (bc z663 (bc z664 (bc z665 ball_nil)))) (by decide +kernel)
lemma z667:V 58888031670 6509562902 (inpA 3951) 9:=trC 0x6491c57cd04174c7488d014470b70788f74368a64680e742 z666 (by decide +kernel)
lemma sol3951:root 3951:=killP (Ms:=58888031670) (Ks:=9) (by decide +kernel) z667
lemma z668:V 24678 8262 qa33 4:=trC 0x383181385344142 z274 (by decide +kernel)
lemma z669:V 26208 9792 qa33 4:=trC 0x383181285344142246 z274 (by decide +kernel)
def tc670:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (56589,4,[13,3328,4353,34824])) (.branch 80 (.leaf (61152,5,[224,3584,8736,8928,34944])) (.leaf (26464,5,[96,1792,8736,8992])))) (.branch 200 (.branch 160 (.leaf (24672,3,[96,16448])) (.leaf (16604,4,[12,16,136,208]))) (.branch 240 (.leaf (24672,3,[8224,24576])) (.leaf (57582,5,[14,224,8226,8418,32904]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (41120,3,[160,8224,32928])) (.leaf (3808,4,[224,544,2176]))) (.branch 400 (.leaf (221,4,[17,136,208])) (.leaf (3341,3,[13,257,2056])))) (.branch 520 (.branch 480 (.leaf (57568,5,[224,32896,41120])) (.leaf (16540,4,[12,16,144,152]))) (.branch 560 (.leaf (56797,6,[13,208,3328,4369,34952])) (.leaf (56784,4,[208,3328,4368,35024])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (26464,5,[96,1792,8800,8992])) (.leaf (61152,6,[224,3808,8736,34944]))) (.branch 720 (.leaf (57582,6,[224,238,8226,32904])) (.leaf (21517,4,[8,13,4097,5121])))) (.branch 840 (.branch 800 (.leaf (56797,6,[13,208,3328,4369,35032])) (.leaf (16541,5,[13,17,144,153]))) (.branch 880 (.leaf (56589,4,[13,3328,4365,34824])) (.leaf (56797,6,[13,208,4561,7441,34952]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (24688,5,[16,112,16464])) (.leaf (30583,5,[112,1904,4369,10018,10023]))) (.branch 1040 (.leaf (30577,6,[112,1792,4369,8736,8737])) (.leaf (25953,5,[96,257,8225,8289,9505])))) (.branch 1160 (.branch 1120 (.leaf (30583,6,[112,1792,4369,10018,10023])) (.leaf (25952,5,[96,8224,8480,9504]))) (.branch 1200 (.leaf (61152,6,[3584,3808,8736,34944])) (.leaf (53469,5,[13,208,32904,37017])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc670:treeOK 65535 9927 tc670=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z670:V 65535 9927 qa33 9:=ePX (Q:=9927) (M:=65535) (A:=qa33) (K:=9) (target:=9927) (ngoal:=55608) (mQ:=qn31) (guard:=2080) (binit:=2340) (lanes:=[(24678,5),(26208,5)]) (speedPick (marker5 tc670) oc670) (by decide +kernel) (bc z668 (bc z669 ball_nil)) (by decide +kernel)
lemma z671:V 906194358 67193878 (inpA 3055) 9:=trC 0x70f40b40710364d3491c504175044c44814468e70a686442 z670 (by decide +kernel)
lemma sol3055:root 3055:=killP (Ms:=906194358) (Ks:=9) (by decide +kernel) z671
lemma z672:V 13897077 1049904 qa43 6:=trC 0x4895cc58b50a1815c4583482185148586 z185 (by decide +kernel)
lemma z673:V 13581504 730112 qa43 6:=trC 0x48a5c75844c15cc5c92861c330b448405342 z92 (by decide +kernel)
lemma z674:V 11980845 1228832 qa43 6:=trC 0x48a5475c450150c5c930b3c8445382 z92 (by decide +kernel)
lemma z675:V 7720989 1163280 qa43 6:=trC 0x48a54758450150c58910630b3c8405382 z92 (by decide +kernel)
lemma z676:V 13581555 730160 qa43 8:=trC 0x48d5ce58f4d01852c62872c22832c448944a40b5cc z154 (by decide +kernel)
lemma z677:V 6030807 1574160 qa43 7:=trC 0x48358c4c650910a0444874821c5508 z36 (by decide +kernel)
def tc678:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (4719744,3,[1152,4195328])) (.leaf (5242900,3,[20,4194320]))) (.branch 120 (.leaf (9318435,4,[35,143360,532515,8519712])) (.leaf (4719744,3,[1152,524416])))) (.branch 240 (.branch 200 (.leaf (11448320,4,[176128,2129920,2662400,8519680])) (.leaf (8912930,3,[34,8388608,8388640]))) (.branch 280 (.leaf (7190208,6,[110592,532608,2131648,4260864])) (.branch 320 (.leaf (7720989,5,[118784,1064989,2129949,4259856])) (.leaf (5242900,3,[20,1048580])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (6124992,5,[1472,618624,1597824,4260864])) (.leaf (13897077,7,[3392,3445,1048836,4195344,8390688]))) (.branch 480 (.leaf (13581504,6,[208896,532608,4260864,8522944])) (.leaf (11980845,6,[45,184320,1064964,2129965,8519712])))) (.branch 600 (.branch 560 (.leaf (11980845,5,[45,184365,1064964,2129965,8519712])) (.leaf (1835012,3,[524292,1048580]))) (.branch 640 (.leaf (11796525,5,[45,1048580,2097160,10485800])) (.branch 680 (.leaf (11964460,6,[167936,1048580,2129928,8519712,11964416])) (.leaf (11983725,6,[2925,184365,1065220,2130440,8521760]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (11980845,6,[45,184320,1064964,8519712,9850917])) (.leaf (9437220,3,[36,1048580]))) (.branch 840 (.leaf (7190208,5,[1728,110592,534208,2131648,4260864])) (.leaf (6030807,6,[1472,524418,524439,1048855,4195344])))) (.branch 960 (.branch 920 (.leaf (10226151,6,[39,524418,1048836,8391136])) (.leaf (561280,3,[32896,524416]))) (.branch 1000 (.leaf (6030784,5,[1472,524416,4195328,5244160])) (.branch 1040 (.leaf (659584,3,[131200,524416])) (.leaf (2666498,4,[2,532482,2129920,2621440])))))) (.branch 1280 (.branch 1160 (.branch 1120 (.leaf (11980845,5,[45,184320,1065005,2129965,8519712])) (.leaf (11448363,5,[43,176171,532523,2129928,8519712]))) (.branch 1200 (.leaf (6030807,6,[23,1472,524418,1573271,4195344])) (.branch 1240 (.leaf (6030742,6,[22,1408,525718,1048836,4195344])) (.leaf (9850917,4,[37,151552,1064997,8519712]))))) (.branch 1360 (.branch 1320 (.leaf (6030807,6,[23,1472,1573254,4719762])) (.leaf (9437220,3,[36,8388640]))) (.branch 1400 (.leaf (9853285,6,[37,2405,153920,1065220,8521760])) (.branch 1440 (.leaf (13573248,6,[200704,524416,4260864,8521728,13570048])) (.leaf (6125015,7,[23,1472,618626,1597830,4260880]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc678:treeOK 16777215 1828144 tc678=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z678:V 16777215 1828144 qa43 11:=ePX (Q:=1828144) (M:=16777215) (A:=qa43) (K:=11) (target:=1828144) (ngoal:=14949071) (mQ:=qn62) (guard:=qn5) (binit:=38160976164) (lanes:=[(13897077,7),(13581504,7),(11980845,7),(7720989,7),(13581555,9),(6030807,8)]) (speedPick (marker5 tc678) oc678) (by decide +kernel) (bc z672 (bc z673 (bc z674 (bc z675 (bc z676 (bc z677 ball_nil)))))) (by decide +kernel)
lemma z679:V 67662512064 6458788864 (inpA 3999) 11:=trC 0x7938568d88977d48153073ca44c40b3483893013c444640534238378d8508d28917ce80f z678 (by decide +kernel)
lemma sol3999:root 3999:=killP (Ms:=67662512064) (Ks:=11) (by decide +kernel) z679
lemma z680:V 3993615 1589262 qa14 5:=trC 0x3053c834638748954c4ca50b z135 (by decide +kernel)
lemma z681:V 1911 1030 qa8 4:=trC 0x5088004141206243289 z57 (by decide +kernel)
lemma z682:V 47883 10250 qa8 4:=trC 0x40450062012422c33073483c9 z138 (by decide +kernel)
lemma z683:V 53469 16524 qa8 4:=trC 0x40850060811821c33073883c9 z138 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z684:V 65535 27790 qa8 7:=ePV (Q:=27790) (M:=65535) (A:=qa8) (K:=7) (target:=27790) (ngoal:=37745) (mQ:=qn31) (guard:=133152) (binit:=141474) (lanes:=[(1911,5),(47883,5),(53469,5)]) (by decide +kernel) (bc z681 (bc z682 (bc z683 ball_nil))) (by decide +kernel)
lemma z685:V 6125015 1655830 qa14 7:=trC 0x1041851c620728830934a38b40c48d4ce50f590 z684 (by decide +kernel)
lemma z686:V 45243 8202 qa8 4:=trC 0x50c20c80041473063c3349 z57 (by decide +kernel)
lemma z687:V 47883 8202 qa8 4:=trC 0x50c20c82042c12473063c3349 z57 (by decide +kernel)
lemma z688:V 3549 1036 qa8 4:=trC 0x50c20880040812062c3289 z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z689:V 65535 25614 qa8 7:=ePV (Q:=25614) (M:=65535) (A:=qa8) (K:=7) (target:=25614) (ngoal:=39921) (mQ:=qn34) (guard:=8521760) (binit:=9054370) (lanes:=[(1911,5),(45243,5),(47883,5),(3549,5)]) (by decide +kernel) (bc z681 (bc z686 (bc z687 (bc z688 ball_nil)))) (by decide +kernel)
lemma z690:V 3994575 1589262 qa14 7:=trC 0x1852482462073093cc34a38b48d5504ce50f z689 (by decide +kernel)
lemma z691:V 6656025 65560 qa14 4:=trC 0x50c20084845415873063c3409 z57 (by decide +kernel)
lemma z692:V 13897077 1051668 qa14 6:=trC 0x50070884815c25835044892ca48c z174 (by decide +kernel)
lemma z693:V 13372659 527378 qa14 6:=trC 0x50070484815c25834c44892ca5cc z174 (by decide +kernel)
lemma z694:V 11274987 526346 qa14 6:=trC 0x1441434895cc54b4ca1855c84c75c6 z383 (by decide +kernel)
lemma z695:V 162279 18438 qa14 6:=trC 0x14404330944c34b38a185448447306 z383 (by decide +kernel)
lemma z696:V 7604061 1049628 qa14 6:=trC 0x50c608700808124220328448954a50b58c z148 (by decide +kernel)
lemma z697:V 7188507 589850 qa14 6:=trC 0x50c60470083013c234340448954a4cb58c z148 (by decide +kernel)
lemma z698:V 15470331 527386 qa14 8:=trC 0x1450c314448b5cf54d58e4cc1864ca4c84894c7 z389 (by decide +kernel)
lemma z699:V 7722845 1131548 qa14 8:=trC 0x90cc08a10b18508800648d55050e58f481544582403 z533 (by decide +kernel)
def tc700:TreeB:=(.branch 800 (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (35336,3,[2560,34816])) (.leaf (24835,4,[256,8450,16640,24576]))) (.branch 120 (.leaf (4792338,4,[73728,4259856,4718592])) (.branch 160 (.leaf (162279,6,[2496,8322,16644,161824])) (.leaf (5058579,5,[532482,4259856,4980736,5058560]))))) (.branch 280 (.branch 240 (.leaf (2099720,3,[2560,2099200])) (.leaf (49673,4,[512,16896,33288,49152]))) (.branch 320 (.leaf (10370,3,[2176,10240])) (.branch 360 (.leaf (7720989,6,[118784,2129928,3194892,4259856,7602176])) (.leaf (61455,4,[8194,24582,32776,61440])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (162279,5,[2496,8322,18884,161824])) (.leaf (523,3,[514,520]))) (.branch 520 (.leaf (6389784,3,[98304,4259856,6291456])) (.branch 560 (.leaf (7188507,6,[110592,2129928,2662410,4259856,7077888])) (.leaf (162279,6,[2496,8322,16644,29127,159744]))))) (.branch 680 (.branch 640 (.leaf (10467,5,[2080,8192,8227,8322])) (.leaf (4981971,5,[1216,525506,4195344,4981954]))) (.branch 720 (.leaf (7188507,6,[110592,532482,4259856,7077888,7110664])) (.branch 760 (.leaf (11799405,6,[2880,1048836,2097672,11798560])) (.leaf (2600,3,[32,2080,2560]))))))) (.branch 1200 (.branch 1000 (.branch 880 (.branch 840 (.leaf (7188507,6,[110592,532482,2129928,7077888,7143440])) (.leaf (4981971,5,[1216,524418,4195344,4981952]))) (.branch 920 (.leaf (3994575,6,[62400,532610,1065220,2130888,3932160])) (.branch 960 (.leaf (5244180,4,[1280,1049860,4195344,5242880])) (.leaf (523,3,[9,512,520]))))) (.branch 1080 (.branch 1040 (.leaf (13372659,6,[3264,524418,4195344,13371424])) (.leaf (3994575,6,[62400,533442,1065220,2130440,3932160]))) (.branch 1120 (.leaf (2662410,3,[40960,532482,2621440])) (.branch 1160 (.leaf (2929355,5,[45056,45067,532610,2130632,2883584])) (.leaf (2099720,3,[520,2560])))))) (.branch 1400 (.branch 1280 (.branch 1240 (.leaf (7188507,6,[532482,2129928,4259856,4304912,7077888])) (.leaf (5058579,5,[77824,532482,4259856,5058560]))) (.branch 1320 (.leaf (7079643,6,[526018,2097672,2098888,4195344,7077888])) (.branch 1360 (.leaf (5059795,4,[533698,4260880,4980755,4990146])) (.leaf (3461965,5,[53248,53261,1065796,2130440,3407872]))))) (.branch 1520 (.branch 1440 (.leaf (2929355,5,[45056,45067,533186,2130440,2883584])) (.branch 1480 (.leaf (7188507,6,[110592,532482,4259856,5058579,7077888])) (.leaf (14945913,6,[1625,3648,2097672,4195344])))) (.branch 1560 (.leaf (6030807,6,[525762,1050052,4195344,6029312])) (.branch 1600 (.leaf (162242,5,[2496,16640,133120,162240])) (.leaf (162279,5,[2496,8322,16644,161824,162272]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc700:treeOK 16777215 1657886 tc700=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z700:V 16777215 1657886 qa14 11:=ePX (Q:=1657886) (M:=16777215) (A:=qa14) (K:=11) (target:=1657886) (ngoal:=15119329) (mQ:=1393796574908163946345982392040522594123775) (guard:=2398662340505216616480) (binit:=2548615337469479106789) (lanes:=[(3993615,6),(6125015,8),(3994575,8),(6656025,5),(13897077,7),(13372659,7),(11274987,7),(162279,7),(7604061,7),(7188507,7),(15470331,9),(7722845,9)]) (speedPick (marker5 tc700) oc700) (by decide +kernel) (bc z680 (bc z685 (bc z690 (bc z691 (bc z692 (bc z693 (bc z694 (bc z695 (bc z696 (bc z697 (bc z698 (bc z699 ball_nil)))))))))))) (by decide +kernel)
lemma z701:V 67645997055 6442535966 (inpA 4030) 11:=trC 0x7938d88567d4897815 z700 (by decide +kernel)
lemma sol4030:root 4030:=killP (Ms:=67645997055) (Ks:=11) (by decide +kernel) z701
lemma z702:V 24311 22672 qa73 6:=trC 0x14a1441c11cc049106385302 z92 (by decide +kernel)
lemma z703:V 913248 92416 qa73 6:=trC 0x14a1471442013cc4c94064833883c5342 z92 (by decide +kernel)
lemma z704:V 1016831 197016 qa73 8:=trC 0x3cb40c4cf44d48e z177 (by decide +kernel)
def tc705:TreeB:=(.branch 1080 (.branch 520 (.branch 240 (.branch 120 (.branch 40 (.leaf (393644,4,[12,416,131204,262408,393216])) (.branch 80 (.leaf (328000,3,[262400,327680])) (.leaf (393636,4,[131204,262400,393216,393220])))) (.branch 160 (.leaf (660,3,[20,132])) (.branch 200 (.leaf (328000,3,[65600,327680])) (.leaf (492000,5,[65600,196800,262400,491520]))))) (.branch 360 (.branch 280 (.leaf (393612,4,[12,262408,393216])) (.branch 320 (.leaf (372064,4,[11264,67648,360448,368896])) (.leaf (22164,5,[20,4228,5252,21504])))) (.branch 440 (.branch 400 (.leaf (393612,4,[12,131204,393216])) (.leaf (660,3,[20,528]))) (.branch 480 (.leaf (20048,3,[1024,2128,16912,19456])) (.leaf (339264,5,[11264,270592,271616,327680])))))) (.branch 800 (.branch 640 (.branch 560 (.leaf (7172,3,[2052,4100])) (.branch 600 (.leaf (459172,5,[65540,131204,262400,458752,458756])) (.leaf (356160,6,[16896,27648,67648,287488,327680])))) (.branch 720 (.branch 680 (.leaf (393644,4,[416,131212,262408,393216,393228])) (.leaf (287744,3,[270336,278528]))) (.branch 760 (.leaf (913248,6,[27648,67648,270592,901632])) (.leaf (885600,5,[262400,524800,590400,884736]))))) (.branch 920 (.branch 840 (.leaf (24276,6,[20,2112,6340,16912,23552])) (.branch 880 (.leaf (406532,4,[4,135172,270336,393216])) (.leaf (24311,6,[2114,2135,4228,16912,23552])))) (.branch 1000 (.branch 960 (.leaf (22197,4,[21,4245,16912,21504])) (.leaf (372075,6,[11,11275,67650,270600,360448]))) (.branch 1040 (.leaf (913248,5,[27648,67648,893184,901632])) (.leaf (24311,5,[2135,6359,16912,23552]))))))) (.branch 1640 (.branch 1360 (.branch 1200 (.branch 1120 (.leaf (492004,6,[65604,131204,262400,491520])) (.branch 1160 (.leaf (22197,5,[21,693,4228,16912])) (.leaf (759,5,[23,66,132,594])))) (.branch 1280 (.branch 1240 (.leaf (957,5,[29,132,528,792])) (.leaf (372064,5,[67648,270592,360448,360800]))) (.branch 1320 (.leaf (845625,5,[25,270600,541200,819225,844800])) (.leaf (880448,6,[27648,28480,67648,270592,541184]))))) (.branch 1480 (.branch 1400 (.leaf (13316,3,[4100,8196])) (.branch 1440 (.leaf (957,5,[29,132,165,528])) (.leaf (913248,6,[27648,67648,541184,642656,884736])))) (.branch 1560 (.branch 1520 (.leaf (24311,5,[2135,6342,16912,23552])) (.leaf (24311,6,[23,4228,16912,22197,23552]))) (.branch 1600 (.leaf (609344,4,[3136,19456,67648,589824])) (.leaf (492000,5,[65600,262400,295200,491520])))))) (.branch 1920 (.branch 1760 (.branch 1680 (.leaf (913248,6,[27648,67648,270592,372064,884736])) (.branch 1720 (.leaf (951229,6,[29,131204,262408,950800])) (.leaf (20048,3,[2128,3136,16912,19456])))) (.branch 1840 (.branch 1800 (.leaf (754423,6,[23,131204,524816,590418,753664])) (.leaf (393644,5,[131204,131212,262408,393216,393228]))) (.branch 1880 (.leaf (492015,6,[65615,131204,393612,491520])) (.leaf (372075,6,[11275,67650,270600,360448,360459]))))) (.branch 2040 (.branch 1960 (.leaf (24278,6,[2114,4228,16912,23552,24256])) (.branch 2000 (.leaf (759,5,[23,198,594])) (.leaf (492004,6,[4,65600,131204,262400,491520])))) (.branch 2120 (.branch 2080 (.leaf (710325,6,[21,135300,541200,688128,709632])) (.leaf (885627,6,[27,65602,262408,590418,884736]))) (.branch 2160 (.leaf (393644,4,[12,416,131204,393228,393480])) (.leaf (24311,6,[2135,4228,16912,23684]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc705:treeOK qn0 227736 tc705=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z705:V qn0 227736 qa73 10:=ePX (Q:=227736) (M:=qn0) (A:=qa73) (K:=10) (target:=227736) (ngoal:=820839) (mQ:=qn38) (guard:=133152) (binit:=137443) (lanes:=[(24311,7),(913248,7),(1016831,9)]) (speedPick (marker5 tc705) oc705) (by decide +kernel) (bc z702 (bc z703 (bc z704 ball_nil))) (by decide +kernel)
lemma z706:V 59070447040 6456691712 (inpA 4027) 10:=trC 0x30634744a3884093413822c54032847907d18d481289388b8cc5cf50d58e z705 (by decide +kernel)
lemma sol4027:root 4027:=killP (Ms:=59070447040) (Ks:=10) (by decide +kernel) z706
abbrev us3567:List Nat:=[63,4329327038400,258048,4329343549440, qn12, qn19, qn20, qn21, qn23, qn9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z707:V 255 50 [15,60,170] 4:=ePV (Q:=50) (M:=255) (A:=[15,60,170]) (K:=4) (target:=50) (ngoal:=205) (mQ:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z708:V 1020 200 qa51 4:=trC 0x103207101205144248142246 z707 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z709:V 1023 201 qa51 7:=ePV (Q:=201) (M:=1023) (A:=qa51) (K:=7) (target:=201) (ngoal:=822) (mQ:=16777215) (guard:=32) (binit:=34) (lanes:=[(1020,5)]) (by decide +kernel) (bc z708 ball_nil) (by decide +kernel)
lemma z710:V 2749460646440 10487816 us3567 7:=trC 0x9c56c92430c1547a4674a2c4a425c8 z709 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z711:V 15 9 [15,3,10] 3:=ePV (Q:=9) (M:=15) (A:=[15,3,10]) (K:=3) (target:=9) (ngoal:=6) (mQ:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z712:V 15 9 [15,3,42] 3:=trC 0x0 z711 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z713:V 63 9 [15,3,42] 4:=ePV (Q:=9) (M:=63) (A:=[15,3,42]) (K:=4) (target:=9) (ngoal:=54) (mQ:=255) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z712 ball_nil) (by decide +kernel)
lemma z714:V 438 34 qa44 4:=trC 0x1c50411c32061c2204 z713 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z715:V 511 99 qa44 7:=ePV (Q:=99) (M:=511) (A:=qa44) (K:=7) (target:=99) (ngoal:=412) (mQ:=qn0) (guard:=32) (binit:=34) (lanes:=[(438,5)]) (by decide +kernel) (bc z714 ball_nil) (by decide +kernel)
lemma z716:V 1924615112448 824700830720 us3567 7:=trC 0x6c87096879c2a03981245286704 z715 (by decide +kernel)
lemma z717:V 3024395176704 824700831744 us3567 7:=trC 0x6c87496879c2a439812452c6744 z715 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z718:V 15 9 [3,15,5] 3:=ePV (Q:=9) (M:=15) (A:=[3,15,5]) (K:=3) (target:=9) (ngoal:=6) (mQ:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z719:V 60 36 [15,60,21] 3:=trC 0xc2081144103 z718 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z720:V 63 36 [15,60,21] 4:=ePV (Q:=36) (M:=63) (A:=[15,60,21]) (K:=4) (target:=36) (ngoal:=27) (mQ:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z719 ball_nil) (by decide +kernel)
lemma z721:V 1752 1088 qa17 4:=trC 0x1c41022861831c1245 z720 (by decide +kernel)
lemma z722:V 216 136 qa61 3:=trC 0x1020c11c4183 z718 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z723:V 4095 428 qa61 6:=ePV (Q:=428) (M:=4095) (A:=qa61) (K:=6) (target:=428) (ngoal:=3667) (mQ:=qn3) (guard:=32) (binit:=34) (lanes:=[(216,4)]) (by decide +kernel) (bc z722 ball_nil) (by decide +kernel)
lemma z724:V 32760 3424 qa17 6:=trC 0x34b1c51c234830a18418130738c206203389 z723 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z725:V 1023 233 qa51 6:=ePV (Q:=233) (M:=1023) (A:=qa51) (K:=6) (target:=233) (ngoal:=790) (mQ:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z726:V 28086 3362 qa17 6:=trC 0x3491c51c304128738a3463441c22c8 z725 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z727:V 32767 3426 qa17 8:=ePV (Q:=3426) (M:=32767) (A:=qa17) (K:=8) (target:=3426) (ngoal:=29341) (mQ:=qn40) (guard:=133152) (binit:=137315) (lanes:=[(1752,5),(32760,7),(28086,7)]) (by decide +kernel) (bc z721 (bc z724 (bc z726 ball_nil))) (by decide +kernel)
lemma z728:V 2818197162601 2267753220104 us3567 8:=trC 0x6ce9c82450c254b60d90790448a74fa492c62c35cc z727 (by decide +kernel)
lemma z729:V 3126 34 qa82 4:=trC 0x2850412832c62822c4 z713 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z730:V 63 34 [63,7,9,36] 4:=ePV (Q:=34) (M:=63) (A:=[63,7,9,36]) (K:=4) (target:=34) (ngoal:=29) (mQ:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z731:V 63 34 qa44 4:=trC 0x0 z730 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z732:V 511 98 qa44 6:=ePV (Q:=98) (M:=511) (A:=qa44) (K:=6) (target:=98) (ngoal:=413) (mQ:=262143) (guard:=2080) (binit:=2145) (lanes:=[(438,5),(63,5)]) (by decide +kernel) (bc z714 (bc z731 ball_nil)) (by decide +kernel)
lemma z733:V 3647 546 qa82 6:=trC 0x2882c9247 z732 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z734:V 4095 866 qa82 8:=ePV (Q:=866) (M:=4095) (A:=qa82) (K:=8) (target:=866) (ngoal:=3229) (mQ:=qn3) (guard:=2080) (binit:=2147) (lanes:=[(3126,5),(3647,7)]) (by decide +kernel) (bc z729 (bc z733 ball_nil)) (by decide +kernel)
lemma z735:V 1924615227136 549823005696 us3567 8:=trC 0x6cb9c22453c868a98120438770ca036c6409 z734 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z736:V 1023 203 qa51 5:=ePV (Q:=203) (M:=1023) (A:=qa51) (K:=5) (target:=203) (ngoal:=820) (mQ:=33554431) (guard:=32) (binit:=32) (lanes:=[(1020,5)]) (by decide +kernel) (bc z708 ball_nil) (by decide +kernel)
lemma z737:V 14043 1555 qa74 5:=trC 0x1853090c32471c634a344288 z736 (by decide +kernel)
lemma z738:V 1755 194 [63,504,1170,2340] 4:=trC 0xc3247245244288286 z707 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z739:V 4095 486 [63,504,1170,2340] 6:=ePV (Q:=486) (M:=4095) (A:=[63,504,1170,2340]) (K:=6) (target:=486) (ngoal:=3609) (mQ:=qn2) (guard:=32) (binit:=33) (lanes:=[(1755,5)]) (by decide +kernel) (bc z738 ball_nil) (by decide +kernel)
lemma z740:V 32760 3888 qa74 6:=trC 0x30a18418130734b1c51c234838c206203389 z739 (by decide +kernel)
lemma z741:V 23405 2849 qa74 6:=trC 0x3091850c324738a3063043022c8 z725 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z742:V 32767 3891 qa74 8:=ePV (Q:=3891) (M:=32767) (A:=qa74) (K:=8) (target:=3891) (ngoal:=28876) (mQ:=qn55) (guard:=133152) (binit:=137314) (lanes:=[(14043,6),(32760,7),(23405,7)]) (by decide +kernel) (bc z737 (bc z740 (bc z741 ball_nil))) (by decide +kernel)
lemma z743:V 3849244905016 2199037938712 us3567 8:=trC 0x6cd9c724424154a74fa492c62c35cc70ea0828528258b z742 (by decide +kernel)
lemma z744:V 2730 130 qa75 4:=trC 0x2450411432c60c21c4 z713 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z745:V 511 102 qa44 5:=ePV (Q:=102) (M:=511) (A:=qa44) (K:=5) (target:=102) (ngoal:=409) (mQ:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z746:V 1911 326 qa75 5:=trC 0x248289287145286284 z745 (by decide +kernel)
lemma z747:V 3003 386 qa75 6:=trC 0xc32482c92c7145246244 z732 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z748:V 4095 454 qa75 8:=ePV (Q:=454) (M:=4095) (A:=qa75) (K:=8) (target:=454) (ngoal:=3641) (mQ:=qn3) (guard:=133152) (binit:=137379) (lanes:=[(2730,5),(1911,6),(3003,7)]) (by decide +kernel) (bc z744 (bc z746 (bc z747 ball_nil))) (by decide +kernel)
lemma z749:V 4124175240960 1649334553600 us3567 8:=trC 0x6ca74c70b6899c2a44a039816c6748707685 z748 (by decide +kernel)
lemma z750:V 28735 4131 qa17 5:=trC 0x348389307 z59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z751:V 255 116 [15,60,85] 4:=ePV (Q:=116) (M:=255) (A:=[15,60,85]) (K:=4) (target:=116) (ngoal:=139) (mQ:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z752:V 14040 5696 qa17 4:=trC 0x1c4348102286183307341245 z751 (by decide +kernel)
lemma z753:V 1755 712 qa61 4:=trC 0x104288286103247245 z751 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z754:V 4095 1004 qa61 6:=ePV (Q:=1004) (M:=4095) (A:=qa61) (K:=6) (target:=1004) (ngoal:=3091) (mQ:=qn3) (guard:=32) (binit:=33) (lanes:=[(1755,5)]) (by decide +kernel) (bc z753 ball_nil) (by decide +kernel)
lemma z755:V 32760 8032 qa17 6:=trC 0x34b1c51c234830a18418130738c206203389 z754 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z756:V 32767 8035 qa17 8:=ePV (Q:=8035) (M:=32767) (A:=qa17) (K:=8) (target:=8035) (ngoal:=24732) (mQ:=qn40) (guard:=8521760) (binit:=8788194) (lanes:=[(28735,6),(14040,5),(32760,7),(28086,7)]) (by decide +kernel) (bc z750 (bc z752 (bc z755 (bc z726 ball_nil)))) (by decide +kernel)
lemma z757:V 3024406711084 2473979807756 us3567 8:=trC 0x6ce9c82450c254b74fa492c62c35cc68d987a445c150a z756 (by decide +kernel)
lemma z758:V 3822 646 qa91 5:=trC 0x2882c9247245286284082283281 z59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z759:V 4095 646 qa91 6:=ePV (Q:=646) (M:=4095) (A:=qa91) (K:=6) (target:=646) (ngoal:=3449) (mQ:=4294967295) (guard:=32) (binit:=32) (lanes:=[(3822,6)]) (by decide +kernel) (bc z758 ball_nil) (by decide +kernel)
lemma z760:V 983295 131206 qa20 6:=trC 0x48b4094cc44a z759 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z761:V 63 53 [7,63,9,18] 4:=ePV (Q:=53) (M:=63) (A:=[7,63,9,18]) (K:=4) (target:=53) (ngoal:=10) (mQ:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z762:V 63 53 [7,63,73,146] 4:=trC 0x0 z761 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z763:V 511 181 [7,63,73,146] 6:=ePV (Q:=181) (M:=511) (A:=[7,63,73,146]) (K:=6) (target:=181) (ngoal:=330) (mQ:=qn0) (guard:=32) (binit:=33) (lanes:=[(63,5)]) (by decide +kernel) (bc z762 ball_nil) (by decide +kernel)
lemma z764:V 489216 156928 qa20 6:=trC 0x489407448283481242386304345 z763 (by decide +kernel)
lemma z765:V 3647 547 qa83 5:=trC 0x2882c9247 z59 (by decide +kernel)
lemma z766:V 4088 928 qa83 5:=trC 0x2882c92472822c3241 z745 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z767:V 4095 931 qa83 7:=ePV (Q:=931) (M:=4095) (A:=qa83) (K:=7) (target:=931) (ngoal:=3164) (mQ:=qn2) (guard:=2080) (binit:=2145) (lanes:=[(3647,6),(4088,6)]) (by decide +kernel) (bc z765 (bc z766 ball_nil)) (by decide +kernel)
lemma z768:V 921326 134278 qa20 7:=trC 0x48b4881850824cc4c94860c344a447484481 z767 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z769:V 32767 3554 qa17 7:=ePV (Q:=3554) (M:=32767) (A:=qa17) (K:=7) (target:=3554) (ngoal:=29213) (mQ:=qn55) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z770:V 908765 52612 qa20 7:=trC 0x48e28818508238b40d20720440a4cf2c94c62c33cc z769 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z771:V qn0 191878 qa20 9:=ePV (Q:=191878) (M:=qn0) (A:=qa20) (K:=9) (target:=191878) (ngoal:=856697) (mQ:=qn38) (guard:=8521760) (binit:=8788130) (lanes:=[(983295,7),(489216,7),(921326,8),(908765,8)]) (by decide +kernel) (bc z760 (bc z764 (bc z768 (bc z770 ball_nil)))) (by decide +kernel)
lemma z772:V 3093143227245 2817577191436 us3567 9:=trC 0x6d39cb2470c354f6119092456cd754a4ca481445d069298a90690250e z771 (by decide +kernel)
lemma z773:V 23069398 2097670 qa4 5:=trC 0x588609547585246544082583581 z59 (by decide +kernel)
lemma z774:V 61166 3660 qa62 4:=trC 0x34314904c2463c11c70ca04438234b345 z77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z775:V qn0 921420 qa62 7:=ePV (Q:=921420) (M:=qn0) (A:=qa62) (K:=7) (target:=921420) (ngoal:=127155) (mQ:=qn38) (guard:=32) (binit:=34) (lanes:=[(61166,5)]) (by decide +kernel) (bc z774 ball_nil) (by decide +kernel)
lemma z776:V 1004468128 940483328 qa4 7:=trC 0x58e6d23061c26ca50d6512855013c96107543886c474c5cf71358760370b z775 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z777:V 32767 25059 [7,28728,29120,4681,18724] 7:=ePV (Q:=25059) (M:=32767) (A:=[7,28728,29120,4681,18724]) (K:=7) (target:=25059) (ngoal:=7708) (mQ:=qn55) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z778:V 727351989 671777285 qa4 7:=trC 0x58b6ce1c508244850a64d1443c760c74f5064434c9 z777 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z779:V 4095 3256 [3591,3640,585,1170] 5:=ePV (Q:=3256) (M:=4095) (A:=[3591,3640,585,1170]) (K:=5) (target:=3256) (ngoal:=839) (mQ:=qn2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z780:V 30583 25200 qa92 5:=trC 0x28938c18628730a10430834b345 z779 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z781:V 65535 58104 qa92 7:=ePV (Q:=58104) (M:=65535) (A:=qa92) (K:=7) (target:=58104) (ngoal:=7431) (mQ:=qn6) (guard:=32) (binit:=33) (lanes:=[(30583,6)]) (by decide +kernel) (bc z780 ball_nil) (by decide +kernel)
lemma z782:V 519537120 472350976 qa4 7:=trC 0x58b5095cc54a6cf64d71068e1c3141504182447705488406 z781 (by decide +kernel)
lemma z783:V 31488990 2108174 qa4 8:=trC 0x58d6105cf54e5895cc54b5ca1c55c85875860815c45c3 z285 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z784:V qn1 1009756943 qa4 11:=ePV (Q:=1009756943) (M:=qn1) (A:=qa4) (K:=11) (target:=1009756943) (ngoal:=63984880) (mQ:=105312291668557186697918027683670432318895095400549111254310977535) (guard:=545392672) (binit:=579746021) (lanes:=[(23069398,6),(1004468128,8),(727351989,8),(519537120,8),(31488990,9)]) (by decide +kernel) (bc z773 (bc z776 (bc z778 (bc z782 (bc z783 ball_nil))))) (by decide +kernel)
lemma z785:V 4261664255934 4123252050974 us3567 11:=trC 0x6d79dc3cd2480c355265595a34b2460414d0759a5e54f2ca2c55d469699b98c2070c2951718a1d94e9499849d3 z784 (by decide +kernel)
lemma z786:V 30471 24836 qa76 5:=trC 0x248289287342383301345386304 z745 (by decide +kernel)
lemma z787:V 47883 41224 qa76 5:=trC 0x2482c92c73423c33013450c6304 z745 (by decide +kernel)
lemma z788:V 4095 348 qa76 6:=trC 0x2491411c4183102 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z789:V 65535 57692 qa76 8:=ePV (Q:=57692) (M:=65535) (A:=qa76) (K:=8) (target:=57692) (ngoal:=7843) (mQ:=qn31) (guard:=133152) (binit:=137378) (lanes:=[(30471,6),(47883,6),(4095,7)]) (by decide +kernel) (bc z786 (bc z787 (bc z788 ball_nil))) (by decide +kernel)
lemma z790:V 1044735 921692 qa62 8:=trC 0x34a3cc38b30944e4d048f40d z789 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z791:V qn0 925532 qa62 8:=ePV (Q:=925532) (M:=qn0) (A:=qa62) (K:=8) (target:=925532) (ngoal:=123043) (mQ:=qn16) (guard:=32) (binit:=31) (lanes:=[(1044735,9)]) (by decide +kernel) (bc z790 ball_nil) (by decide +kernel)
lemma z792:V 16777200 14808512 qa15 8:=trC 0x44e55224624254a4d05d42c82c45cc40d51120520150948f59328728358b z791 (by decide +kernel)
lemma z793:V 4088 3168 qa63 5:=trC 0x2822c3241 z745 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z794:V 4095 3175 qa63 6:=ePV (Q:=3175) (M:=4095) (A:=qa63) (K:=6) (target:=3175) (ngoal:=920) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(4088,6)]) (by decide +kernel) (bc z793 ball_nil) (by decide +kernel)
lemma z795:V 7798903 6357063 qa15 6:=trC 0x44854b14540750a14448958c406 z794 (by decide +kernel)
lemma z796:V 921326 1222 qa15 6:=trC 0x44a4471440414cc4c91c61c348b488445482 z92 (by decide +kernel)
lemma z797:V 12255419 10551427 qa15 7:=trC 0x44b5481454cc5c95460c340a507544 z767 (by decide +kernel)
lemma z798:V 987135 67015 qa15 8:=trC 0x44d4d048f40e249145041 z285 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z799:V 16777215 14808519 qa15 10:=ePV (Q:=14808519) (M:=16777215) (A:=qa15) (K:=10) (target:=14808519) (ngoal:=1968696) (mQ:=43556142965880123323311949751266331066367) (guard:=545392672) (binit:=562706657) (lanes:=[(16777200,9),(7798903,7),(921326,7),(12255419,8),(987135,9)]) (by decide +kernel) (bc z792 (bc z795 (bc z796 (bc z797 (bc z798 ball_nil))))) (by decide +kernel)
lemma z800:V 4124191215420 3848373619740 us3567 10:=trC 0x6d29d63ca3c60c29ce754a586cc6c83c4a5069199538938508198d713a1768b687383a0f z799 (by decide +kernel)
lemma z801:V 29183 179 qa84 6:=trC 0x30a38c34b z92 (by decide +kernel)
lemma z802:V 186925 133665 qa84 6:=trC 0x3093c50c324738a4464444422c8 z725 (by decide +kernel)
def tc803:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (107200,3,[192,8896,73856,98816])) (.leaf (24760,3,[56,8320,8336,16544]))) (.branch 120 (.leaf (112344,4,[192,74896,98328,99864])) (.leaf (186925,4,[5,4609,149541,163880,166400])))) (.branch 240 (.branch 200 (.leaf (45,3,[36,40])) (.leaf (164800,3,[704,131456,163840,164352]))) (.branch 280 (.leaf (45,3,[5,36])) (.branch 320 (.leaf (39461,4,[2084,4609,32800,32805,35328])) (.leaf (24760,3,[56,8192,8336,16544])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (168453,5,[0,131076,131077,163840,164352])) (.leaf (130591,6,[7,18436,74770,98328,101888]))) (.branch 480 (.leaf (172992,4,[448,8896,139648,163840,164352])) (.leaf (166405,4,[5,133124,163840])))) (.branch 600 (.branch 560 (.leaf (168453,3,[4609,131076,163845,164352])) (.leaf (8632,3,[56,288,384,8336]))) (.branch 640 (.leaf (262136,6,[448,149792,224688,229432,232960])) (.branch 680 (.leaf (186925,6,[149540,163880,163885,166400])) (.leaf (8632,3,[56,384,8336,8608]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (55841,4,[4609,18465,32800,35328,51232])) (.leaf (238272,5,[73856,131264,229376,229888]))) (.branch 840 (.leaf (186925,5,[5,20485,149540,163880])) (.leaf (55841,4,[4609,18464,18465,32800,35328])))) (.branch 960 (.branch 920 (.leaf (112344,5,[74896,98328,99840,112152])) (.leaf (186925,6,[5,20525,149540,163880]))) (.branch 1000 (.leaf (261695,7,[7,74775,149540,229432,232960])) (.branch 1040 (.leaf (24760,3,[56,8336,16544,24704])) (.leaf (164800,4,[131328,131456,163840,164352])))))) (.branch 1280 (.branch 1160 (.branch 1120 (.leaf (261695,7,[7,32263,74770,149540,232960])) (.leaf (173440,3,[9344,131328,164224,164864]))) (.branch 1200 (.leaf (262136,6,[448,74896,112344,229432,232960])) (.branch 1240 (.leaf (254592,4,[8704,73856,147456,147584,229888])) (.leaf (112155,5,[74770,98328,99840,112152]))))) (.branch 1360 (.branch 1320 (.leaf (172992,4,[8896,139648,163840,164288,164352])) (.leaf (184833,3,[4609,147457,163840,164352]))) (.branch 1400 (.leaf (55841,4,[4609,18464,32800,35328,51233])) (.branch 1440 (.leaf (186925,6,[5,149540,163885,166400])) (.leaf (262136,5,[448,14016,224688,229432,232960]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc803:treeOK 262143 200371 tc803=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z803:V 262143 200371 qa84 9:=ePX (Q:=200371) (M:=262143) (A:=qa84) (K:=9) (target:=200371) (ngoal:=61772) (mQ:=1208925819614629174706175) (guard:=2080) (binit:=2210) (lanes:=[(29183,7),(186925,7)]) (speedPick (marker5 tc803) oc803) (by decide +kernel) (bc z801 (bc z802 ball_nil)) (by decide +kernel)
lemma z804:V 3849245134392 3298549632024 us3567 9:=trC 0x6cd9d09c724424154a74fa52a492c62c35cc70ea11a0828528258b z803 (by decide +kernel)
lemma z805:V 511 99 qa63 5:=trC 0x0 z59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z806:V 4095 3683 qa63 6:=ePV (Q:=3683) (M:=4095) (A:=qa63) (K:=6) (target:=3683) (ngoal:=412) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(511,6)]) (by decide +kernel) (bc z805 ball_nil) (by decide +kernel)
lemma z807:V 61166 57990 qa45 6:=trC 0x28838b1850822c93cc3860c324734a384381 z806 (by decide +kernel)
lemma z808:V 4095 646 qa45 6:=trC 0x0 z759 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z809:V 511 400 [455,448,73,146] 4:=ePV (Q:=400) (M:=511) (A:=[455,448,73,146]) (K:=4) (target:=400) (ngoal:=111) (mQ:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z810:V 4088 3200 qa93 4:=trC 0x2061841c52c92472882c3241282 z809 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z811:V 4095 3206 qa93 5:=ePV (Q:=3206) (M:=4095) (A:=qa93) (K:=5) (target:=3206) (ngoal:=889) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(4088,5)]) (by decide +kernel) (bc z810 ball_nil) (by decide +kernel)
lemma z812:V 30583 25094 qa45 5:=trC 0x28938c18628730a10430834b345 z811 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z813:V 65535 57990 qa45 8:=ePV (Q:=57990) (M:=65535) (A:=qa45) (K:=8) (target:=57990) (ngoal:=7545) (mQ:=qn6) (guard:=133152) (binit:=141409) (lanes:=[(61166,7),(4095,7),(30583,6)]) (by decide +kernel) (bc z807 (bc z808 (bc z812 ball_nil))) (by decide +kernel)
lemma z814:V 1044735 925830 qa94 8:=trC 0x38b3093cc34a48f40d4d044e z813 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z815:V qn0 929414 qa94 8:=ePV (Q:=929414) (M:=qn0) (A:=qa94) (K:=8) (target:=929414) (ngoal:=119161) (mQ:=qn38) (guard:=32) (binit:=31) (lanes:=[(1044735,9)]) (by decide +kernel) (bc z814 ball_nil) (by decide +kernel)
lemma z816:V 796623607 741016070 qa4 8:=trC 0x58f6d31c744b50d6511453c961075424814474c54e69224664a z815 (by decide +kernel)
lemma z817:V 766139 41090 qa27 6:=trC 0x44114434340910c44a30b4c53c7 z387 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z818:V qn0 58566 qa27 9:=ePV (Q:=58566) (M:=qn0) (A:=qa27) (K:=9) (target:=58566) (ngoal:=990009) (mQ:=qn16) (guard:=2080) (binit:=2210) (lanes:=[(766139,7),(921326,7)]) (by decide +kernel) (bc z817 (bc z93 ball_nil)) (by decide +kernel)
lemma z819:V qn0 58566 qa15 9:=trC 0x0 z818 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z820:V 16777215 14738630 qa15 9:=ePV (Q:=14738630) (M:=16777215) (A:=qa15) (K:=9) (target:=14738630) (ngoal:=2038585) (mQ:=qn62) (guard:=32) (binit:=31) (lanes:=[(qn0,10)]) (by decide +kernel) (bc z819 ball_nil) (by decide +kernel)
lemma z821:V 1004468157 940450572 qa4 9:=trC 0x5926d630a1c608258e5116552891c53cd61475838c3c83c461075371770b70760374f z820 (by decide +kernel)
lemma z822:V 987135 67015 qa27 8:=trC 0x44d4d048f40e249145041 z285 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z823:V qn0 128455 qa27 9:=ePV (Q:=128455) (M:=qn0) (A:=qa27) (K:=9) (target:=128455) (ngoal:=920120) (mQ:=qn16) (guard:=32) (binit:=32) (lanes:=[(987135,9)]) (by decide +kernel) (bc z822 ball_nil) (by decide +kernel)
lemma z824:V qn0 128455 qa15 9:=trC 0x0 z823 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z825:V 16777215 15857095 qa15 9:=ePV (Q:=15857095) (M:=16777215) (A:=qa15) (K:=9) (target:=15857095) (ngoal:=920120) (mQ:=340282366920938463463374607431768211455) (guard:=32) (binit:=31) (lanes:=[(qn0,10)]) (by decide +kernel) (bc z824 ball_nil) (by decide +kernel)
lemma z826:V 1039104990 1009724174 qa4 9:=trC 0x5926d630a1c608258e61475838c3081046106d16953891850816cd75371770b38738374f z825 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z827:V qn0 76558 qa26 9:=ePV (Q:=76558) (M:=qn0) (A:=qa26) (K:=9) (target:=76558) (ngoal:=972017) (mQ:=qn16) (guard:=32) (binit:=32) (lanes:=[(1014750,9)]) (by decide +kernel) (bc z638 ball_nil) (by decide +kernel)
lemma z828:V 32538623 2108174 qa4 9:=trC 0x5925106145d3551 z827 (by decide +kernel)
lemma z829:V 1911 1568 qa95 4:=trC 0x186104185289287248 z809 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z830:V 4095 3624 qa95 6:=ePV (Q:=3624) (M:=4095) (A:=qa95) (K:=6) (target:=3624) (ngoal:=471) (mQ:=qn3) (guard:=32) (binit:=33) (lanes:=[(1911,5)]) (by decide +kernel) (bc z829 ball_nil) (by decide +kernel)
lemma z831:V 506895 460808 qa77 6:=trC 0x3072853482c644b3c948c40a z830 (by decide +kernel)
lemma z832:V 777239 722960 qa77 6:=trC 0x3072853882c644b3c94cc40a444 z830 (by decide +kernel)
lemma z833:V 31710 2392 qa77 6:=trC 0x30938c34b38a1c1384303182305308387386 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z834:V qn0 985432 qa77 9:=ePV (Q:=985432) (M:=qn0) (A:=qa77) (K:=9) (target:=985432) (ngoal:=63143) (mQ:=qn58) (guard:=133152) (binit:=141474) (lanes:=[(506895,7),(777239,7),(31710,7)]) (by decide +kernel) (bc z831 (bc z832 (bc z833 ball_nil))) (by decide +kernel)
lemma z835:V 33522687 31523160 qa96 9:=trC 0x44d3cb4cf48e40c5925106145d3551 z834 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z836:V 33554431 31553880 qa96 9:=ePV (Q:=31553880) (M:=33554431) (A:=qa96) (K:=9) (target:=31553880) (ngoal:=2000551) (mQ:=qn60) (guard:=32) (binit:=31) (lanes:=[(33522687,10)]) (by decide +kernel) (bc z835 ball_nil) (by decide +kernel)
lemma z837:V 1073741792 1009724160 qa4 9:=trC 0x5925106145d35516d765575971869630828638a3492c73032813853442c26cd64b74f70e68c z836 (by decide +kernel)
lemma z838:V 65520 57984 qa45 6:=trC 0x2872052c824638b3093cc34a3833013c4342 z830 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z839:V 65535 57998 qa45 7:=ePV (Q:=57998) (M:=65535) (A:=qa45) (K:=7) (target:=57998) (ngoal:=7537) (mQ:=qn31) (guard:=32) (binit:=32) (lanes:=[(65520,7)]) (by decide +kernel) (bc z838 ball_nil) (by decide +kernel)
lemma z840:V 519045615 471859470 qa4 7:=trC 0x58b5095cc54a6cf64d71068e1c7145508506 z839 (by decide +kernel)
lemma z841:V 65295 57864 qa97 6:=trC 0x2872052c824638b3093cc34a z830 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z842:V 65535 58024 qa97 7:=ePV (Q:=58024) (M:=65535) (A:=qa97) (K:=7) (target:=58024) (ngoal:=7511) (mQ:=qn6) (guard:=32) (binit:=32) (lanes:=[(65295,7)]) (by decide +kernel) (bc z841 ball_nil) (by decide +kernel)
lemma z843:V 519060960 471869696 qa4 7:=trC 0x58b5095cc54a6cf64d71068e1c31415041826475856885c6 z842 (by decide +kernel)
lemma z844:V 3647 547 [7,56,448,585,2340] 5:=trC 0x2882c9247 z59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z845:V 4095 995 [7,56,448,585,2340] 6:=ePV (Q:=995) (M:=4095) (A:=[7,56,448,585,2340]) (K:=6) (target:=995) (ngoal:=3100) (mQ:=qn3) (guard:=32) (binit:=32) (lanes:=[(3647,6)]) (by decide +kernel) (bc z844 ball_nil) (by decide +kernel)
lemma z846:V 23790294 2818566 qa4 6:=trC 0x58b1c508244860c2464434c954a184441407 z845 (by decide +kernel)
def tc847:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (169869440,3,[33554432,167772160,167772288])) (.leaf (18874944,3,[576,16777728]))) (.branch 120 (.leaf (4882452,4,[20,524304,557072,688128])) (.branch 160 (.leaf (660,3,[528,640])) (.leaf (519552480,7,[34651168,69273664,277094656,503316960,503808000]))))) (.branch 320 (.branch 240 (.leaf (31388672,5,[29696,950272,1082368,17317888,25976832])) (.branch 280 (.leaf (796623584,7,[69271616,554172928,588808736,771752672,772505600])) (.leaf (519537120,6,[16220160,34635808,69271616,277086464,503808000])))) (.branch 360 (.leaf (21659652,4,[32768,688128,17301504,17301508])) (.branch 400 (.leaf (727351989,7,[34635809,554172944,704643744,704643765,705331200])) (.leaf (25174912,3,[896,8397056,16785920])))))) (.branch 680 (.branch 560 (.branch 480 (.leaf (8388936,3,[72,320])) (.branch 520 (.leaf (721945269,5,[33554465,554172944,704643744,705167360,721945264])) (.leaf (660,3,[132,640])))) (.branch 600 (.leaf (727351989,6,[21,34635809,554172944,704643744,705331200])) (.branch 640 (.leaf (29361052,5,[28,8388872,16777744,16778128,29360156])) (.leaf (660,3,[20,528]))))) (.branch 800 (.branch 720 (.leaf (31680,5,[960,2112,16896,25344])) (.branch 760 (.leaf (771776224,6,[33555488,67110976,536887808,771751936,771752672])) (.leaf (10500416,5,[320,14336,2099264,2103360])))) (.branch 840 (.leaf (6292117,5,[1,21,528,2097792,6291461])) (.branch 880 (.leaf (23069398,5,[22,704,16777744,20971540])) (.leaf (519537120,6,[34635808,277086464,450265504,503316960,503808000])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc847:treeOK qn1 1009724174 tc847=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z847:V qn1 1009724174 qa4 11:=ePX (Q:=1009724174) (M:=qn1) (A:=qa4) (K:=11) (target:=1009724174) (ngoal:=64017649) (mQ:=26959946667150639794667015087019630673637144422540572481103610249215) (guard:=qn43) (binit:=160772999485538) (lanes:=[(796623607,9),(1004468157,10),(1039104990,10),(32538623,10),(1073741792,10),(519045615,8),(519060960,8),(23790294,7)]) (speedPick (marker5 tc847) oc847) (by decide +kernel) (bc z816 (bc z821 (bc z826 (bc z828 (bc z837 (bc z840 (bc z843 (bc z846 ball_nil)))))))) (by decide +kernel)
lemma z848:V 4192927735677 4123251526684 us3567 11:=trC 0x6d79dc3cd2480c355261591a3cb186490759a5e54f2ca1855d469699b98c2070c2a51718a1da4e4894849d3 z847 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z849:V 4095 1464 [63,504,585,1170] 5:=ePV (Q:=1464) (M:=4095) (A:=[63,504,585,1170]) (K:=5) (target:=1464) (ngoal:=2631) (mQ:=qn2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z850:V 32760 11712 qa98 5:=trC 0x38c20620338930a18418130734b1c51c2348 z849 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z851:V 32767 11718 qa98 6:=ePV (Q:=11718) (M:=32767) (A:=qa98) (K:=6) (target:=11718) (ngoal:=21049) (mQ:=qn55) (guard:=32) (binit:=32) (lanes:=[(32760,6)]) (by decide +kernel) (bc z850 ball_nil) (by decide +kernel)
lemma z852:V 489335 157446 qa20 6:=trC 0x48f28918648c40d28710440a44e40828544b z851 (by decide +kernel)
lemma z853:V 30583 9840 qa99 5:=trC 0x38c18628930a10428734b345308 z849 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z854:V 65535 12024 qa99 6:=ePV (Q:=12024) (M:=65535) (A:=qa99) (K:=6) (target:=12024) (ngoal:=53511) (mQ:=qn6) (guard:=32) (binit:=32) (lanes:=[(30583,6)]) (by decide +kernel) (bc z853 ball_nil) (by decide +kernel)
lemma z855:V 1048560 192384 qa20 6:=trC 0x48f40d4d044e2872052c82462832012c424248b4094cc44a z854 (by decide +kernel)
lemma z856:V 917742 131206 qa20 5:=trC 0x4884c9447445486484082483481 z59 (by decide +kernel)
def tc857:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (561552,3,[400,37120,557184])) (.leaf (204,3,[136,192]))) (.branch 120 (.leaf (655520,3,[160,524416])) (.branch 160 (.leaf (414016,5,[320,4352,20736,131392])) (.leaf (489328,5,[1904,30464,69904,209712]))))) (.branch 320 (.branch 240 (.leaf (393420,5,[12,136,192,131264])) (.branch 280 (.leaf (917742,5,[224,131106,524424,524430])) (.leaf (315404,4,[12,32776,36872,53248])))) (.branch 360 (.leaf (315404,4,[12,4096,32776,53248])) (.branch 400 (.leaf (414240,4,[544,4640,20992,131616])) (.leaf (577936,5,[400,53504,557184,561552])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (299020,4,[12,4096,36864,36872])) (.leaf (414240,4,[544,4640,20992,135712]))) (.branch 560 (.leaf (204,3,[12,136])) (.branch 600 (.leaf (839684,3,[53248,278532,557056,557060])) (.leaf (908765,7,[3536,3549,56576,69905,559240]))))) (.branch 760 (.branch 680 (.leaf (983280,5,[240,196656,589968])) (.branch 720 (.leaf (562368,3,[1216,4096,37888,557184])) (.leaf (581072,4,[3536,4368,56576,559232])))) (.branch 800 (.leaf (917742,4,[224,524424,786624])) (.branch 840 (.leaf (917742,5,[14,131106,524424,917518])) (.leaf (917742,5,[224,131106,524424,917728])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc857:treeOK qn0 192390 tc857=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z857:V qn0 192390 qa20 9:=ePX (Q:=192390) (M:=qn0) (A:=qa20) (K:=9) (target:=192390) (ngoal:=856185) (mQ:=qn58) (guard:=8521760) (binit:=8796322) (lanes:=[(489335,7),(1048560,7),(917742,6),(908765,8)]) (speedPick (marker5 tc857) oc857) (by decide +kernel) (bc z852 (bc z855 (bc z856 (bc z770 ball_nil)))) (by decide +kernel)
lemma z858:V 3093143227245 3092455098380 us3567 9:=trC 0x6d39cb2470c354f6119092456cd754a4ca481445d069298a90690250e z857 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3567:root 3567:=extension 3567 6 us3567 (fun w:Nat=>if w=4032 then 4329327038400 else if w=16515072 then 4329343549440 else if w=qn13 then qn19 else if w=qn14 then qn20 else if w=qn15 then qn21 else if w=qn17 then qn23 else if w=qn5 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2749460646440,10487816,7),(1924615112448,824700830720,7),(3024395176704,824700831744,7),(2818197162601,2267753220104,8),(1924615227136,549823005696,8),(3849244905016,2199037938712,8),(4124175240960,1649334553600,8),(3024406711084,2473979807756,8),(3093143227245,2817577191436,9),(4261664255934,4123252050974,11),(4124191215420,3848373619740,10),(3849245134392,3298549632024,9),(4192927735677,4123251526684,11),(3093143227245,3092455098380,9)]) (by decide +kernel) (bc z710 (bc z716 (bc z717 (bc z728 (bc z735 (bc z743 (bc z749 (bc z757 (bc z772 (bc z785 (bc z800 (bc z804 (bc z848 (bc z858 ball_nil)))))))))))))))
lemma z859:V 18143376 18087952 qa52 5:=trC 0x3083896072c52c63c4482303501 z59 (by decide +kernel)
lemma z860:V 1046836943 604250701 qa52 8:=trC 0x30870638a4070892920505543915935836413050c274434d6cb64f68c64e z87 (by decide +kernel)
lemma z861:V 32235028 17433108 qa52 8:=trC 0x30640738a6080892c15c23c344438c54f4cd58e z177 (by decide +kernel)
lemma z862:V 454359473 18096401 qa52 8:=trC 0x30b2c748334f7091456416cd34c14814465060a64650270e z61 (by decide +kernel)
theorem expandV (f:Nat → List W → Bool) (cell target ngoal mQ guard k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW target s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ guard (k + 2))).all
      (fun (s:St) => !vetoF f cell target ngoal mQ guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !vetoF f cell target ngoal mQ guard (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (stepF cell target mQ guard (k + 2) (vetoF f cell target ngoal mQ guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !stepF cell target mQ guard (k+2) (vetoF f cell target ngoal mQ guard (k+2)) s.ls s.pz s.ws=true
  rw [stepF_eq]
  have hng:isGoalW target s.ws = false:=by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h:(kidsL cell mQ guard (k + 2) s).any (fun c => vetoF f cell target ngoal mQ guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL cell mQ guard (k + 2)):=List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
lemma glueSlice {α:Type} {xs:List α} {p:α → Bool} {n d:Nat}
 (x:((xs.drop d).take n).all p=true) (y:(xs.drop (d+n)).all p=true):
 (xs.drop d).all p=true:=by
 rw [←List.take_append_drop n (xs.drop d),List.all_append,x,List.drop_drop,y];rfl
namespace Layer863
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 31)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 25)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 30)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn1 qn4 t=true) (y:treeOK qn1 qn4 u=true):
 treeOK qn1 qn4 (.branch a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.branch 93 (.branch 31 (.leaf (136327173,4,[2097153,2097157, qn8,136314881])) (.branch 62 (.leaf (21659652,4,[163840,4718592,17334272])) (.leaf (138424325,4,[4194305,4194308, qn8,138412033])))) (.branch 155 (.branch 124 (.leaf (18143376,6,[34832,1310848,17858560,17875088])) (.leaf (264336,3,[144,2064]))) (.branch 186 (.leaf (4260356,3,[4194308,4194816])) (.leaf (12787204,5,[4325380,8454656,8521728,12717568])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn1 qn4 stg0=true:=by decide +kernel
def stg7:TreeB:=(.branch 341 (.branch 279 (.branch 248 (.leaf (21599748,6,[32768,98816,4194308,4720128,17334272])) (.leaf (21599748,6,[32768,66048,4194308,4720128,17334272]))) (.branch 310 (.leaf (134508545,4,[278529,134217728, qn8,134234113])) (.leaf (138424325,4,[4194305,4194309,134217728, qn8])))) (.branch 403 (.branch 372 (.leaf (21075460,6,[32768,66048,4194308,16809984,21005824])) (.leaf (21659652,4,[163840,4325380,4718592]))) (.branch 434 (.leaf (30121476,6,[4325380,4720128,8554496,17334272,25788928])) (.leaf (21663748,5,[4325380,4718592,4882432,17465344])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg7:treeOK qn1 qn4 stg7=true:=by decide +kernel
def stg15:TreeB:=(.branch 589 (.branch 527 (.branch 496 (.leaf (79904324,6,[4195840,4325444,8521728,75563520,75638848])) (.leaf (572655632,4,[133136,2097168,33687568,570556416]))) (.branch 558 (.leaf (23762964,6,[165904,4325380,6815760,6981648,17334272])) (.leaf (16826384,3,[16400,32784])))) (.branch 651 (.branch 620 (.leaf (14900756,7,[2113552,4325380,8454656,8521744,14814736])) (.leaf (21663748,4,[163840,4325380,4718592,16781316,17334272]))) (.branch 682 (.leaf (16963604,5,[16400,147476,165904,16943120])) (.leaf (23780372,6,[165904,6833168,17334272,21659652])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg15:treeOK qn1 qn4 stg15=true:=by decide +kernel
def stg23:TreeB:=(.branch 837 (.branch 775 (.branch 744 (.leaf (6379012,5,[2113536,2179584,4194308,6292992])) (.leaf (555145364,6,[16528,17858560,538312836,538347668]))) (.branch 806 (.leaf (587370496,4,[163840,16809984,33554432,570556416])) (.leaf (79889924,6,[4195840,4325380,8519680,75628544,75694592])))) (.branch 899 (.branch 868 (.leaf (320133296,7,[16528,34864,17858560,34865280,319848480])) (.leaf (71382596,5,[4194372,4195840,4265476,67174912]))) (.branch 930 (.leaf (155784708,6,[66048,4194308,4720128,134217728,151519232])) (.leaf (21682196,7,[16400,165904,4718592,17334272,21659652])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg23:treeOK qn1 qn4 stg23=true:=by decide +kernel
def stg31:TreeB:=(.branch 1085 (.branch 1023 (.branch 992 (.leaf (553834640,6,[16528,165904,16809984,16832528,537002112])) (.leaf (17076368,5,[144,32784,262272,16810000,16810128]))) (.branch 1054 (.leaf (18143376,5,[16528,34832,1327248,17858560])) (.leaf (304436874,5,[66056,33816712,301989890,302321672])))) (.branch 1147 (.branch 1116 (.leaf (859757622,6,[165936,2638866,18382848,301989922,571867140])) (.leaf (203489793,3,[2097665,67174912,201326593]))) (.branch 1178 (.leaf (436500657,6,[16529,33816704, qn8,436209712])) (.leaf (136589313,4,[2097153,2359297,134217728, qn8])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg31:treeOK qn1 qn4 stg31=true:=by decide +kernel
def stg39:TreeB:=(.branch 1333 (.branch 1271 (.branch 1240 (.leaf (79922692,6,[4195840,4325380,8552448,67141632,75727360])) (.leaf (138424325,4,[4194305,4194308,134217728, qn8]))) (.branch 1302 (.leaf (284848,5,[32,2096,16560,18608,262272])) (.leaf (14900756,7,[2113552,4325380,6292992,8521744,10568208])))) (.branch 1395 (.branch 1364 (.leaf (541398540,5,[66056,4195840,4265476,541065220])) (.leaf (293009,5,[2064,10257,16529,278673]))) (.branch 1426 (.leaf (16826384,3,[16400,16793600])) (.leaf (505771659,6,[2113665,33816712,67174920,201334785,438322819])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg39:treeOK qn1 qn4 stg39=true:=by decide +kernel
def stg47:TreeB:=(.branch 1581 (.branch 1519 (.branch 1488 (.leaf (30121476,6,[4325380,8620544,17334272,21530112])) (.leaf (218181632,4,[83951616,201334784,201392128]))) (.branch 1550 (.leaf (2381968,5,[262272,2097152,2099216,2113680,2115728])) (.leaf (561962132,6,[165904,6833296,542507140,559841412])))) (.branch 1643 (.branch 1612 (.leaf (587370496,4,[163840,16941056,33554432,570556416])) (.leaf (138424325,3,[12292,4194309, qn8]))) (.branch 1674 (.leaf (18143376,5,[16528,1310848,17858560,18108544])) (.leaf (19699856,6,[34832,262272,2621584,17334272,19431568])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg47:treeOK qn1 qn4 stg47=true:=by decide +kernel
def stg55:TreeB:=(.branch 1829 (.branch 1767 (.branch 1736 (.leaf (18143376,5,[16528,34832,16832528,17858560])) (.leaf (18143376,6,[16528,34832,284816,1310848]))) (.branch 1798 (.leaf (18143376,5,[34832,1310848,17858560,18126848])) (.leaf (587370496,4,[163840,16809984,33718272,570556416])))) (.branch 1891 (.branch 1860 (.leaf (561962132,7,[165904,2113680,541196292,555516032,561808512])) (.leaf (587370496,3,[163840,16809984,553652224,570556416]))) (.branch 1922 (.leaf (18151825,6,[16529,34832,17867009,18121088])) (.leaf (92913408,5,[525824,8949248,17334528,75540736,75563520])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg55:treeOK qn1 qn4 stg55=true:=by decide +kernel
def stg63:TreeB:=(.branch 2077 (.branch 2015 (.branch 1984 (.leaf (82017877,7,[4325444,6309393,8521744,75563520,75638865])) (.leaf (310661808,6,[16528,8388656,8389120,33816704,301990432]))) (.branch 2046 (.leaf (561962132,7,[165904,2113680,6816768,542507140,559841412])) (.leaf (32235028,7,[6438932,6833680,8454656,8554512,17334272])))) (.branch 2139 (.branch 2108 (.leaf (23780372,7,[165904,2113552,4325380,6816768,19447824])) (.leaf (138424325,5,[4194305,4194308,134217729, qn8]))) (.branch 2170 (.leaf (272700934,5,[4194308,4195842,268435458,268501506])) (.leaf (32235028,7,[4325380,6833680,8554512,17334272,25788928])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg63:treeOK qn1 qn4 stg63=true:=by decide +kernel
def stg71:TreeB:=(.branch 2325 (.branch 2263 (.branch 2232 (.leaf (1044723278,6,[4195842,67174920,302323210,436207618,570687496])) (.leaf (438598835,6,[2096,2113681,33816704,438305826,438314019]))) (.branch 2294 (.leaf (21074948,5,[32768,4194308,16875520,21005312])) (.leaf (561862284,6,[66056,2113664,6817280,541065220,555483272])))) (.branch 2387 (.branch 2356 (.leaf (610629325,6,[6292992,67174920,537133192,608182341,610296005])) (.leaf (30121476,5,[4325380,4720128,8620544,13274624,17334272]))) (.branch 2418 (.leaf (26597528,6,[16528,1310856,8488984,17858560])) (.leaf (505771659,6,[2113665,35930249,67174920,201334785,438306306])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg71:treeOK qn1 qn4 stg71=true:=by decide +kernel
def stg79:TreeB:=(.branch 2573 (.branch 2511 (.branch 2480 (.leaf (293009,5,[2064,10257,16529,262272])) (.leaf (170145809,5,[2064,2097169,2371585,35913745, qn8]))) (.branch 2542 (.leaf (138424325,3,[12292,4194305,4194308, qn8])) (.leaf (302274736,4,[16528,33816704,301991984])))) (.branch 2635 (.branch 2604 (.leaf (541464724,7,[144,133136,4194304,537266320,541196292])) (.leaf (218148864,4,[16809984,67141632,201334784,201359360]))) (.branch 2666 (.leaf (322755762,7,[34864,2113680,18382848,34865280,304612386])) (.leaf (322755762,6,[34864,18382848,37504146,301989922,320116768])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg79:treeOK qn1 qn4 stg79=true:=by decide +kernel
def stg87:TreeB:=(.branch 2821 (.branch 2759 (.branch 2728 (.leaf (21566980,5,[66048,4194308,4720128,17367552])) (.leaf (134246405,4,[16389,134217728, qn8,134234113]))) (.branch 2790 (.leaf (474035782,6,[4194372,67174912,201334848,205530690,402653186])) (.leaf (203489793,4,[2097153,2097665,134217728,201326593])))) (.branch 2883 (.branch 2852 (.leaf (136589313,4,[2097153,2359297, qn8,136314881])) (.leaf (512063673,6,[16529,33816712,75565112,201334785,511772728]))) (.branch 2914 (.leaf (168065041,6,[2064,16401,33832977, qn8,167774224])) (.leaf (436500657,6,[16529,290945,33816704, qn8])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg87:treeOK qn1 qn4 stg87=true:=by decide +kernel
def stg95:TreeB:=(.branch 3069 (.branch 3007 (.branch 2976 (.leaf (555153877,7,[16529,165904,17858816,538312900,538321349])) (.leaf (243552401,6,[16529,33816704,167772160,168054913,201326593]))) (.branch 3038 (.leaf (23788885,7,[165904,2113553,4333893,6833169,17334528])) (.leaf (17094801,6,[16529,34832,262272,16809985,16826513])))) (.branch 3131 (.branch 3100 (.leaf (553834640,6,[16528,165904,16809984,537002112,537036944])) (.leaf (23264596,5,[165904,4325444,6308880,16818496]))) (.branch 3162 (.leaf (438598835,6,[2096,2113681, qn8,438305826,438568098])) (.leaf (218148864,4,[16809984,67141632,134217728,201334784])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg95:treeOK qn1 qn4 stg95=true:=by decide +kernel
def stg103:TreeB:=(.branch 3317 (.branch 3255 (.branch 3224 (.leaf (322755762,7,[34864,18382848,34865280,304612386,304628914])) (.leaf (218181632,4,[67174400,83951616,134217728,201334784]))) (.branch 3286 (.leaf (557946368,6,[32768,66048,4195840,16809984,16881152])) (.leaf (20765840,6,[34832,1345680,2638992,18382848])))) (.branch 3379 (.branch 3348 (.leaf (561970645,7,[165904,2113681,6816768,541204805,559849925])) (.leaf (296345138,7,[2113552,8454656,17334272,271058466,279481906]))) (.branch 3410 (.leaf (541477012,6,[16528,133136,537133184,541196292,541327488])) (.leaf (322755762,7,[34864,2113680,18382848,52199552,304612386])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg103:treeOK qn1 qn4 stg103=true:=by decide +kernel
def stg111:TreeB:=(.branch 3565 (.branch 3503 (.branch 3472 (.leaf (29220504,6,[2113680,2120720,2622976,8423440,18645128])) (.leaf (243560601,7,[16529,33816712,75497496,201334785,243269656]))) (.branch 3534 (.leaf (561962132,7,[165904,2113680,24675328,541196292,555516032])) (.leaf (290002438,6,[66048,4194308,4720130,268435458,285736962])))) (.branch 3627 (.branch 3596 (.leaf (505771659,6,[2115203,35930249,67174920,201334785,436207618])) (.leaf (419494193,6,[16401,34864,16810240,134226177,419479857]))) (.branch 3658 (.leaf (23780372,6,[165904,2279440,4325380,6833168,17334272])) (.leaf (281222694,5,[4325380,8587808,276957218,281153058])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg111:treeOK qn1 qn4 stg111=true:=by decide +kernel
def stg119:TreeB:=(.branch 3813 (.branch 3751 (.branch 3720 (.leaf (93714841,7,[16529,1310856,17858816,75597848,84975873])) (.leaf (474035782,6,[4194372,67174912,201334848,402653186,469839940]))) (.branch 3782 (.leaf (17092624,4,[32784,49168,278544,16809984])) (.leaf (302274736,5,[2096,33816704,301989920,302258208])))) (.branch 3875 (.branch 3844 (.leaf (32235028,7,[2113552,4325380,8554512,23627264,25788928])) (.leaf (555153877,6,[16529,165904,18143376,554992000]))) (.branch 3906 (.leaf (474162692,6,[4195840,4325380,67174912,201334784,402784256])) (.leaf (872406190,6,[6833282,18382848,310544418,541196292,571736200])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg119:treeOK qn1 qn4 stg119=true:=by decide +kernel
def tc863:TreeB:=(.branch 1953 (.branch 961 (.branch 465 (.branch 217 stg0 stg7) (.branch 713 stg15 stg23)) (.branch 1457 (.branch 1209 stg31 stg39) (.branch 1705 stg47 stg55))) (.branch 2945 (.branch 2449 (.branch 2201 stg63 stg71) (.branch 2697 stg79 stg87)) (.branch 3441 (.branch 3193 stg95 stg103) (.branch 3689 stg111 stg119))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc863:treeOK qn1 qn4 tc863=true:=(joinTree (a:=1953) (joinTree (a:=961) (joinTree (a:=465) (joinTree (a:=217) ostg0 ostg7) (joinTree (a:=713) ostg15 ostg23)) (joinTree (a:=1457) (joinTree (a:=1209) ostg31 ostg39) (joinTree (a:=1705) ostg47 ostg55))) (joinTree (a:=2945) (joinTree (a:=2449) (joinTree (a:=2201) ostg63 ostg71) (joinTree (a:=2697) ostg79 ostg87)) (joinTree (a:=3441) (joinTree (a:=3193) ostg95 ostg103) (joinTree (a:=3689) ostg111 ostg119))))
abbrev coreR:List St:=(((mkInpwA qn1 qn4 [(18143376,6),(1046836943,9),(32235028,9),(454359473,9)] qa52).sublists.filter (okRoot qn54 8521760 9320678 12)).map (fun l=>⟨0,Nat.sub 9320678 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL qn1 qn54 8521760 11)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc863 (marker5 tc863)) qn1 qn4 451009698 qn54 8521760 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 15).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece15:((kidsR.drop 15).take 3).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece18:((kidsR.drop 18).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece19:(kidsR.drop 19).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 12)=true:=expandV (speedB tc863 (marker5 tc863)) qn1 qn4 451009698 qn54 8521760 9 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 11) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=15) piece15 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=18) piece18 piece19)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z863:V qn1 qn4 qa52 12:=ePX (Q:=qn4) (M:=qn1) (A:=qa52) (K:=12) (target:=qn4) (ngoal:=451009698) (mQ:=qn54) (guard:=8521760) (binit:=9320678) (lanes:=[(18143376,6),(1046836943,9),(32235028,9),(454359473,9)]) (speedPick (marker5 tc863) oc863) (by decide +kernel) (bc z859 (bc z860 (bc z861 (bc z862 ball_nil)))) wholer
end Layer863
open Layer863 (z863)
lemma z864:V 67662512127 6458788894 (inpA 3579) 12:=trC 0x3cd3dd44f35134345984b7828d67ca8978147cc1867c51d88522100d301a1887847de3558ce79c18181b8878c9 z863 (by decide +kernel)
lemma sol3579:root 3579:=killP (Ms:=67662512127) (Ks:=12) (by decide +kernel) z864
lemma z865:V 32556154238 2648370 qa16 9:=trC 0x68630b49570131058a40f4597c57d40c884d4974037d288740c69635180980e898804693 z241 (by decide +kernel)
lemma z866:V 25608404374 1075849618 qa16 8:=trC 0x69130974570128d89208a64659468c7c475081378768354f z216 (by decide +kernel)
lemma z867:V 16985447833 1076382096 qa16 8:=trC 0x69130974570128d0d284a7063824ce59468c7c475081378768354f z216 (by decide +kernel)
lemma z868:V 61166 8390 qa9 6:=trC 0x2c13c20c31c42853861c724934a3cb38c z457 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z869:V 65535 8390 qa9 6:=ePV (Q:=8390) (M:=65535) (A:=qa9) (K:=6) (target:=8390) (ngoal:=57145) (mQ:=36028797018963967) (guard:=32) (binit:=31) (lanes:=[(61166,7)]) (by decide +kernel) (bc z868 ball_nil) (by decide +kernel)
lemma z870:V 1044735 131270 qa34 6:=trC 0x3093cc38b34a40d4d048f44e z869 (by decide +kernel)
lemma z871:V 30583 1606 qa34 4:=trC 0x30a10420734b14530838c206349 z199 (by decide +kernel)
lemma z872:V 489328 132672 qa34 4:=trC 0x30a10440120734b14544230838c206483349 z206 (by decide +kernel)
lemma z873:V 48048 2688 qa34 3:=trC 0x3033413c21061041c52472c8 z75 (by decide +kernel)
lemma z874:V 56589 3076 qa34 3:=trC 0x3033c13823c63052c7288 z75 (by decide +kernel)
lemma z875:V 65535 3782 qa34 6:=trC 0x0 z212 (by decide +kernel)
lemma z876:V 1048335 134662 qa34 6:=trC 0x38e4054c848644708228a z183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z877:V qn0 134854 qa34 8:=ePV (Q:=134854) (M:=qn0) (A:=qa34) (K:=8) (target:=134854) (ngoal:=913721) (mQ:=qn16) (guard:=qn9) (binit:=2303789775073) (lanes:=[(1044735,7),(30583,5),(489328,5),(48048,4),(56589,4),(65535,7),(1048335,7)]) (by decide +kernel) (bc z870 (bc z871 (bc z872 (bc z873 (bc z874 (bc z875 (bc z876 ball_nil))))))) (by decide +kernel)
lemma z878:V 25608727794 1075849394 qa16 8:=trC 0x68d4917017452895904547c474c80f19374378754b88e15264688a z877 (by decide +kernel)
lemma z879:V 913275 27402 qa25 6:=trC 0x3cd4d040e48f10410314524818620728948c48a40b z212 (by decide +kernel)
lemma z880:V 951229 131852 qa25 6:=trC 0x3c94cc48b44a1041031021454483c7446 z185 (by decide +kernel)
lemma z881:V 492015 131342 qa25 6:=trC 0x3ca40748444114c4094061c344b048485 z92 (by decide +kernel)
lemma z882:V 777952 154112 qa25 6:=trC 0x3ca4074c444114c4093c61c33c8385302 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z883:V qn0 162574 qa25 9:=ePV (Q:=162574) (M:=qn0) (A:=qa25) (K:=9) (target:=162574) (ngoal:=886001) (mQ:=qn38) (guard:=8521760) (binit:=9054370) (lanes:=[(913275,7),(951229,7),(492015,7),(777952,7)]) (by decide +kernel) (bc z879 (bc z880 (bc z881 (bc z882 ball_nil)))) (by decide +kernel)
lemma z884:V 60119100562 35586582674 qa16 9:=trC 0x6908915948136d27466471ca7896887017c52c460334c7cf54e8cd z883 (by decide +kernel)
lemma z885:V 42906209433 35587115152 qa16 9:=trC 0x6900d15948136d27460071ca7896887013827c52c460358c7cf54e8cd z883 (by decide +kernel)
lemma z886:V 24311 4816 qa85 6:=trC 0x28a2c738430130c04910610b308302 z92 (by decide +kernel)
lemma z887:V 30653 5008 qa85 6:=trC 0x28a34738430130c38910610b388382 z92 (by decide +kernel)
def tc888:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (592480,3,[608,67648,524800,589824])) (.leaf (592480,3,[608,67648,524800,590336]))) (.branch 120 (.leaf (330080,3,[352,67648,327936])) (.leaf (19056,3,[608,2128,16912,16928])))) (.branch 240 (.branch 200 (.leaf (372075,5,[11,363,67650,270600,360448])) (.leaf (24311,5,[23,736,2135,6359,16912]))) (.branch 280 (.leaf (330080,3,[352,67648,262400,327680])) (.branch 320 (.leaf (20500,3,[20,4100])) (.leaf (24311,6,[23,736,2135,4228,16912])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (6372,4,[224,228,2112,4228])) (.leaf (21172,4,[20,672,4228,16912,20480]))) (.branch 480 (.leaf (25392,3,[32,800,8464,16912])) (.branch 520 (.leaf (29628,6,[928,956,4228,8456,16912])) (.leaf (23156,5,[20,608,4100,6228,16912]))))) (.branch 640 (.branch 600 (.leaf (21044,4,[20,4116,4644,16912])) (.leaf (20500,3,[20,16384,16400]))) (.branch 680 (.leaf (30653,5,[29,928,8477,12701,16912])) (.branch 720 (.leaf (21172,5,[20,672,4228,4260])) (.leaf (642675,6,[19,608,67650,541200,622611])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc888:treeOK qn0 201680 tc888=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z888:V qn0 201680 qa85 9:=ePX (Q:=201680) (M:=qn0) (A:=qa85) (K:=9) (target:=201680) (ngoal:=846895) (mQ:=qn16) (guard:=2080) (binit:=2210) (lanes:=[(24311,7),(30653,7)]) (speedPick (marker5 tc888) oc888) (by decide +kernel) (bc z886 (bc z887 ball_nil)) (by decide +kernel)
lemma z889:V 57692431465 35578716192 qa16 9:=trC 0x68b0ce88c80f6cd7417446427853c34905131511945d268618974754a8c8 z888 (by decide +kernel)
lemma z890:V 52325950649 34502877360 qa16 9:=trC 0x68b0ce88c58f6cd7417446421c53c34905131514545d26865c97471ca8c8 z888 (by decide +kernel)
lemma z891:V 23615293547 1233143842 qa16 9:=trC 0x68b0ce88c80f6cd7417446427853c34905131511945d270680964788a608 z888 (by decide +kernel)
lemma z892:V 852826 65816 qa0 5:=trC 0x2472492484c44064854810434c2 z516 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z893:V 65535 3660 qa2 6:=ePV (Q:=3660) (M:=65535) (A:=qa2) (K:=6) (target:=3660) (ngoal:=61875) (mQ:=qn34) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z894:V 980925 28952 qa0 6:=trC 0x3cd14528944e1c60823ca4d04c84c438c48f2874c344b z893 (by decide +kernel)
lemma z895:V 506895 79880 qa0 6:=trC 0xa0870440413cc4494064833083c5342 z194 (by decide +kernel)
lemma z896:V 507360 80128 qa0 6:=trC 0x14a1c71c42013cc4494064833083c5342 z194 (by decide +kernel)
lemma z897:V 777239 88080 qa0 6:=trC 0xa0870441013cc4494064c33083c5382 z194 (by decide +kernel)
def tc898:TreeB:=(.branch 1120 (.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (22036,3,[20,4100,16912,21504])) (.branch 80 (.leaf (288512,3,[768,16896,25600,270592])) (.leaf (19986,3,[512,2066,16912,19456])))) (.branch 200 (.branch 160 (.leaf (22160,3,[4240,16912,21504,22144])) (.leaf (273728,3,[2368,11264,262144,270592]))) (.branch 240 (.leaf (19986,3,[18,2050,16912,19456])) (.leaf (288512,3,[768,25600,270592,279040]))))) (.branch 400 (.branch 320 (.leaf (609282,3,[3074,19456,67586,606208])) (.branch 360 (.leaf (885627,4,[65627,66402,262408,524816,884736])) (.leaf (22036,4,[20,512,4100,16912])))) (.branch 480 (.branch 440 (.leaf (609344,3,[19456,67648,68672,606208])) (.leaf (273418,3,[2058,11264,270344]))) (.branch 520 (.leaf (20048,3,[2128,2640,16912,19456])) (.leaf (19986,3,[18,2562,16912,19456])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (339264,4,[320,11264,67648,270592,327680])) (.branch 640 (.leaf (262937,3,[25,768,262408,262672])) (.leaf (885627,6,[864,65602,262408,524816,884736])))) (.branch 760 (.branch 720 (.leaf (328000,3,[262400,327680])) (.leaf (913248,5,[11616,27648,67648,270592,901632]))) (.branch 800 (.leaf (545820,4,[28,21504,524296,528396,540688])) (.leaf (372064,5,[67648,270592,360448,360800]))))) (.branch 960 (.branch 880 (.leaf (406784,3,[13312,135424,270592,406528])) (.branch 920 (.leaf (525081,3,[25,768,524552,524816])) (.leaf (22036,3,[20,4612,16912,21504])))) (.branch 1040 (.branch 1000 (.leaf (609298,4,[19456,67602,540688,589824,591890])) (.leaf (262937,3,[25,784,262144,262408]))) (.branch 1080 (.leaf (339264,5,[11264,270592,271616,327680])) (.leaf (20048,3,[2128,3136,16912,19456]))))))) (.branch 1680 (.branch 1400 (.branch 1240 (.branch 1160 (.leaf (911168,6,[25600,65600,270592,541184,910336])) (.branch 1200 (.leaf (676880,3,[21504,135184,540688,676864])) (.leaf (275468,3,[12,13312,266244,270344])))) (.branch 1320 (.branch 1280 (.leaf (20048,3,[2128,16912,19456,20032])) (.leaf (546324,5,[20,4100,524288,541200,545792]))) (.branch 1360 (.leaf (885627,6,[65602,66402,262408,524816,884736])) (.leaf (642675,6,[19456,67650,541200,622592,622611]))))) (.branch 1520 (.branch 1440 (.leaf (328000,3,[64,65600,327680])) (.branch 1480 (.leaf (339264,4,[11264,67904,76864,270592,327680])) (.leaf (328000,3,[320,65600])))) (.branch 1600 (.branch 1560 (.leaf (845600,4,[800,270592,541184,819200])) (.leaf (980925,6,[29,29696,135300,270600,967184]))) (.branch 1640 (.leaf (507360,6,[15360,67648,270592,495744])) (.leaf (372075,5,[11275,11616,67650,270600,360448])))))) (.branch 1960 (.branch 1800 (.branch 1720 (.leaf (275484,4,[28,13312,262160,266260,270344])) (.branch 1760 (.leaf (423168,4,[29696,135424,270592,409600,422912])) (.leaf (609298,4,[18,3074,19456,67586,606224])))) (.branch 1880 (.branch 1840 (.leaf (845625,4,[25,26400,270600,541200,844800])) (.leaf (545812,3,[20,21504,528388,540688]))) (.branch 1920 (.leaf (439712,4,[13312,135296,434432,439296])) (.leaf (589842,3,[2,65538,589824]))))) (.branch 2080 (.branch 2000 (.leaf (22036,3,[512,4116,16912,21504])) (.branch 2040 (.leaf (609298,5,[19456,540688,541712,589824])) (.leaf (22160,3,[4224,5264,16912,21504])))) (.branch 2160 (.branch 2120 (.leaf (371723,5,[67586,270344,360448,360459])) (.leaf (507360,5,[15360,67648,203232,270592,491520]))) (.branch 2200 (.leaf (609298,4,[19456,67602,540688,589824,591874])) (.leaf (23575,4,[2050,4100,20500,23552]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc898:treeOK qn0 96536 tc898=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z898:V qn0 96536 qa0 9:=ePX (Q:=96536) (M:=qn0) (A:=qa0) (K:=9) (target:=96536) (ngoal:=952039) (mQ:=qn16) (guard:=qn5) (binit:=37086701793) (lanes:=[(913275,8),(852826,6),(980925,7),(506895,7),(507360,7),(777239,7)]) (speedPick (marker5 tc898) oc898) (by decide +kernel) (bc z449 (bc z892 (bc z894 (bc z895 (bc z896 (bc z897 ball_nil)))))) (by decide +kernel)
lemma z899:V 10238244341 1076371888 qa16 9:=trC 0x30684840a08749051251431109374174384564278450d84f34c54e z898 (by decide +kernel)
namespace Layer900
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 37)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 36))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 31)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 36)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn2 qn7 t=true) (y:treeOK qn2 qn7 u=true):
 treeOK qn2 qn7 (.branch a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.branch 148 (.branch 74 (.branch 37 (.leaf (4297131280,3,[65552,65792,2098192,4297064704])) (.leaf (138444928,3,[32896,134250496]))) (.branch 111 (.leaf (13153356032,3,[268453888,4294969600,8589951232])) (.leaf (5502959616,3,[134250496,1073774592])))) (.branch 222 (.branch 185 (.leaf (6444551184,3,[2098192,2147485712,4297066496])) (.leaf (21743274242,3,[268437506,4294969600,17179869442]))) (.branch 259 (.leaf (2148025368,3,[525328,540680,2147483664,2147500032])) (.leaf (34359780352,3,[40960,34359771136])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn2 qn7 stg0=true:=by decide +kernel
def stg8:TreeB:=(.branch 444 (.branch 370 (.branch 333 (.leaf (13153356032,3,[268453888,4294969600,8589934848,8589950976])) (.leaf (4301260048,3,[2098192,4194576,4297064704]))) (.branch 407 (.leaf (21743274018,3,[268437506,4294969376,17179869218])) (.leaf (21544318308,6,[262240,266596,2106368,4297064768,17179877412])))) (.branch 518 (.branch 481 (.leaf (21476943104,4,[2106368,4297064704,4297065472])) (.leaf (17823573177,6,[533520,4325520,571998345,572391593,17213431840]))) (.branch 555 (.leaf (22817015810,4,[268437506,4563404800, qn30])) (.leaf (23605577730,5,[285214722, qn30,18824069122,18975064066])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg8:treeOK qn2 qn7 stg8=true:=by decide +kernel
def stg16:TreeB:=(.branch 740 (.branch 666 (.branch 629 (.leaf (17184072848,3,[9232,4194448,17179877504])) (.leaf (35102164112,5,[4194448,536903808,608174208,34493988864]))) (.branch 703 (.leaf (19327362066,3,[9232,2147483650,2147483664,17179877378])) (.leaf (98944,3,[32896,33280])))) (.branch 814 (.branch 777 (.leaf (52315595920,6,[4194448,570458240,17750335616,34359747600,34493988864])) (.leaf (52315595920,6,[4194448,17750335616,34493988864,34493998096]))) (.branch 851 (.leaf (23962524006,6,[69892,2152136800,2415921154,6447106400,17179869222])) (.leaf (35102688409,6,[4194448,537428105,34493988864,34494514192])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg16:treeOK qn2 qn7 stg16=true:=by decide +kernel
def stg24:TreeB:=(.branch 1036 (.branch 962 (.branch 925 (.leaf (17184072752,3,[9232,4194352,17179877408])) (.leaf (6044024960,5,[138444928,1610645632,5502959616]))) (.branch 999 (.leaf (57682207744,6,[5370806272,18824077312,34361844736,34493988864])) (.leaf (21743274018,4,[268437506,17179869218,17448304642])))) (.branch 1110 (.branch 1073 (.leaf (6174033920,4,[268453888,4563404800, qn30])) (.leaf (1912866914,5,[33554466,1073743936,1644167168,1644429408]))) (.branch 1147 (.leaf (23605577730,6,[151027712,419465218, qn30,18824069122])) (.leaf (1652855652,6,[8421888,33554468,1073742144,1644199936,1644204804])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg24:treeOK qn2 qn7 stg24=true:=by decide +kernel
def stg32:TreeB:=(.branch 1332 (.branch 1258 (.branch 1221 (.leaf (17823573177,6,[533520,1441824,4325520,571998345,17751875753])) (.leaf (35102688409,6,[524297,536903809,34494514192,34498183312]))) (.branch 1295 (.leaf (23605577730,5,[151027712,285214722,4630513664, qn30,18824069122])) (.leaf (6111204224,6,[4259968,134320896,1610645632,5502960384])))) (.branch 1406 (.branch 1369 (.leaf (19669083194,6,[533520,1589256,2153119792,2421571634,17179877410])) (.leaf (17448306786,4,[2112,268437506,17179869218,17448306690]))) (.branch 1443 (.leaf (17449369634,3,[1064992,268451842,17179869218,17448304674])) (.leaf (20237526162,6,[570434704,2151678096,2986344578,17213431810])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg32:treeOK qn2 qn7 stg32=true:=by decide +kernel
def stg40:TreeB:=(.branch 1628 (.branch 1554 (.branch 1517 (.leaf (541590672,3,[525328,4194448,537395328])) (.leaf (34930275988,5,[65680,33562628,570458240,34359771648,34930205840]))) (.branch 1591 (.leaf (40469300233,6,[524297,1610645505,34496611328,39864795136])) (.leaf (8543832192,7,[151027712,1610645632,2302705792,2432698368, qn30])))) (.branch 1702 (.branch 1665 (.leaf (6392170505,5,[285231104,1610661897,1761656841,4630513664, qn30])) (.leaf (8543902592,7,[151028224,1610716032,2151743616,4043344000,5368711424]))) (.branch 1739 (.leaf (35102688409,6,[4194448,536903809,34360263696,34493988864,34565260304])) (.leaf (23605577730,6,[151027712,285214722,5519738880,18824069122])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg40:treeOK qn2 qn7 stg40=true:=by decide +kernel
def stg48:TreeB:=(.branch 1924 (.branch 1850 (.branch 1813 (.leaf (51753919536,5,[12976176,17179877408,34359747600,51682222112])) (.leaf (40473040784,7,[4259984,1610716032,5370806528,34493989376,35972482192]))) (.branch 1887 (.leaf (52315595920,4,[4194448,34359747600,34565260304,52244291712])) (.leaf (19327362066,4,[9232,2147483650,2147483664,2147484688])))) (.branch 1998 (.branch 1961 (.leaf (20237910178,6,[570818720,2151809152,2986344578,17213423650])) (.leaf (8394262729,6,[1610612865,2153119936,2153136329,2415937536,5368711232]))) (.branch 2035 (.leaf (17822000304,6,[4325520,570434704,570818720,17213431840])) (.leaf (23188481120,5,[1646273536,5371068512,5941493856,17213431840])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg48:treeOK qn2 qn7 stg48=true:=by decide +kernel
def stg56:TreeB:=(.branch 2220 (.branch 2146 (.branch 2109 (.leaf (6392170505,6,[151027712,419481600,1610661897, qn30])) (.leaf (23605577730,6,[151027712,285214722,1644199936,4781508608, qn30]))) (.branch 2183 (.leaf (21970028642,5,[285214722,4303620192,17179869218,17339252770])) (.leaf (35102688409,6,[4194448,536903809,537428105,34360263696,34493988864])))) (.branch 2294 (.branch 2257 (.leaf (23455877227,6,[268453890,1645232137,1645494377,5368711232,18825101355])) (.leaf (52315595920,5,[4194448,71304208,17750335616,34359747600,52244291712]))) (.branch 2331 (.leaf (21744322594,5,[1048576,268437506,4296017952,17180917794])) (.leaf (23018375170,6,[268437506, qn30,18253643778,22884124674])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg56:treeOK qn2 qn7 stg56=true:=by decide +kernel
def tc900:TreeB:=(.branch 1184 (.branch 592 (.branch 296 stg0 stg8) (.branch 888 stg16 stg24)) (.branch 1776 (.branch 1480 stg32 stg40) (.branch 2072 stg48 stg56)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc900:treeOK qn2 qn7 tc900=true:=(joinTree (a:=1184) (joinTree (a:=592) (joinTree (a:=296) ostg0 ostg8) (joinTree (a:=888) ostg16 ostg24)) (joinTree (a:=1776) (joinTree (a:=1480) ostg32 ostg40) (joinTree (a:=2072) ostg48 ostg56)))
abbrev coreR:List St:=(((mkInpwA qn2 qn7 [(32556154238,10),(25608404374,9),(16985447833,9),(25608727794,9),(60119100562,10),(42906209433,10),(57692431465,10),(52325950649,10),(23615293547,10),(10238244341,10)] qa16).sublists.filter (okRoot qn56 qn57 640511947004070179 13)).map (fun l=>⟨0,Nat.sub 640511947004070179 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL qn2 qn56 qn57 12)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc900 (marker5 tc900)) qn2 qn7 33123963981 qn56 qn57 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 6).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece6:((kidsR.drop 6).take 7).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece13:((kidsR.drop 13).take 5).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece18:((kidsR.drop 18).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece19:(kidsR.drop 19).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 13)=true:=expandV (speedB tc900 (marker5 tc900)) qn2 qn7 33123963981 qn56 qn57 10 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 12) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=6) piece6 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=13) piece13 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=18) piece18 piece19))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z900:V qn2 qn7 qa16 13:=ePX (Q:=qn7) (M:=qn2) (A:=qa16) (K:=13) (target:=qn7) (ngoal:=33123963981) (mQ:=qn56) (guard:=qn57) (binit:=640511947004070179) (lanes:=[(32556154238,10),(25608404374,9),(16985447833,9),(25608727794,9),(60119100562,10),(42906209433,10),(57692431465,10),(52325950649,10),(23615293547,10),(10238244341,10)]) (speedPick (marker5 tc900) oc900) (by decide +kernel) (bc z865 (bc z866 (bc z867 (bc z878 (bc z884 (bc z885 (bc z889 (bc z890 (bc z891 (bc z899 ball_nil)))))))))) wholer
end Layer900
open Layer900 (z900)
lemma z901:V qn2 6525897758 (inpA 4015) 13:=trC 0x61b6c475766372161c3e245134344938a7933d58d27c664771865e3812c82da29f8d039d60f10c35955434554e z900 (by decide +kernel)
lemma sol4015:root 4015:=killP (Ms:=qn2) (Ks:=13) (by decide +kernel) z901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all13:SubRefute gMF 13:=finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125332__k14_aux
namespace PEqualNP.Outside.V_meta_125332__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.not,[11]⟩,⟨.and,[5,7]⟩,⟨.or,[1,6]⟩,⟨.and,[10,2]⟩,⟨.or,[8,0]⟩,⟨.or,[3,13]⟩,⟨.and,[12,14]⟩,⟨.not,[18]⟩,⟨.or,[16,15]⟩,⟨.or,[10,19]⟩,⟨.or,[17,14]⟩,⟨.and,[20,12]⟩,⟨.or,[22,23]⟩,⟨.and,[24,21]⟩],25⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size≤14 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 6525897758 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125332__k14_aux
theorem PEqualNP.Outside.V_meta_125332__k14:((∃ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C) ∧
(∀ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C →
  14 ≤ C.size)):=by
  refine ⟨PEqualNP.Outside.V_meta_125332__k14_aux.upper14, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125332__k14_aux.lower PEqualNP.Outside.V_meta_125332__k14_aux.all13 C hf rb hr
