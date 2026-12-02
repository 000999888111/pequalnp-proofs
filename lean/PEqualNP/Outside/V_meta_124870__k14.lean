import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124870__k14_aux
abbrev NPs:= List (Nat × Nat)
abbrev Ns:= List Nat
abbrev Nf:= Finset Nat


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α: Type} [DecidableEq α] (bop: α → α → Finset α) (uop: α → Finset α) (goal: α)

def build: ℕ → Finset α → Prop
  | 0,av => goal ∈ av
  | k + 1,av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av,a ≠ b ∧ ∃ z ∈ bop a b,build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a,build k (insert z av))

def reachAv: ℕ → Finset α → Finset α → Prop
  | 0,av0,av => av ⊆ av0
  | u + 1,av0,av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0,a ≠ b ∧ ∃ z ∈ bop a b,reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a,reachAv u (insert z av0) av)

def stepOk (A: Finset α) (z: α): Prop:=
  (∃ a b,a ≠ b ∧ A = {a,b} ∧ z ∈ bop a b) ∨ (∃ a,A = {a} ∧ z ∈ uop a)

def zz55 (s: Finset α) (z: α) (s': Finset α): Prop:=
  ∃ A rest: Finset α,stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def zz9: List α → Finset α → Prop
  | [],s => s = {goal}
  | z :: zs,s => ∃ s',zz55 bop uop s z s' ∧ zz9 zs s'

variable {bop uop goal}

theorem zz170 {k n: ℕ} {av: Finset α} (h: build bop uop goal k av) (hle: k ≤ n) :
    build bop uop goal n av:= by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem zz87 {k: ℕ} {av1 av2: Finset α} (h: build bop uop goal k av1) (hsub: av1 ⊆ av2) :
    build bop uop goal k av2:= by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem zz53 {u: ℕ} {av0 av1 av2: Finset α}
    (h: reachAv bop uop u av0 av1) (hsub: av2 ⊆ av1): reachAv bop uop u av0 av2:= by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)

theorem zz141 {u m: ℕ} {av0 av: Finset α}
    (hr: reachAv bop uop u av0 av) (hb: build bop uop goal m av) :
    build bop uop goal (u + m) av0:= by
  induction u generalizing av0 with
  | zero => simpa using zz87 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)

theorem zz92 {u: ℕ} {av0 av: Finset α} (h: reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av:= Or.inl h

theorem zz103 {u: ℕ} {av0 av: Finset α} (h: reachAv bop uop u av0 av)
    {a b z: α} (ha: a ∈ av) (hb: b ∈ av) (hab: a ≠ b) (hz: z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av):= by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)

theorem zz102 {u: ℕ} {av0 av: Finset α} (h: reachAv bop uop u av0 av)
    {a z: α} (ha: a ∈ av) (hz: z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av):= by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)

theorem zz181 {u: ℕ} {av0 s s': Finset α} {z: α}
    (hr: reachAv bop uop u av0 s) (hs: zz55 bop uop s z s') :
    reachAv bop uop (u + 1) av0 s':= by
  rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
  have hsub: rest ⊆ s:= hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  · have ha: a ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    have hb: b ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    exact zz53 (zz103 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha: a ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    exact zz53 (zz102 hr ha hz) (Finset.insert_subset_insert z hsub)

theorem zz123 {k: ℕ} {av: Finset α} (h: build bop uop goal k av) :
    ∃ zs: List α,zs.length ≤ k ∧ ∃ s ⊆ av,zz9 bop uop goal zs s:= by
  induction k generalizing av with
  | zero => exact ⟨[],Nat.le_refl 0, {goal},Finset.singleton_subset_iff.mpr h,rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · obtain ⟨zs,hlen,s,hs,htr⟩:= ih skip
      exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
    · obtain ⟨zs,hlen,t,ht,htr⟩:= ih tail
      by_cases sub: t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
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
        let s: Finset α:= ({a,b}: Finset α) ∪ rest
        have hs: s ⊆ av:= Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a,b},rest,Or.inl ⟨a,b,hab,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩, ?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr
    · obtain ⟨zs,hlen,t,ht,htr⟩:= ih tail
      by_cases sub: t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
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
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a},rest,Or.inr ⟨a,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩, ?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr

theorem zz147 {zs: List α} {s: Finset α} (h: zz9 bop uop goal zs s) :
    build bop uop goal zs.length s:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
    have hb:= ih htl
    have hsub: insert z rest ⊆ insert z s:= Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
        b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,zz87 hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,zz87 hb hsub⟩)

theorem zz24 {zs: List α} {s: Finset α} (h: zz9 bop uop goal zs s) :
    s.card ≤ zs.length + 1:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm => hout (Finset.mem_union_right _ hm)
    have ht:= ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:= Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
    · have h1:= Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton,List.length_cons] at hu ⊢; omega

theorem zz129 (D: α → Prop) (hd: D goal)
    (hbop: ∀ a b, ∀ z ∈ bop a b,D z → D a ∨ D b)
    (huop: ∀ a, ∀ z ∈ uop a,D z → D a)
    {zs: List α} {s: Finset α} (h: zz9 bop uop goal zs s): ∃ w ∈ s,D w:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
    obtain ⟨w,hw,hD⟩:= ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
    · exact ⟨w,Finset.mem_union_right _ hw,hD⟩

theorem zz81 (D: α → Prop) (hd: D goal)
    (hbop: ∀ a b, ∀ z ∈ bop a b,D z → D a ∨ D b)
    {zs: List α} {s: Finset α} (h: zz9 bop uop goal zs s) (hc: s.card = zs.length + 1) :
    ∃ w ∈ s,D w:= by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm => hout (Finset.mem_union_right _ hm)
    have ht:= zz24 htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:= Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
    · have h1:= Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard': (insert z rest).card = zs.length + 1:= by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w,hw,hD⟩:= ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨w,Finset.mem_union_right _ hw,hD⟩
    · simp only [Finset.card_singleton,List.length_cons] at hu hc; omega

end Live

section Por

variable (bop: ℕ → ℕ → Nf) (uop: ℕ → Nf) (goal: ℕ)

def zz130 (ls: ℕ) (s: Nf) (z: ℕ) (s': Nf): Prop:=
  ∃ A rest: Nf,stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor: ℕ → Ns → Nf → Prop
  | _,[],s => s = {goal}
  | ls,z :: zs,s => ∃ s',zz130 bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem zz27 {ls: ℕ} {zs: Ns} {s: Nf} (h: livePor bop uop goal ls zs s) :
    zz9 bop uop goal zs s:= by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
    exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩

lemma zz190 {s0 s1 s2: Nf} {z1 z2: ℕ}
    (h1: zz55 bop uop s0 z1 s1) (h2: zz55 bop uop s1 z2 s2)
    (hnot: ¬ zz130 bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0,zz55 bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm,zz55 bop uop s0 z2 sm ∧ zz55 bop uop sm z1 s2):= by
  rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
  rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
  have hne: z1 ≠ z2:= fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond: ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2):= fun hc =>
    hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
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
      have: insert z1 r1 = A2 ∪ insert z1 Q:= by rw [← hs1,hs1', ← hr2_eq]
      rw [this,Finset.union_insert]
    by_cases hx: x = z1
    · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
    · simpa [Finset.mem_insert,hx] using hmem
  by_cases hz2_0: z2 ∈ s0
  · left
    have hz2_nr1: z2 ∉ r1:= fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1: z2 ∈ A1:= (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_,A1,insert z2 Q,hok1, ?_, ?_, ?_⟩
    · rw [hs0,hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union,Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2,hr2_eq,Finset.insert_comm]
  · right
    refine ⟨hlt,insert z2 (A1 ∪ Q),
      ⟨A2,A1 ∪ Q,hok2,hz2_0, ?_,rfl⟩,
      ⟨A1,insert z2 Q,hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0,hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2,hr2_eq,Finset.insert_comm]

def listLex: Ns → Ns → Prop
  | [],[] => False
  | a :: xs,b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _,_ => False

lemma zz131 (pfx: Ns) {xs ys: Ns} (h: listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys):= by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl,ih⟩

lemma zz211: ∀ (t: ℕ) (P: Ns → Prop),
    (∃ xs,xs.length = t ∧ P xs) →
    ∃ xs,xs.length = t ∧ P xs ∧ ∀ ys,ys.length = t → P ys → ¬ listLex ys xs:= by
  intro t; induction t with
  | zero =>
    intro P ⟨xs,hlen,hP⟩
    have hx: xs = []:= List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[],rfl,hP,fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd: ∃ a: ℕ, ∃ tl: Ns,tl.length = t ∧ P (a :: tl):= by
      rcases hex with ⟨xs,hlen,hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
    let a0:= Nat.find hex_hd
    have ha0: ∃ tl: Ns,tl.length = t ∧ P (a0 :: tl):= Nat.find_spec hex_hd
    obtain ⟨tl0,htl_len,htl_P,htl_min⟩:= ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl,hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def zz18 (bop: ℕ → ℕ → Nf) (uop: ℕ → Nf): Ns → Nf → Nf → Prop
  | [],s0,s => s = s0
  | z :: zs,s0,s => ∃ sm,zz55 bop uop s0 z sm ∧ zz18 bop uop zs sm s

lemma zz160 {p q: Ns} {s0 s1 s2: Nf}
    (h1: zz18 bop uop p s0 s1) (h2: zz18 bop uop q s1 s2) :
    zz18 bop uop (p ++ q) s0 s2:= by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩

lemma zz189 {p: Ns} {s0 s1 s2: Nf} {z: ℕ}
    (h1: zz18 bop uop p s0 s1) (h2: zz55 bop uop s1 z s2) :
    zz18 bop uop (p ++ [z]) s0 s2:=
  zz160 h1 ⟨s2,h2,rfl⟩

lemma zz96 {p q: Ns} {s0 s1: Nf}
    (h1: zz18 bop uop p s0 s1) (h2: zz9 bop uop goal q s1) :
    zz9 bop uop goal (p ++ q) s0:= by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩

lemma zz136 {p: Ns} {av0 s0 s: Nf}
    (hsub: s0 ⊆ av0) (h: zz18 bop uop p s0 s) :
    reachAv bop uop p.length av0 s:= by
  have h0: reachAv bop uop 0 av0 s0:= hsub
  have go: ∀ (p: Ns) (u: ℕ) (s1 s2: Nf),
      reachAv bop uop u av0 s1 → zz18 bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2:= by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm,hst,htr⟩
      have hr':= zz181 hr hst
      have res:= ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma zz162 {t: ℕ} {av0 s0: Nf} {full_zs: Ns} (hs0: s0 ⊆ av0)
    (hmin_len: ∀ zs,zs.length < t → ∀ s ⊆ av0, ¬ zz9 bop uop goal zs s)
    (hmin_lex: ∀ ys,ys.length = t → (∃ s' ⊆ av0,zz9 bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx: Ns) (pfx: Ns) (s: Nf),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      zz18 bop uop pfx s0 s →
      zz9 bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s:= by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next,hst2,htr_tl⟩
    have hpor2: zz130 bop uop (pfx.getLastD 0) s z2 s_next:= by
      cases hpeq: pfx.reverse with
      | nil =>
        have hp: pfx = []:= List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
        exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
      | cons z1 prev_rev =>
        have hp: pfx = prev_rev.reverse ++ [z1]:= by
          have:= congrArg List.reverse hpeq; simpa using this
        have hlast: pfx.getLastD 0 = z1:= by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit: ∃ s_prev,zz18 bop uop prev_rev.reverse s0 s_prev ∧ zz55 bop uop s_prev z1 s:= by
          rw [hp] at hreach
          have go: ∀ L s_cur,zz18 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev,zz18 bop uop L s_cur s_prev ∧ zz55 bop uop s_prev z1 s:= by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold zz18 at hr
              rcases hr with ⟨sm,hs1,hsm⟩
              unfold zz18 at hsm; subst hsm
              exact ⟨s_cur,rfl,hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm,zz55 bop uop s_cur u sm ∧ zz18 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm,hsu,htr_u⟩
              obtain ⟨s_prev,htr_p,hst1⟩:= ihp sm htr_u
              exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev,hr_prev,hst1⟩:= hsplit
        rcases zz190 hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
        · have hr_av: reachAv bop uop prev_rev.reverse.length av0 s':=
            zz53 (zz136 hs0 hr_prev) hs'sub
          have htr_short: zz9 bop uop goal (z1 :: sfx) s':= ⟨s_next,hst_short,htr_tl⟩
          have hb_tl: build bop uop goal (1 + sfx.length) s':= by
            simpa [Nat.add_comm] using zz147 htr_short
          have hb_all: build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            zz141 hr_av hb_tl
          obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:= zz123 hb_all
          have hlt_t: zs'.length < t:= by
            rw [← heq_full,hp] at hlen; simp only [List.length_append,List.length_cons,List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:= prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys: zz9 bop uop goal ys s0:=
            zz96 hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
          have hlen_ys: ys.length = t:= by
            rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢; omega
          have hlex: listLex ys full_zs:= by
            have heq: full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):= by rw [← heq_full,hp]; simp
            rw [heq]; exact zz131 prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
    have hreach': zz18 bop uop (pfx ++ [z2]) s0 s_next:= zz189 hreach hst2
    have heq': (pfx ++ [z2]) ++ sfx = full_zs:= by simpa [List.append_assoc] using heq_full
    have hlast': (pfx ++ [z2]).getLastD 0 = z2:= by simp
    have htl_por:= ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next,hpor2,htl_por⟩

theorem zz122 {k: ℕ} {av0: Nf} (h: build bop uop goal k av0) :
    ∃ zs: Ns,zs.length ≤ k ∧ ∃ s ⊆ av0,livePor bop uop goal 0 zs s:= by
  classical
  obtain ⟨zs0,hle0,s0,hs0,htr0⟩:= zz123 h
  have hex: ∃ t: ℕ, ∃ zs: Ns,zs.length = t ∧ ∃ s ⊆ av0,zz9 bop uop goal zs s:=
    ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
  let t:= Nat.find hex
  have ht_le: t ≤ k:= le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
  have ht_spec: ∃ zs: Ns,zs.length = t ∧ ∃ s ⊆ av0,zz9 bop uop goal zs s:= Nat.find_spec hex
  have hmin_len: ∀ zs,zs.length < t → ∀ s ⊆ av0, ¬ zz9 bop uop goal zs s:= by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
  obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩:=
    zz211 t (fun xs => ∃ s ⊆ av0,zz9 bop uop goal xs s) ht_spec
  refine ⟨zs,hzs_len ▸ ht_le,s,hs, ?_⟩
  have hpor:= zz162 hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem zz159 {β: Type} (L: List β) (f: β → Bool) (c: ℕ)
    (h1: (L.take c).all f = true) (h2: (L.drop c).all f = true): L.all f = true:= by
  rw [← List.take_append_drop c L,List.all_append,h1,h2]; rfl

theorem zz0 {β: Type} (L: List β) (f: β → Bool) (s c: ℕ)
    (h1: ((L.drop s).take c).all f = true) (h2: (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true:= by
  have h2': ((L.drop s).drop c).all f = true:= by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2']; rfl

theorem zz281 {α: Type} {P: α → Prop}: ∀ x ∈ ([]: List α),P x:= fun _ h => nomatch h

theorem zz28 {α: Type} {P: α → Prop} {a: α} {l: List α} (ha: P a) (hl: ∀ x ∈ l,P x) :
    ∀ x ∈ a :: l,P x:= fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem zz51 {α: Type} {f: α → ℕ} {goal: ℕ} {ws: List α}
    (hn: (ws.map f).Nodup) (hs: (ws.map f).toFinset = {goal}) :
    ∃ a,ws = [a] ∧ f a = goal:= by
  have hc:= List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w,rfl,by simpa using hs⟩
    | cons => simp at hc

lemma zz245 {α: Type} {a b: α} {ws: List α} (ha: a ∈ ws) (hb: b ∈ ws) (hab: a ≠ b) :
    ∃ l0 l1 post,ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))):= by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1,post,rfl⟩:= List.append_of_mem hb'
        exact ⟨[],l1,post,Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1,post,rfl⟩:= List.append_of_mem ha'
        exact ⟨[],l1,post,Or.inr rfl⟩
      · obtain ⟨l0,l1,post,h | h⟩:= ih ha' hb'
        · exact ⟨x :: l0,l1,post,Or.inl (by simp [h])⟩
        · exact ⟨x :: l0,l1,post,Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b: ℕ): Nat.land a b = a &&& b:= rfl
lemma lor_eq (a b: ℕ): Nat.lor a b = a ||| b:= rfl
lemma xor_eq (a b: ℕ): Nat.xor a b = a ^^^ b:= rfl

theorem brec {α: Type} (f t: α) (c: Bool) :
    (Bool.rec (motive:= fun _ => α) f t c) = if c = true then t else f:= by
  cases c <;> rfl

def laneVal (x l: ℕ): ℕ:= (x >>> (6 * l)) &&& 63

lemma zz116 (x l: ℕ): laneVal x l = (x / 64 ^ l) % 64:= by
  unfold laneVal
  have h63: (63: ℕ) = 2 ^ 6 - 1:= by decide
  have h64: (64: ℕ) ^ l = 2 ^ (6 * l):= by
    have: (64: ℕ) = 2 ^ 6:= by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]

lemma zz15 (x: ℕ): laneVal x 0 = x % 64:= by rw [zz116]; simp

lemma zz16 (x l: ℕ): laneVal x (l + 1) = laneVal (x / 64) l:= by
  rw [zz116,zz116,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

lemma zz42 (x y l: ℕ): laneVal (x &&& y) l = laneVal x l &&& laneVal y l:= by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63: ℕ).testBit r <;> rfl

lemma zz82 (x y l: ℕ): laneVal (x ||| y) l = laneVal x l ||| laneVal y l:= by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63: ℕ).testBit r <;> rfl

lemma zz86: ∀ (L x y: ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L,laneVal (x + y) l = laneVal x l + laneVal y l:= by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0: x = 0:= by simp at hx; omega
    have hy0: y = 0:= by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy': y / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0: x % 64 + y % 64 < 64:= by simpa [zz15] using hsum 0 (Nat.zero_lt_succ L)
    have htail: ∀ l < L,laneVal (x / 64) l + laneVal (y / 64) l < 64:= fun l hl => by
      simpa [zz16] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩:= ih (x / 64) (y / 64) hx' hy' htail
    have hdiv: (x + y) / 64 = x / 64 + y / 64:= by omega
    have hmod: (x + y) % 64 = x % 64 + y % 64:= by omega
    refine ⟨?_,fun l hl => ?_⟩
    · have: 64 ^ (L + 1) = 64 * 64 ^ L:= by rw [Nat.pow_succ,Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [zz15,zz15,zz15,hmod]
      | succ l => rw [zz16,zz16,zz16,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma zz6: ∀ (L x y: ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L,laneVal (x - y) l = laneVal x l - laneVal y l:= by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0: x = 0:= by simp at hx; omega
    have hy0: y = 0:= by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy': y / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0: y % 64 ≤ x % 64:= by simpa [zz15] using hle 0 (Nat.zero_lt_succ L)
    have htail: ∀ l < L,laneVal (y / 64) l ≤ laneVal (x / 64) l:= fun l hl => by
      simpa [zz16] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩:= ih (x / 64) (y / 64) hx' hy' htail
    have hge_div: y / 64 ≤ x / 64:= by
      by_contra hlt
      have hgt: x / 64 < y / 64:= Nat.lt_of_not_le hlt
      have: ∀ (k a b: ℕ),a < 64 ^ k → b < 64 ^ k → (∀ l < k,laneVal b l ≤ laneVal a l) → b ≤ a:= by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha': a / 64 < 64 ^ k:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
          have hb': b / 64 < 64 ^ k:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
          have hhd: b % 64 ≤ a % 64:= by simpa [zz15] using h 0 (Nat.zero_lt_succ k)
          have htl:= ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [zz16] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv: (x - y) / 64 = x / 64 - y / 64:= by omega
    have hmod: (x - y) % 64 = x % 64 - y % 64:= by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl => ?_⟩
    cases l with
    | zero => rw [zz15,zz15,zz15,hmod]
    | succ l => rw [zz16,zz16,zz16,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def zz8: ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * zz8 L

def zz26 (K: ℕ): NPs → ℕ
  | [] => 0
  | (_,lb) :: rest => (32 + K - lb) + 64 * zz26 K rest

lemma zz30: ∀ (L x: ℕ),x < 64 ^ L →
    (x &&& zz8 L = zz8 L ↔ ∀ l < L,32 ≤ laneVal x l):= by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0: x = 0:= by simp at hx; omega
    subst hx0; simp [zz8]
  | succ L ih =>
    intro x hx
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hsplit: ∀ a b: ℕ,(a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):= by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64: (64: ℕ) = 2 ^ 6:= by decide
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
          by_cases hr: r < 6
          · simp only [hr,decide_true,Bool.true_and]; rw [← Nat.testBit_land,h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64: (64: ℕ) = 2 ^ 6:= by decide
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow, ← Nat.testBit_land,h]
      · rintro ⟨hlo,hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr: r < 6
        · have h64: (64: ℕ) = 2 ^ 6:= by decide
          have h1:= congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
          simp only [hr,decide_true,Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64: (64: ℕ) = 2 ^ 6:= by decide
          have hr': r = (r - 6) + 6:= by omega
          have h1:= congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
          rw [hr',Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold zz8
    have hm: (32 + 64 * zz8 L) % 64 = 32:= by omega
    have hd: (32 + 64 * zz8 L) / 64 = zz8 L:= by omega
    rw [hm,hd,ih (x / 64) hx']
    have hbit32: ∀ v < 64,(v &&& 32 = 32 ↔ 32 ≤ v):= by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0,htl⟩ l hl
      cases l with
      | zero => rw [zz15]; exact h0
      | succ l => rw [zz16]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [zz15] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [zz16] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma zz94 (K: ℕ) (lns: NPs)
    (hK: K ≤ 30) (hLb: ∀ p ∈ lns,1 ≤ p.2 ∧ p.2 ≤ 31) :
    zz26 K lns < 64 ^ lns.length ∧
    ∀ l < lns.length,laneVal (zz26 K lns) l = 32 + K - (lns.getD l (0,0)).2:= by
  induction lns with
  | nil => exact ⟨by simp [zz26],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp:= hLb p (by simp)
    obtain ⟨hlt,hl_eq⟩:= ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval: 32 + K - p.2 < 64:= by omega
    unfold zz26
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; omega
    · cases l with
      | zero => rw [zz15]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [zz16]
        have hdiv: ((32 + K - p.2) + 64 * zz26 K rest) / 64 = zz26 K rest:= by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma zz32 {x y L: ℕ} (hx: x < 64 ^ L): x &&& y < 64 ^ L:=
  lt_of_le_of_lt Nat.and_le_left hx

lemma zz239 {u v: ℕ} (hu: u ≤ 1) (hv: v ≤ 1): (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1):= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma zz207 {u v: ℕ} (hu: u ≤ 1) (hv: v ≤ 1): (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1):= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma zz241 {x y: ℕ} (hx: x ≤ 1) (hy: y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1):= by
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma zz182 {aa ab ba bb: ℕ} (h1: aa ≤ 1) (h2: ab ≤ 1) (h3: ba ≤ 1) (h4: bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)):= by
  rcases (by omega: aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega: ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega: ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega: bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma zz206 {aa ab ba bb: ℕ} (h1: aa ≤ 1) (h2: ab ≤ 1) (h3: ba ≤ 1) (h4: bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)):= by
  rcases (by omega: aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega: ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega: ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega: bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma zz240 {u v x y: ℕ} (h1: u ≤ 1) (h2: v ≤ 1) (h3: x ≤ 1) (h4: y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1:= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma zz259 {u v x y: ℕ} (h1: u ≤ 1) (h2: v ≤ 1) (h3: x ≤ 1) (h4: y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1:= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma zz43 {x y L: ℕ} (hx: x < 64 ^ L) (hy: y < 64 ^ L): x ||| y < 64 ^ L:= by
  have h64: (64: ℕ) ^ L = 2 ^ (6 * L):= by
    have: (64: ℕ) = 2 ^ 6:= by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b: ℕ): Nf:= ({a &&& b,a ||| b}: Nf).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a: ℕ): Nf:= ({M ^^^ a}: Nf).filter (fun z => z ≠ 0 ∧ z ≠ M)
def zz12 (M: ℕ) (av: Nf) (x: ℕ): Prop:= x = 0 ∨ x = M ∨ x ∈ av

lemma zz258 (M a b: ℕ): bopM M a b = bopM M b a:= by
  simp [bopM,Nat.and_comm,Nat.or_comm,Finset.pair_comm]

lemma zz14 (M a b: ℕ): (a &&& b) &&& M = (a &&& M) &&& (b &&& M):= by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma zz23 (M a b: ℕ): (a ||| b) &&& M = (a &&& M) ||| (b &&& M):= by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land,Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma zz68 {M M': ℕ} (hsub: M' &&& M = M') (a: ℕ): (M ^^^ a) &&& M' = M' ^^^ (a &&& M'):= by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:= congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma zz41 {M x: ℕ} (h: x &&& M = x): x ||| M = M:= by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:= congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma zz91 {M M': ℕ} (av: Nf) {a b z: ℕ}
    (ha: zz12 M' av (a &&& M')) (hb: zz12 M' av (b &&& M'))
    (hz: z ∈ bopM M a b) :
    zz12 M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av,a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b'):= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  by_cases h0: z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1: z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [zz14] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1,Nat.and_comm,zz14]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1,Nat.and_assoc,Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he: a &&& M' = b &&& M'
            · left; rw [he,Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
      · rw [zz23] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0,Nat.zero_or]; exact hb
        · rw [ha1,Nat.or_comm,zz41 (by rw [Nat.and_assoc,Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0,Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1,zz41 (by rw [Nat.and_assoc,Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he: a &&& M' = b &&& M'
            · left; rw [he,Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩

lemma zz90 {M M': ℕ} (hsub: M' &&& M = M') (av: Nf) {a z: ℕ}
    (ha: zz12 M' av (a &&& M')) (hz: z ∈ uopM M a) :
    zz12 M' av (z &&& M') ∨ (∃ a' ∈ av,(z &&& M') ∈ uopM M' a'):= by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  rw [zz68 hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0: M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1: M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩

def zz5 (M' w: ℕ): Bool:= decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma zz21 (M' w: ℕ): zz5 M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):= by
  unfold zz5; simp

theorem zz70 {M M' tg0: ℕ} (hsub: M' &&& M = M')
    (ht0: tg0 &&& M' ≠ 0) (ht1: tg0 &&& M' ≠ M') :
    ∀ (zs: Ns) (s: Nf) (av: Nf),
      zz9 (bopM M) (uopM M) tg0 zs s →
      (∀ w ∈ s,zz12 M' av (w &&& M')) →
      ∃ m,m + (s.filter (fun w => zz5 M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (tg0 &&& M') m av:= by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {tg0} at htr; subst htr
    have hnf: zz5 M' tg0 = false:= by
      cases h: zz5 M' tg0
      · rfl
      · rcases (zz21 M' tg0).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc: ({tg0}: Nf).filter (fun w => zz5 M' w = true) = ∅:= by
      ext x; simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
      rintro rfl; simp [hnf]
    refine ⟨0,by simp [hfc], ?_⟩
    rcases hinv tg0 (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest: ∀ w ∈ rest,zz12 M' av (w &&& M'):= fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have ha_mem: a ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem: b ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:= hinv a ha_mem
      have hb_inv:= hinv b hb_mem
      have hcard_s: (s.filter (fun w => zz5 M' w = true)).card ≤
          (rest.filter (fun w => zz5 M' w = true)).card +
          (if zz5 M' a = true then 1 else 0) + (if zz5 M' b = true then 1 else 0):= by
        rw [hs,Finset.filter_union]
        have hu:= Finset.card_union_le (({a,b}: Nf).filter (fun w => zz5 M' w = true))
          (rest.filter (fun w => zz5 M' w = true))
        have hpair: (({a,b}: Nf).filter (fun w => zz5 M' w = true)).card ≤
            (if zz5 M' a = true then 1 else 0) + (if zz5 M' b = true then 1 else 0):= by
          rw [Finset.filter_insert,Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s': ((insert z rest).filter (fun w => zz5 M' w = true)).card =
          (rest.filter (fun w => zz5 M' w = true)).card + (if zz5 M' z = true then 1 else 0):= by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat: zz5 M' a = true → zz5 M' b = true → zz5 M' z = true:= by
        intro hfa hfb
        rw [zz21] at hfa hfb ⊢
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [zz14]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
        · rw [zz23]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
      by_cases htriv: zz5 M' a = true ∨ zz5 M' b = true ∨ zz5 M' z = true
      · have hz_in: zz12 M' av (z &&& M'):= by
          rcases htriv with hfa | hfb | hfz
          · rcases (zz21 M' a).mp hfa with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [zz14,h0]; left; simp
              · rw [zz23,h0,Nat.zero_or]; exact hb_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [zz14,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hb_inv
              · rw [zz23,h1,Nat.or_comm,zz41 (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (zz21 M' b).mp hfb with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [zz14,h0]; left; simp
              · rw [zz23,h0,Nat.or_zero]; exact ha_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [zz14,h1,Nat.and_assoc,Nat.and_self]; exact ha_inv
              · rw [zz23,h1,zz41 (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (zz21 M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv': ∀ w ∈ insert z rest,zz12 M' av (w &&& M'):= fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:= ih (insert z rest) av htl hinv'
        refine ⟨m', ?_,hb'⟩
        simp only [List.length_cons]
        cases hfa: zz5 M' a <;> cases hfb: zz5 M' b
        · simp only [hfa,hfb,Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:= hboth_flat hfa hfb
          simp only [hfa,hfb,hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa,hfb,hfz⟩:= htriv
        have hfa': zz5 M' a = false:= Bool.eq_false_iff.mpr hfa
        have hfb': zz5 M' b = false:= Bool.eq_false_iff.mpr hfb
        have hfz': zz5 M' z = false:= Bool.eq_false_iff.mpr hfz
        simp only [hfa',hfb',hfz',Bool.false_eq_true, ↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
        rcases zz91 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
        · have hinv': ∀ w ∈ insert z rest,zz12 M' av (w &&& M'):= fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hbm'⟩:= ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hbm'⟩
        · have hinv': ∀ w ∈ insert z rest,zz12 M' (insert (z &&& M') av) (w &&& M'):= by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hbm'⟩:= ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a',ha',b',hb',hab',z &&& M',hz',hbm'⟩)⟩
    · have ha_mem: a ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:= hinv a ha_mem
      have hzeq: z = M ^^^ a:= (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq: zz5 M' z = zz5 M' a:= by
        rw [hzeq,Bool.eq_iff_iff,zz21,zz21,zz68 hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:= congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have:= congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s: (s.filter (fun w => zz5 M' w = true)).card ≤
          (rest.filter (fun w => zz5 M' w = true)).card + (if zz5 M' a = true then 1 else 0):= by
        rw [hs,Finset.filter_union,Finset.filter_singleton]
        have hu:= Finset.card_union_le (if zz5 M' a = true then {a} else ∅)
          (rest.filter (fun w => zz5 M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
      have hcard_s': ((insert z rest).filter (fun w => zz5 M' w = true)).card =
          (rest.filter (fun w => zz5 M' w = true)).card + (if zz5 M' a = true then 1 else 0):= by
        rw [Finset.filter_insert,hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa: zz5 M' a = true
      · have hz_in: zz12 M' av (z &&& M'):= by
          rcases (zz21 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv': ∀ w ∈ insert z rest,zz12 M' av (w &&& M'):= fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:= ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
      · rcases zz90 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
        · have hinv': ∀ w ∈ insert z rest,zz12 M' av (w &&& M'):= fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hb'⟩:= ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
        · have hinv': ∀ w ∈ insert z rest,zz12 M' (insert (z &&& M') av) (w &&& M'):= by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hb'⟩:= ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a',ha',z &&& M',hz',hb'⟩)⟩

end MaskOps

section Encoding

def enc: List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem zz124 (l: List Bool) (i: ℕ): (enc l).testBit i = l.getD i false:= by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc,Nat.testBit_zero,List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one,List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (ps0: NPs) (w: ℕ): ℕ:= enc (ps0.map fun pq => w.testBit pq.1)
def hiOf (ps0: NPs) (w: ℕ): ℕ:= enc (ps0.map fun pq => w.testBit pq.2)

lemma zz152 {α: Type} (l: List α) (f: α → Bool) (r: ℕ) :
    (l.map f).getD r false = if h: r < l.length then f l[r] else false:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h: r < l.length
  · simp [h]
  · simp [h]

lemma zz19 (ps0: NPs) (w r: ℕ) :
    (loOf ps0 w).testBit r = if h: r < ps0.length then w.testBit ps0[r].1 else false:= by
  rw [loOf,zz124,zz152]

lemma zz20 (ps0: NPs) (w r: ℕ) :
    (hiOf ps0 w).testBit r = if h: r < ps0.length then w.testBit ps0[r].2 else false:= by
  rw [hiOf,zz124,zz152]

lemma zz323 (ps0: NPs) (a b: ℕ): loOf ps0 (a &&& b) = loOf ps0 a &&& loOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,zz19,zz19,zz19]
  split_ifs <;> simp

lemma loOf_or (ps0: NPs) (a b: ℕ): loOf ps0 (a ||| b) = loOf ps0 a ||| loOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,zz19,zz19,zz19]
  split_ifs <;> simp

lemma zz330 (ps0: NPs) (a b: ℕ): hiOf ps0 (a &&& b) = hiOf ps0 a &&& hiOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,zz20,zz20,zz20]
  split_ifs <;> simp

lemma hiOf_or (ps0: NPs) (a b: ℕ): hiOf ps0 (a ||| b) = hiOf ps0 a ||| hiOf ps0 b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,zz20,zz20,zz20]
  split_ifs <;> simp

lemma zz322 {M: ℕ} {ps0: NPs} (hM: ∀ pq ∈ ps0,M.testBit pq.1 = true) (a: ℕ) :
    loOf ps0 (M ^^^ a) = (2 ^ ps0.length - 1) ^^^ loOf ps0 a:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,zz19,zz19]
  by_cases hr: r < ps0.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma zz329 {M: ℕ} {ps0: NPs} (hM: ∀ pq ∈ ps0,M.testBit pq.2 = true) (a: ℕ) :
    hiOf ps0 (M ^^^ a) = (2 ^ ps0.length - 1) ^^^ hiOf ps0 a:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,zz20,zz20]
  by_cases hr: r < ps0.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M tg0: ℕ) (cells: Ns): NPs:=
  (cells.filter fun b => M.testBit b && tg0.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !tg0.testBit b).map fun q => (p,q)

lemma zz17 (M tg0: ℕ) (cells: Ns) :
    ∀ pq ∈ mkPairs M tg0 cells,
      M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false:= by
  intro pq hpq
  simp only [mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
  exact ⟨hMp,htp,hMq,htq⟩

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

abbrev Ws:= List W

structure St where
  ls: ℕ
  pz: ℕ
  ws: Ws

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

theorem zz321 (ls a b s: ℕ) (h: ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s): porOk ls a b s = true:= by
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

theorem zz305 (ls a s: ℕ) (h: ls = 0 ∨ ls = a ∨ ls < s): porOk1 ls a s = true:= by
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

def ncuts (d: Bool) (ws: Ws): ℕ:=
  List.rec (motive:= fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem zz80 (d: Bool): ncuts d [] = 0:= rfl
theorem zz37 (d: Bool) (w: W) (ws: Ws): ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws:= rfl

theorem zz174 (d: Bool) (l1 l2: Ws): ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2:= by
  induction l1 with
  | nil => simp [zz80]
  | cons x xs ih => simp [zz37,ih,Nat.or_assoc]

theorem zz97 (d: Bool) (ws: Ws) (r: ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r):= by
  induction ws with
  | nil => simp [zz80]
  | cons w ws ih => simp [zz37,ih]

def zz78 (m60: ℕ) (ws: Ws): ℕ → ℕ → Bool:=
  List.rec (motive:= fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive:= fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive:= fun _ => Bool)
               (Bool.rec (motive:= fun _ => Bool)
                 (orB
                   (Bool.rec (motive:= fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive:= fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive:= fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive:= fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def zz117 (m60: ℕ) (ws: Ws): Bool:=
  Bool.rec (motive:= fun _ => Bool) (zz78 m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive:= fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z: ℕ) (ws: Ws): memW z ws = (ws.map W.tt).contains z:= by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive:= fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec,ih,List.map_cons,List.contains_cons]
    have hq: Nat.beq z x.tt = (z == x.tt):= rfl
    rw [hq]; cases z == x.tt <;> simp

def zz52 (cell z: ℕ) (ws: Ws): Bool:=
  Bool.rec (motive:= fun _ => Bool)
    (Bool.rec (motive:= fun _ => Bool)
      (Bool.rec (motive:= fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem zz151 {cell z: ℕ} {ws: Ws} (h0: z ≠ 0) (h1: z ≠ cell) (hm: z ∉ ws.map W.tt) :
    zz52 cell z ws = true:= by
  unfold zz52; simp only [brec,memW_eq]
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
  simp only [b0,b1,bm,Bool.false_eq_true, ↓reduceIte]

def revK (xs acc: Ws) (k: Ws → Bool): Bool:=
  List.rec (motive:= fun _ => Ws → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs: Ws): ∀ acc k,revK xs acc k = k (xs.reverse ++ acc):= by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (tg0: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun a t _ => List.rec (motive:= fun _ => Bool) (Nat.beq a.tt tg0) (fun _ _ _ => false) t) ws

theorem zz167 (tg0: ℕ) (ws: Ws): isGoalW tg0 ws = (ws.map W.tt == [tg0]):= by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (tg0 ngoal: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun a t _ => List.rec (motive:= fun _ => Bool)
      (orB (Nat.beq a.tt tg0) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive:= fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) tg0) (Nat.beq (Nat.lor a.tt b.tt) tg0))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell tg0 ngoal: ℕ) (ws: Ws): Bool:=
  List.rec (motive:= fun _ => Bool) false
    (fun a t _ => List.rec (motive:= fun _ => Bool)
      (orB (Nat.beq a.tt tg0) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive:= fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt tg0)
           (orB (Nat.beq b.tt tg0)
           (orB (Nat.beq ab tg0)
           (orB (Nat.beq aob tg0)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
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

def callChk (m60: ℕ) (chkT chkS: Bool) (next: ℕ → ℕ → Ws → Bool) (ls z: ℕ) (c: Ws): Bool:=
  Bool.rec (motive:= fun _ => Bool)
    (Bool.rec (motive:= fun _ => Bool) (next ls z c) (Bool.rec (motive:= fun _ => Bool) false (next ls z c) (zz117 m60 c)) chkS)
    (Bool.rec (motive:= fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (a b: W) (sa sb pmCut: ℕ) (pre mid post: Ws) (isOr: Bool): Bool:=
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
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive:= fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive:= fun _ => Bool) false
                     (Bool.rec (motive:= fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive:= fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive:= fun _ => Bool) false
                         (Bool.rec (motive:= fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza gd0) gd0))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive:= fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive:= fun _ => Bool) false
                         (Bool.rec (motive:= fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb gd0) gd0))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive:= fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive:= fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab gd0) gd0))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (zz52 cell tt ws))
           (Nat.beq (Nat.land pz0 gd0) gd0))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (a: W) (sa: ℕ) (pre: Ws) (rem mid: Ws) (pmCut: ℕ): Bool:=
  List.rec (motive:= fun _ => Ws → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:= fun _ => Bool)
          (Bool.rec (motive:= fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 gd0 d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 gd0 d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (rem pre: Ws) (preCut: ℕ): Bool:=
  List.rec (motive:= fun _ => Ws → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:= fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 gd0 d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (a: W) (preCut: ℕ) (pre post: Ws): Bool:=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive:= fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive:= fun _ => Bool) false
          (Bool.rec (motive:= fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive:= fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive:= fun _ => Bool) false
                    (Bool.rec (motive:= fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive:= fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive:= fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive:= fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:= fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza gd0) gd0))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (zz52 cell tt ws))
          (Nat.beq (Nat.land pz0 gd0) gd0))
      (porOk1 ls a.tt tt)

def uAux (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool) (ws: Ws)
    (rem pre: Ws) (preCut: ℕ): Bool:=
  List.rec (motive:= fun _ => Ws → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive:= fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 gd0 d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell tg0 m60 gd0: ℕ) (nk: ℕ) (next: ℕ → ℕ → Ws → Bool) (ls pz: ℕ) (ws: Ws): Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW tg0 ws)
        (Bool.rec (motive:= fun _ => Bool)
          (orB (bOuter cell m60 gd0 true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 gd0 true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive:= fun _ => Bool) false (bOuter cell m60 gd0 false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell tg0 ngoal m60 gd0: ℕ): ℕ → ℕ → ℕ → Ws → Bool:=
  Nat.rec (motive:= fun _ => ℕ → ℕ → Ws → Bool)
    (fun _ _ ws => isGoalW tg0 ws)
    (fun k ih =>
      Nat.rec (motive:= fun _ => ℕ → ℕ → Ws → Bool)
        (fun _ _ ws => reach1W tg0 ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive:= fun _ => ℕ → ℕ → Ws → Bool)
            (fun _ _ ws => reach2W cell tg0 ngoal ws)
            (fun k2 _ => stepF cell tg0 m60 gd0 (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post: Ws): Ws:= pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60: ℕ) (chkT chkS: Bool) (ls pz: ℕ) (c: Ws): List St:=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls,pz,c⟩] else [])
  else if chkS then (if zz117 m60 c then [⟨ls,pz,c⟩] else [])
  else [⟨ls,pz,c⟩]

theorem zz221 (m60: ℕ) (chkT chkS: Bool) (next: ℕ → ℕ → Ws → Bool) (ls pz: ℕ) (c: Ws) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws):= by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases zz117 m60 c <;> simp

def zz56 (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: Ws)
    (a b: W) (sa sb pmCut: ℕ) (r post: Ws) (isOr: Bool): List St:=
  let tt:= if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:= if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:= if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:= Nat.lor x y
  let pz0:= Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 gd0) gd0 then [] else
  if !zz52 cell tt ws then [] else
  let zlo:= if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi:= if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1:= Nat.xor zlo zhi
  let zs0:= Nat.land zlo zs1
  let nw: W:= ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
  let baseZ:= Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:= Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza gd0) gd0 && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb:= Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb gd0) gd0 && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab:= Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab gd0) gd0
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def zz58 (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: Ws) (a: W) (sa: ℕ) (pre: Ws) :
    Ws → Ws → ℕ → List St
  | [],_,_ => []
  | b :: post,mid,pmCut =>
    let sb:= wsep d b
    let r:= rOfW pre mid post
    zz56 cell m60 gd0 d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    zz56 cell m60 gd0 d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    zz58 cell m60 gd0 d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def zz38 (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: Ws): Ws → Ws → ℕ → List St
  | [],_,_ => []
  | a :: rest,pre,preCut =>
    let sa:= wsep d a
    zz58 cell m60 gd0 d maxNext sz ls pz ws a sa pre rest [] preCut ++
    zz38 cell m60 gd0 d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def zz100 (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: Ws) (a: W) (preCut: ℕ) (r post: Ws): List St:=
  let tt:= Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:= Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 gd0) gd0 then [] else
  if !zz52 cell tt ws then [] else
  let zlo:= Nat.xor m60 a.lo
  let zhi:= Nat.xor m60 a.hi
  let zs0:= Nat.land a.hi a.s1
  let nw: W:= ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
  let baseZ:= Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:= Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza gd0) gd0
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: Ws): Ws → Ws → ℕ → List St
  | [],_,_ => []
  | a :: post,pre,preCut =>
    zz100 cell m60 gd0 d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 gd0 d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 gd0: ℕ) (nk: ℕ) (st0: St): List St:=
  let sz:= lenW st0.ws
  let maxNext:= Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then zz38 cell m60 gd0 false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    zz38 cell m60 gd0 true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 gd0 true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma zz133 {α: Type} (c: Bool) (l: List α) (f: α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):= by
  cases c <;> simp

theorem bOne_eq (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) (a b: W) (sa sb pmCut: ℕ) (pre mid post: Ws) (isOr: Bool) :
    bOne cell m60 gd0 d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (zz56 cell m60 gd0 d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws):= by
  unfold bOne zz56 rOfW
  simp only [st_eq,brec,revK_eq,orB_eq,zz221]
  have hd: ∀ (b1: Bool) (c: Bool),(if b1 = true then c else false) = (b1 && c):= by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) gd0) gd0
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases zz52 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            zz133,hd,Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) gd0) gd0
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases zz52 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            zz133,hd,Bool.and_assoc]

theorem zz317 (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) (a: W) (sa: ℕ) (pre: Ws) :
    ∀ rem mid pmCut,
      bInner cell m60 gd0 d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (zz58 cell m60 gd0 d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:= fun _ => Bool)
        (Bool.rec (motive:= fun _ => Bool) (bInner cell m60 gd0 d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 gd0 d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 gd0 d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq,brec,brec,ih,bOne_eq,bOne_eq]
    simp only [zz58,List.any_append]
    cases (zz56 cell m60 gd0 d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (zz56 cell m60 gd0 d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem zz316 (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) :
    ∀ rem pre preCut,
      bOuter cell m60 gd0 d maxNext sz ls pz next ws rem pre preCut =
        (zz38 cell m60 gd0 d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:= fun _ => Bool)
        (bOuter cell m60 gd0 d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 gd0 d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq,brec,ih,zz317]
    simp only [zz38,List.any_append]
    cases (zz58 cell m60 gd0 d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) (a: W) (preCut: ℕ) (pre post: Ws) :
    uOne cell m60 gd0 d maxNext sz ls pz next ws a preCut pre post =
      (zz100 cell m60 gd0 d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws):= by
  unfold uOne zz100
  simp only [st_eq,brec,revK_eq,orB_eq,zz221]
  have hd: ∀ (b1: Bool) (c: Bool),(if b1 = true then c else false) = (b1 && c):= by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) gd0) gd0
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases zz52 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,zz133,hd,Bool.and_assoc]

theorem uAux_eq (cell m60 gd0: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → Ws → Bool)
    (ws: Ws) :
    ∀ rem pre preCut,
      uAux cell m60 gd0 d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 gd0 d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive:= fun _ => Bool)
      (uAux cell m60 gd0 d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 gd0 d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec,ih,uOne_eq]
    simp only [kidsU,List.any_append]
    cases (zz100 cell m60 gd0 d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem zz270 (cell tg0 m60 gd0: ℕ) (nk: ℕ) (next: ℕ → ℕ → Ws → Bool) (st0: St) :
    stepF cell tg0 m60 gd0 nk next st0.ls st0.pz st0.ws =
      (isGoalW tg0 st0.ws || (kidsL cell m60 gd0 nk st0).any (fun s => next s.ls s.pz s.ws)):= by
  unfold stepF kidsL
  simp only [st_eq,orB_eq,brec,zz316,uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem zz236 (cell tg0 ngoal m60 gd0 k: ℕ) (L: List St)
    (h1: L.all (fun s => !isGoalW tg0 s.ws) = true)
    (h2: (L.flatMap (kidsL cell m60 gd0 (k + 2))).all
      (fun s => !noptF cell tg0 ngoal m60 gd0 (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell tg0 ngoal m60 gd0 (k + 3) s.ls s.pz s.ws) = true:= by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell tg0 m60 gd0 (k + 2) (noptF cell tg0 ngoal m60 gd0 (k + 2)) s.ls s.pz s.ws = true
  rw [zz270]
  have hng: isGoalW tg0 s.ws = false:= by simpa using List.all_eq_true.mp h1 s hs
  rw [hng,Bool.false_or,Bool.not_eq_true']
  cases h: (kidsL cell m60 gd0 (k + 2) s).any (fun c => noptF cell tg0 ngoal m60 gd0 (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c,hc,hnc⟩:= List.any_eq_true.mp h
    have hm: c ∈ L.flatMap (kidsL cell m60 gd0 (k + 2)):= List.mem_flatMap.mpr ⟨s,hs,hc⟩
    have:= List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws: Ws): ℕ:=
  List.rec (motive:= fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 gd0 bi0 k: ℕ) (l: Ws): Bool:=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub bi0 (sumC l)) gd0) gd0 &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then zz117 m60 l else true)

end FastEval

section Soundness

def bitLane (x L: ℕ) (P: ℕ → Prop): Prop:=
  x < 64 ^ L ∧ ∀ l < L,laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M: ℕ) (ps0: NPs) (lns: NPs) (w: W): Prop where
  sub: w.tt &&& M = w.tt
  hlo: w.lo = loOf ps0 w.tt
  hhi: w.hi = hiOf ps0 w.tt
  hs1: w.s1 = w.lo ^^^ w.hi
  hs0: w.s0 = w.lo &&& w.s1
  ha: bitLane w.a lns.length (fun l => w.tt &&& (lns.getD l (0,0)).1 = 0)
  hb: bitLane w.b lns.length (fun l => w.tt &&& (lns.getD l (0,0)).1 = (lns.getD l (0,0)).1)
  hc: w.c = w.a ||| w.b

lemma zz29 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) :
    bitLane w.c lns.length (fun l => zz5 (lns.getD l (0,0)).1 w.tt = true):= by
  refine ⟨hw.hc ▸ zz43 hw.ha.1 hw.hb.1,fun l hl => ?_⟩
  rw [hw.hc,zz82]
  have ⟨ha1,haP⟩:= hw.ha.2 l hl
  have ⟨hb1,hbP⟩:= hw.hb.2 l hl
  obtain ⟨h1,h2⟩:= zz239 ha1 hb1
  refine ⟨h1,fun he => (zz21 _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma zz50 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) (r: ℕ) :
    w.s0.testBit r = if h: r < ps0.length then (w.tt.testBit ps0[r].1 && !w.tt.testBit ps0[r].2) else false:= by
  rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,zz19,zz20]
  split_ifs with hr
  · cases w.tt.testBit ps0[r].1 <;> cases w.tt.testBit ps0[r].2 <;> rfl
  · rfl

lemma zz67 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) (r: ℕ) :
    (w.hi &&& w.s1).testBit r = if h: r < ps0.length then (!w.tt.testBit ps0[r].1 && w.tt.testBit ps0[r].2) else false:= by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,zz19,zz20]
  split_ifs with hr
  · cases w.tt.testBit ps0[r].1 <;> cases w.tt.testBit ps0[r].2 <;> rfl
  · rfl

lemma zz54 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (hw: WWF M ps0 lns w) (r: ℕ) :
    w.s1.testBit r = if h: r < ps0.length then (w.tt.testBit ps0[r].1 != w.tt.testBit ps0[r].2) else false:= by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,zz19,zz20]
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
    WWF M ps0 lns ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩:= by
  refine ⟨?_, ?_, ?_,rfl,rfl, ?_, ?_,rfl⟩
  · rw [zz14,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,zz323]
  · rw [ha.hhi,hb.hhi,zz330]
  · refine ⟨zz43 ha.ha.1 hb.ha.1,fun l hl => ?_⟩
    rw [zz82]
    have ⟨u1,uP⟩:= ha.ha.2 l hl; have ⟨v1,vP⟩:= hb.ha.2 l hl
    obtain ⟨h1,h2⟩:= zz239 u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [zz14]
    rcases h2 he with h | h
    · rw [uP h,Nat.zero_and]
    · rw [vP h,Nat.and_zero]
  · refine ⟨zz32 ha.hb.1,fun l hl => ?_⟩
    rw [zz42]
    have ⟨u1,uP⟩:= ha.hb.2 l hl; have ⟨v1,vP⟩:= hb.hb.2 l hl
    obtain ⟨h1,h2⟩:= zz207 u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [zz14,uP (h2 he).1,vP (h2 he).2,Nat.and_self]

lemma WWF_or {M: ℕ} {ps0: NPs} {lns: NPs} {a b: W}
    (ha: WWF M ps0 lns a) (hb: WWF M ps0 lns b) :
    let tt:= a.tt ||| b.tt
    let lo:= a.lo ||| b.lo
    let hi:= a.hi ||| b.hi
    let s1:= lo ^^^ hi
    let s0:= lo &&& s1
    let xa:= a.a &&& b.a
    let xb:= a.b ||| b.b
    WWF M ps0 lns ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩:= by
  refine ⟨?_, ?_, ?_,rfl,rfl, ?_, ?_,rfl⟩
  · rw [zz23,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,loOf_or]
  · rw [ha.hhi,hb.hhi,hiOf_or]
  · refine ⟨zz32 ha.ha.1,fun l hl => ?_⟩
    rw [zz42]
    have ⟨u1,uP⟩:= ha.ha.2 l hl; have ⟨v1,vP⟩:= hb.ha.2 l hl
    obtain ⟨h1,h2⟩:= zz207 u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [zz23,uP (h2 he).1,vP (h2 he).2]; rfl
  · refine ⟨zz43 ha.hb.1 hb.hb.1,fun l hl => ?_⟩
    rw [zz82]
    have ⟨u1,uP⟩:= ha.hb.2 l hl; have ⟨v1,vP⟩:= hb.hb.2 l hl
    obtain ⟨h1,h2⟩:= zz239 u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [zz23]
    rcases h2 he with h | h
    · rw [uP h,Nat.or_comm,zz41 (by rw [Nat.and_assoc,Nat.and_self])]
    · rw [vP h,zz41 (by rw [Nat.and_assoc,Nat.and_self])]

lemma WWF_not {M: ℕ} {ps0: NPs} {lns: NPs} {a: W}
    (hM_p: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub: ∀ p ∈ lns,p.1 &&& M = p.1)
    (ha: WWF M ps0 lns a) :
    let m60:= 2 ^ ps0.length - 1
    let lo:= m60 ^^^ a.lo
    let hi:= m60 ^^^ a.hi
    WWF M ps0 lns ⟨M ^^^ a.tt,lo,hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩:= by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub:= congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo,zz322 (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi,zz329 (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ ps0.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1,ha.hlo,ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,zz19,zz20]
    by_cases hr: r < ps0.length
    · simp only [hr, ↓reduceDIte,decide_true]
      cases a.tt.testBit ps0[r].1 <;> cases a.tt.testBit ps0[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1,fun l hl => ?_⟩
    obtain ⟨h1,hP⟩:= ha.hb.2 l hl
    refine ⟨h1,fun he => ?_⟩
    have hmem: lns.getD l (0,0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [zz68 (hL_sub _ hmem),hP he,Nat.xor_self]
  · refine ⟨ha.ha.1,fun l hl => ?_⟩
    obtain ⟨h1,hP⟩:= ha.ha.2 l hl
    refine ⟨h1,fun he => ?_⟩
    have hmem: lns.getD l (0,0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [zz68 (hL_sub _ hmem),hP he,Nat.xor_zero]
  · rw [ha.hc,Nat.or_comm]

lemma zz155 {M: ℕ} {ps0: NPs} {lns: NPs} {a b: W}
    (ha: WWF M ps0 lns a) (hb: WWF M ps0 lns b) (isOr: Bool) :
    ∀ l < lns.length,
      let za:= if isOr then a.a &&& b.a else a.a ||| b.a
      let zb:= if isOr then a.b ||| b.b else a.b &&& b.b
      let zc:= za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l:= by
  intro l hl
  have h1:= (ha.ha.2 l hl).1; have h2:= (ha.hb.2 l hl).1
  have h3:= (hb.ha.2 l hl).1; have h4:= (hb.hb.2 l hl).1
  rw [ha.hc,hb.hc]
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,zz42,zz82]
  · exact zz182 h1 h2 h3 h4
  · exact zz206 h1 h2 h3 h4

lemma zz158 (M p q a b z: ℕ) (hz: z ∈ bopM M a b)
    (hd: z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma zz183 (M p q: ℕ) (hp: M.testBit p = true) (hq: M.testBit q = true)
    (a z: ℕ) (hz: z ∈ uopM M a) (hd: z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q:= by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  revert hd; simp only [Nat.testBit_xor,hp,hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma zz66 (M p q a b z: ℕ) (hz: z ∈ bopM M a b)
    (hd: z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false):= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma zz314 (M p q a b z: ℕ) (hz: z ∈ bopM M a b)
    (hd: z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true):= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma zz35 {M tg0: ℕ} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    {zs: Ns} {ws: Ws} (hwf: ∀ w ∈ ws,WWF M ps0 lns w)
    (h: zz9 (bopM M) (uopM M) tg0 zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ ps0.length - 1:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [zz97,Nat.testBit_two_pow_sub_one]
  by_cases hr: r < ps0.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr:= hp _ (List.getElem_mem hr)
    have hgd: tg0.testBit ps0[r].1 ≠ tg0.testBit ps0[r].2:= by simp [hpr.2.1,hpr.2.2.2]
    obtain ⟨t,ht,hd⟩:= zz129 (fun w => w.testBit ps0[r].1 ≠ w.testBit ps0[r].2)
      hgd (zz158 M ps0[r].1 ps0[r].2) (zz183 M ps0[r].1 ps0[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw, ?_⟩
    change w.s1.testBit r = true
    rw [zz54 (hwf w hw)]; simp [hr,hd]
  · simp only [hr,decide_false]
    cases h1: ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩:= List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [zz54 (hwf w hw)] at hwr; simp [hr] at hwr

lemma zz49 {M tg0: ℕ} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    {k: ℕ} {zs: Ns} {ws: Ws} (hnd: (ws.map W.tt).Nodup)
    (hwf: ∀ w ∈ ws,WWF M ps0 lns w)
    (h: zz9 (bopM M) (uopM M) tg0 zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k) (hc: ws.length = k + 1) :
    ncuts false ws = 2 ^ ps0.length - 1:= by
  have hcard_le:= zz24 h
  rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
  have hzeq: zs.length = k:= by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [zz97,Nat.testBit_two_pow_sub_one]
  by_cases hr: r < ps0.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr:= hp _ (List.getElem_mem hr)
    have hgd: tg0.testBit ps0[r].1 = true ∧ tg0.testBit ps0[r].2 = false:= ⟨hpr.2.1,hpr.2.2.2⟩
    obtain ⟨t,ht,hd⟩:= zz81 (fun w => w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false)
      hgd (zz66 M ps0[r].1 ps0[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw, ?_⟩
    change w.s0.testBit r = true
    rw [zz50 (hwf w hw)]; simp [hr,hd.1,hd.2]
  · simp only [hr,decide_false]
    cases h1: ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩:= List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [zz50 (hwf w hw)] at hwr; simp [hr] at hwr

theorem zz106 {M tg0: ℕ} {ps0: NPs}
    (hp: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false) :
    ∀ (zs: Ns) (s: Nf),zz9 (bopM M) (uopM M) tg0 zs s → s.card = zs.length →
    ∃ R S: Nf,R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr: r < ps0.length),
        (∃ w ∈ R,w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false) ∨
        (∃ w ∈ S,w.testBit ps0[r].1 = false ∧ w.testBit ps0[r].2 = true):= by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {tg0} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:= zz24 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs': s = insert a (insert b rest):= by rw [hs]; ext x; simp
      by_cases hreuse: a ∈ rest ∨ b ∈ rest
      · have hrc: rest.card ≥ zs.length:= by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
            have:= Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have:= Finset.card_insert_le a rest; omega
        have ht_eq: (insert z rest).card = zs.length + 1:= by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr => ?_⟩
        have hpr:= hp _ (List.getElem_mem hr)
        obtain ⟨w,hw,hd⟩:= zz81 (fun w => w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false)
          ⟨hpr.2.1,hpr.2.2.2⟩ (zz66 M ps0[r].1 ps0[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases zz66 M ps0[r].1 ps0[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
          · exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
        · exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
      · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩:= hreuse
        have hsc: s.card = rest.card + 2:= by
          rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
        have ht_eq: (insert z rest).card = zs.length:= by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R',S',hR',hS',hdisj,hcov⟩:= ih (insert z rest) htl ht_eq
        have hsubR: R'.erase z ⊆ rest:= fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS: S'.erase z ⊆ rest:= fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR: z ∈ R'
        · have hzS: z ∉ S':= Finset.disjoint_left.mp hdisj hzR
          have hSrest: S' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)),S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_,fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            · by_cases hwz: w = z
              · subst hwz
                rcases zz66 M ps0[r].1 ps0[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a,by simp,h1⟩
                · exact Or.inl ⟨b,by simp,h2⟩
              · exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
            · exact Or.inr ⟨w,hw,hwA⟩
        · by_cases hzS: z ∈ S'
          · have hRrest: R' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R',insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_,fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
              · exact Or.inl ⟨w,hw,hw0⟩
              · by_cases hwz: w = z
                · subst hwz
                  rcases zz314 M ps0[r].1 ps0[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a,by simp,h1⟩
                  · exact Or.inr ⟨b,by simp,h2⟩
                · exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
          · have hRrest: R' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest: S' ⊆ rest:= fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R',S',hRrest.trans (fun u hu => hs' ▸ by simp [hu]),hSrest.trans (fun u hu => hs' ▸ by simp [hu]),hdisj,hcov⟩
    · have hs': s = insert a rest:= by rw [hs]; ext x; simp
      have ha_nr: a ∉ rest:= by
        intro hm; rw [hs',Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc: s.card = rest.card + 1:= by rw [hs',Finset.card_insert_of_notMem ha_nr]
      have ht_eq: (insert z rest).card = zs.length + 1:= by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq: z = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a},fun u hu => hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr,fun r hr => ?_⟩
      have hpr:= hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:= zz81 (fun w => w.testBit ps0[r].1 = true ∧ w.testBit ps0[r].2 = false)
        ⟨hpr.2.1,hpr.2.2.2⟩ (zz66 M ps0[r].1 ps0[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a,Finset.mem_singleton_self _, ?_⟩
        rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
        cases ha1: a.testBit ps0[r].1 <;> cases ha2: a.testBit ps0[r].2 <;> simp_all
      · exact Or.inl ⟨w,hw',hd⟩

lemma zz111 {M: ℕ} {ps0: NPs} {lns: NPs}
    (rest: Ws) (hwf: ∀ w ∈ rest,WWF M ps0 lns w)
    (R S: Nf) (r0 sA: ℕ)
    (hR: R ⊆ (rest.map W.tt).toFinset) (hS: S ⊆ (rest.map W.tt).toFinset)
    (hcov: ∀ r (hr: r < ps0.length),r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R,u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
      (∃ u ∈ S,u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true))
    (hhi: ∀ r,ps0.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ ps0.length - 1) = true:= by
  rw [Nat.beq_eq,lor_eq,lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,Nat.testBit_lor,zz97,Nat.testBit_two_pow_sub_one]
  by_cases hr: r < ps0.length
  · simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w,hw, ?_⟩
      change w.s1.testBit r = true; rw [zz54 (hwf w hw)]; simp [hr,hu1,hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w,hw, ?_⟩
      change w.s1.testBit r = true; rw [zz54 (hwf w hw)]; simp [hr,hu1,hu2]
  · simp only [hr,decide_false]
    have ⟨h1,h2⟩:= hhi r (Nat.le_of_not_lt hr)
    have h3: rest.any (fun w => (wsep true w).testBit r) = false:= by
      cases hq: rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w,hw,hwr⟩:= List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [zz54 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1,h2,h3]

lemma zz135 {M: ℕ} {ps0: NPs} {lns: NPs} :
    ∀ (ws: Ws),(ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M ps0 lns w) →
    ∀ (R S: Nf) (r0 sA: ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr: r < ps0.length),r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R,u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
        (∃ u ∈ S,u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true)) →
      (∀ r,ps0.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      zz78 (2 ^ ps0.length - 1) ws r0 sA = true:= by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0: R = ∅:= Finset.subset_empty.mp (by simpa using hR)
    have hS0: S = ∅:= Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ ps0.length - 1) = true
    rw [Nat.beq_eq,lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
    by_cases hr: r < ps0.length
    · simp only [hr,decide_true,Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr,decide_false]
      have ⟨h1,h2⟩:= hhi r (Nat.le_of_not_lt hr); simp [h1,h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd': w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup:= List.nodup_cons.mp hnd
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest,WWF M ps0 lns x:= fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (zz78 (2 ^ ps0.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ps0.length - 1)))
          (Bool.rec false (zz78 (2 ^ ps0.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ps0.length - 1))))
          (Bool.rec false (zz78 (2 ^ ps0.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ps0.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (zz78 (2 ^ ps0.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ps0.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ ps0.length - 1))))) r0 sA = true
    simp only [stT_eq,st_eq,brec]
    by_cases hdone: Nat.beq (Nat.lor r0 sA) (2 ^ ps0.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone,Bool.false_eq_true, ↓reduceIte]
      have hsub_er: ∀ (A: Nf),A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset:= by
        intro A hA u hu
        have hu':= Finset.mem_erase.mp hu
        have hm:= List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1: ∀ r,ps0.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false:= by
        intro r hr; have ⟨h1,h2⟩:= hhi r hr
        have hlt: ¬ r < ps0.length:= by omega
        rw [lor_eq,Nat.testBit_lor,zz50 hwf_w]; simp [h1,h2,hlt]
      have hhi_s1: ∀ r,ps0.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false:= by
        intro r hr; have ⟨h1,h2⟩:= hhi r hr
        have hlt: ¬ r < ps0.length:= by omega
        rw [lor_eq,Nat.testBit_lor,land_eq,zz67 hwf_w]; simp [h1,h2,hlt]
      have hcov_R: w.tt ∉ S → ∀ r (hr: r < ps0.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt,u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
          (∃ u ∈ S,u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
        · right; left; exact h2
        · by_cases huw: u = w.tt
          · subst huw; left; rw [lor_eq,Nat.testBit_lor,zz50 hwf_w]; simp [hr,hu1,hu2]
          · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        · right; right; right; exact ⟨u,hu,hu1,hu2⟩
      have hcov_S: w.tt ∉ R → ∀ r (hr: r < ps0.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R,u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt,u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
        · right; right; left; exact ⟨u,hu,hu1,hu2⟩
        · by_cases huw: u = w.tt
          · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,zz67 hwf_w]; simp [hr,hu1,hu2]
          · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      by_cases hr1: Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r: Nat.lor r0 w.s0 = r0:= Nat.beq_eq.mp hr1
        have hcov': ∀ r (hr: r < ps0.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt,u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt,u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
          · by_cases huw: u = w.tt
            · subst huw; left; rw [← heq_r,lor_eq,Nat.testBit_lor,zz50 hwf_w]; simp [hr,hu1,hu2]
            · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          · by_cases huw: u = w.tt
            · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,zz67 hwf_w]; simp [hr,hu1,hu2]
            · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:= zz111 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1,Bool.false_eq_true, ↓reduceIte]
        by_cases hs1: Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s: Nat.lor sA (Nat.land w.hi w.s1) = sA:= Nat.beq_eq.mp hs1
          have hcov': ∀ r (hr: r < ps0.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt,u.testBit ps0[r].1 = true ∧ u.testBit ps0[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt,u.testBit ps0[r].1 = false ∧ u.testBit ps0[r].2 = true):= by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
            · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
            · right; left; exact h2
            · by_cases huw: u = w.tt
              · subst huw; left; rw [lor_eq,Nat.testBit_lor,zz50 hwf_w]; simp [hr,hu1,hu2]
              · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
            · by_cases huw: u = w.tt
              · subst huw; right; left; rw [← heq_s,lor_eq,Nat.testBit_lor,land_eq,zz67 hwf_w]; simp [hr,hu1,hu2]
              · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          have hsuf:= zz111 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1,Bool.false_eq_true, ↓reduceIte,orB_eq,Bool.or_eq_true]
          by_cases hwS: w.tt ∈ S
          · right
            have hwR: w.tt ∉ R:= Finset.disjoint_right.mp hdisj hwS
            have hRrest: R ⊆ (rest.map W.tt).toFinset:= fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf:= zz111 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest: S ⊆ (rest.map W.tt).toFinset:= fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf:= zz111 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma zz72 {M tg0: ℕ} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    {k: ℕ} {zs: Ns} {ws: Ws} (hnd: (ws.map W.tt).Nodup)
    (hwf: ∀ w ∈ ws,WWF M ps0 lns w)
    (h: zz9 (bopM M) (uopM M) tg0 zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k) (hc: ws.length = k) :
    zz117 (2 ^ ps0.length - 1) ws = true:= by
  unfold zz117; rw [brec]
  by_cases h0: Nat.beq (ncuts false ws) (2 ^ ps0.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0,Bool.false_eq_true, ↓reduceIte]
    have hcard_le:= zz24 h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
    by_cases htight: zs.length + 1 = k
    · exfalso
      have hcut0:= zz49 hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq: zs.length = k:= by omega
      obtain ⟨R,S,hR,hS,hdisj,hcov⟩:=
        zz106 hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
      exact zz135 ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp,by simp⟩)

lemma zz104 {M tg0: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup)
    (h: zz9 (bopM M) (uopM M) tg0 zs (ws.map W.tt).toFinset) (hle: zs.length ≤ 1) :
    reach1W tg0 (M ^^^ tg0) ws = true:= by
  cases zs with
  | nil =>
    obtain ⟨a,rfl,ha⟩:= zz51 hnd h
    simp [reach1W,orB_eq,ha]
  | cons z zs =>
    have hz0: zs = []:= List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    change insert z rest = {tg0} at htl
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0: rest = ∅:= by
      have hc:= congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg: z = tg0:= Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs': (ws.map W.tt).toFinset = {a,b}:= by simpa using hs
      have hlen: ws.length = 2:= by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
      match ws,hlen,hs' with
      | [x,y],_,hs' =>
        have hxy_fs: ({x.tt,y.tt}: Nf) = {a,b}:= by simpa using hs'
        have hxy: (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):= by
          have hx: x.tt ∈ ({a,b}: Nf):= hxy_fs ▸ by simp
          have hy: y.tt ∈ ({a,b}: Nf):= hxy_fs ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
          have hne: x.tt ≠ y.tt:= by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W,orB_eq,h1,h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq]; left; rw [h1,h2,Nat.and_comm, ← he]
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,lor_eq]; right; rw [h1,h2,Nat.or_comm, ← he]
    · have hs': (ws.map W.tt).toFinset = {a}:= by simpa using hs
      obtain ⟨x,rfl,hx⟩:= zz51 hnd hs'
      simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
      have hae: a = M ^^^ z:= by
        have:= congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W,orB_eq,hx,hae]

lemma zz178 {M tg0: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup) (hsub: ∀ w ∈ ws,w.tt &&& M = w.tt) (ht0: tg0 ≠ 0) (ht1: tg0 ≠ M)
    (h: zz9 (bopM M) (uopM M) tg0 zs (ws.map W.tt).toFinset) (hle: zs.length ≤ 2) :
    reach2W M tg0 (M ^^^ tg0) ws = true:= by
  have hcomp_and_or: ∀ a: ℕ,a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M:= by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:= congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:= congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1: zs.length ≤ 1
  · have hr1:= zz104 hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W,reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq] at hr1
          simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2: zs.length = 2:= by omega
    have hcard_ws:= zz24 h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
    match zs,hlen2 with
    | [z1,z2],_ =>
      rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨s2,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
      change insert z2 rest2 = {tg0} at htl
      have hzr2: z2 ∉ rest2:= fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20: rest2 = ∅:= by
        have hc:= congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g: z2 = tg0:= Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1': insert z1 rest1 = A2:= by simpa using hs1
      have hzr1: z1 ∉ rest1:= fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne: ws ≠ []:= by
        intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
        rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp): a ∈ (∅: Nf)) (Finset.notMem_empty a)
      match ws,hcard_ws,hws_ne with
      | [x],_,_ =>
        have hxfs: ({x.tt}: Nf) = A1 ∪ rest1:= by simpa using hs0
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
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
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · exfalso
            have hsub2: ({u,v}: Nf) ⊆ {z1,a}:= hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu: u = z1 ∨ u = a:= by simpa using hsub2 (by simp)
            have hv: v = z1 ∨ v = a:= by simpa using hsub2 (by simp)
            have huv_pair: (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):= by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have hza:= hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
            have hxt: x.tt = tg0:= by rw [hz2_eq,hz1_eq, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
            simp [reach2W,orB_eq,hxt]
      | [x,y],_,_ =>
        have hndxy: x.tt ≠ y.tt:= by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs: ({x.tt,y.tt}: Nf) = A1 ∪ rest1:= by simpa using hs0
        simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq,xor_eq]
        have hmem_xy: ∀ u,u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:= fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
        · have hab_xy: (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):= by
            have ha:= hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb:= hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
          have hz1_op: z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:= by
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h,Nat.and_comm]
              · right; rw [h,Nat.or_comm]
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv: z1 = u ∨ z1 = v:= by
              have: z1 ∈ ({u,v}: Nf):= hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother: ∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):= by
              rcases hz1_uv with rfl | rfl
              · have hv: v ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: v ∈ ({z1,v}: Nf)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu: u ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: u ∈ ({u,z1}: Nf)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩:= hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz: tg0 = z1 &&& w ∨ tg0 = z1 ||| w:= by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            have habsorb: ∀ p q: ℕ,(p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:= fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land,Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h,(habsorb x.tt y.tt).1]
            · left; rw [h,(habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
            · right; left; rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
            · left; rw [h,(habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h,(habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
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
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv: z1 = u ∨ z1 = v:= by
              have: z1 ∈ ({u,v}: Nf):= hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother: ∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):= by
              rcases hz1_uv with rfl | rfl
              · have hv: v ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: v ∈ ({z1,v}: Nf)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu: u ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: u ∈ ({u,z1}: Nf)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩:= hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz: tg0 = z1 &&& w ∨ tg0 = z1 ||| w:= by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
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
            have hat: a = tg0:= by rw [hz2_eq,hz1_eq, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x,y,w],_,_ =>
        have hnd3: x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:= by
          have h1:= List.nodup_cons.mp hnd
          have h2:= List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]),fun he => h1.1 (by simp [he]),fun he => h2.1 (by simp [he])⟩
        have h3fs: ({x.tt,y.tt,w.tt}: Nf) = A1 ∪ rest1:= by simpa using hs0
        have hcard3: (A1 ∪ rest1).card = 3:= by
          rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
        · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
          · have hrcard: rest1.card = 1:= by
              have hc2: (insert z1 rest1).card = 2:= by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c,hc_eq⟩:= Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair: (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):= by
              have h1: u ∈ ({z1,c}: Nf):= hs1' ▸ by simp
              have h2: v ∈ ({z1,c}: Nf):= hs1' ▸ by simp
              simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have habc: ({a,b,c}: Nf) = {x.tt,y.tt,w.tt}:= by
              rw [h3fs]; ext q; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
            have ha_nc: a ≠ c:= by
              intro he; subst he
              have: ({a,b}: Nf) ∪ {a} = {a,b}:= by ext q; simp
              rw [this] at hcard3; have:= Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc: b ≠ c:= by
              intro he; subst he
              have: ({a,b}: Nf) ∪ {b} = {a,b}:= by ext q; simp
              rw [this] at hcard3; have:= Finset.card_insert_le a {b}; simp at this; omega
            have hperm3: (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):= by
              have ha: a ∈ ({x.tt,y.tt,w.tt}: Nf):= habc ▸ by simp
              have hb: b ∈ ({x.tt,y.tt,w.tt}: Nf):= habc ▸ by simp
              have hc': c ∈ ({x.tt,y.tt,w.tt}: Nf):= habc ▸ by simp
              simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
                | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
            have htz: tg0 = z1 &&& c ∨ tg0 = z1 ||| c:= by
              rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq]
            have hl3: ∀ p q r: ℕ,(p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:= fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land,Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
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
            have hc1: (insert z1 rest1).card = 1:= by rw [hs1',Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0: rest1.card = 0:= by omega
            have hu:= Finset.card_union_le ({a,b}: Nf) rest1
            have h2:= Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard: rest1.card ≤ 1:= by
            rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
            · have hc2: (insert z1 rest1).card = 2:= by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1: (insert z1 rest1).card = 1:= by rw [hs1',Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu:= Finset.card_union_le ({a}: Nf) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _,hc,_ => simp only [List.length_cons] at hc; omega

def zz7 (ws: Ws) (l: ℕ): ℕ:= (ws.map fun w => laneVal w.c l).sum

lemma zz138 {M: ℕ} {ps0: NPs} {lns: NPs}
    {ws: Ws} (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws,WWF M ps0 lns w)
    {l: ℕ} (hl: l < lns.length) :
    zz7 ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => zz5 (lns.getD l (0,0)).1 t = true)).card:= by
  induction ws with
  | nil => simp [zz7]
  | cons w rest ih =>
    have hnd':= List.nodup_cons.mp hnd
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest,WWF M ps0 lns x:= fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht:= ih hnd'.2 hwf_r
    have ⟨hc1,hcP⟩:= (zz29 hwf_w).2 l hl
    simp only [zz7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
    have hnm: w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => zz5 (lns.getD l (0,0)).1 t = true):=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf: zz5 (lns.getD l (0,0)).1 w.tt = true
    · simp only [hf, ↓reduceIte,Finset.card_insert_of_notMem hnm]; unfold zz7 at iht; omega
    · have hc0: laneVal w.c l = 0:= by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf,hc0,Nat.zero_add]; exact iht

def LaneInv (avM_fn: ℕ → Nf) (lns: NPs) (k pz: ℕ) (ws: Ws): Prop:=
  pz < 64 ^ lns.length ∧
  ∀ l < lns.length,
    let M_l:= (lns.getD l (0,0)).1
    let lb_l:= (lns.getD l (0,0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u: ℕ, ∃ av: Nf,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws,zz12 M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + zz7 ws l = 32 + u + k

lemma zz62 {M tg0: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (lOk0: ∀ p ∈ lns,p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tg0 &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws,WWF M ps0 lns w)
    (hinv: LaneInv avM_fn lns k pz ws)
    (htr: zz9 (bopM M) (uopM M) tg0 zs (ws.map W.tt).toFinset) (hle: zs.length ≤ k) :
    pz &&& zz8 lns.length = zz8 lns.length:= by
  rw [zz30 lns.length pz hinv.1]
  intro l hl
  have hmem: lns.getD l (0,0) ∈ lns:= by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:= lOk0 _ hmem
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:= hinv.2 l hl
  have hav_fs: ∀ t ∈ (ws.map W.tt).toFinset,zz12 (lns.getD l (0,0)).1 av (t &&& (lns.getD l (0,0)).1):= by
    intro t ht; obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m,hm_le,hb_m⟩:= zz70 hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all:= zz141 hr_av hb_m
  have hge_lb: (lns.getD l (0,0)).2 ≤ u + m:= by
    by_contra hlt
    exact hno (zz170 hb_all (by omega))
  have hfc:= zz138 hnd hwf hl
  omega

lemma zz146 {cell m60 gd0: ℕ} {d: Bool} {maxNext sz ls pz: ℕ} {ws pre: Ws} {a b: W} :
    ∀ (l1 acc: Ws) (accCut: ℕ) (post: Ws) (c: St),
      (c ∈ zz56 cell m60 gd0 d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ zz56 cell m60 gd0 d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ zz58 cell m60 gd0 d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:= by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append,zz58,List.mem_append,List.reverse_nil,zz80,lor_eq,Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append,zz58,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons,List.append_assoc,zz37,lor_eq,Nat.or_assoc] using hc

lemma zz145 {cell m60 gd0: ℕ} {d: Bool} {maxNext sz ls pz: ℕ} {ws: Ws} {a b: W} :
    ∀ (l0 acc: Ws) (accCut: ℕ) (l1 post: Ws) (c: St),
      (c ∈ zz56 cell m60 gd0 d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ zz56 cell m60 gd0 d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ zz38 cell m60 gd0 d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:= by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append,zz38,List.mem_append,List.reverse_nil,zz80,lor_eq,Nat.or_zero] at hc ⊢
    left; exact zz146 l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append,zz38,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons,List.append_assoc,zz37,lor_eq,Nat.or_assoc] using hc

lemma zz232 {cell m60 gd0: ℕ} {d: Bool} {maxNext sz ls pz: ℕ} {ws: Ws} {a: W} :
    ∀ (l0 acc: Ws) (accCut: ℕ) (post: Ws) (c: St),
      c ∈ zz100 cell m60 gd0 d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 gd0 d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut:= by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append,kidsU,List.mem_append,List.reverse_nil,zz80,lor_eq,Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append,kidsU,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons,List.append_assoc,zz37,lor_eq,Nat.or_assoc] using hc

lemma zz137 {l1 l2: Ws} (hp: l1.Perm l2) (l: ℕ): zz7 l1 l = zz7 l2 l:=
  (hp.map _).sum_eq

lemma zz132 {M: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    {k pz: ℕ} {ws r: Ws} {a b nw: W} (isOr: Bool)
    (hwf_a: WWF M ps0 lns a) (hwf_b: WWF M ps0 lns b)
    (hnw_tt: nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c: nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop: nw.tt ∈ bopM M a.tt b.tt)
    (hperm: ws.Perm (a :: b :: r))
    (hinv: LaneInv avM_fn lns (k + 1) pz ws)
    (hge32: ∀ l < lns.length,32 ≤ laneVal pz l)
    (keepA keepB: Bool) :
    let pz0:= (pz + (a.c &&& b.c)) - nw.c
    let pz':= match keepA,keepB with
      | false,false => pz0
      | true,false => pz0 - a.c
      | false,true => pz0 - b.c
      | true,true => (pz0 - a.c) - b.c
    let cws:= match keepA,keepB with
      | false,false => nw :: r
      | true,false => nw :: a :: r
      | false,true => nw :: b :: r
      | true,true => nw :: a :: b :: r
    LaneInv avM_fn lns k pz' cws ∧
    (pz0 < 64 ^ lns.length ∧ ∀ l < lns.length,laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l):= by
  have hac_bl:= zz29 hwf_a
  have hbc_bl:= zz29 hwf_b
  have habc_lt: a.c &&& b.c < 64 ^ lns.length:= zz32 hac_bl.1
  have hzc_lt: nw.c < 64 ^ lns.length:= by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
    · exact zz43 (zz43 hwf_a.ha.1 hwf_b.ha.1) (zz32 hwf_a.hb.1)
    · exact zz43 (zz32 hwf_a.ha.1) (zz43 hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1: ∀ l < lns.length,laneVal nw.c l ≤ 1:= by
    intro l hl; rw [hnw_c]
    have h1:= (hwf_a.ha.2 l hl).1; have h2:= (hwf_a.hb.2 l hl).1
    have h3:= (hwf_b.ha.2 l hl).1; have h4:= (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,zz42,zz82]
    · exact zz240 h1 h2 h3 h4
    · exact zz259 h1 h2 h3 h4
  have habc_le1: ∀ l < lns.length,laneVal (a.c &&& b.c) l ≤ 1:= by
    intro l hl; rw [zz42]
    have h1:= (hac_bl.2 l hl).1; have h2:= (hbc_bl.2 l hl).1
    exact (zz207 h1 h2).1
  have hadd:= zz86 lns.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have:= (hinv.2 l hl).1; have:= habc_le1 l hl; omega)
  have hsub0:= zz6 lns.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have:= hge32 l hl; have:= hzc_le1 l hl; omega)
  have hcl:= zz155 hwf_a hwf_b isOr
  have hpz0_props: ∀ l < lns.length,laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l:= by
    intro l hl
    rw [hsub0.2 l hl,hadd.2 l hl]
    have h62:= (hinv.2 l hl).1
    have h32:= hge32 l hl
    have hcz:= hzc_le1 l hl
    have hle_cz: laneVal (a.c &&& b.c) l ≤ laneVal nw.c l:= by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane: ∀ l (hl: l < lns.length),
      let M_l:= (lns.getD l (0,0)).1
      let lb_l:= (lns.getD l (0,0)).2
      ∃ u': ℕ, ∃ av': Nf,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r),zz12 M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + zz7 (nw :: r) l = 32 + u' + k:= by
    intro l hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:= hinv.2 l hl
    have ha_in: a ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hb_in: b ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hr_in: ∀ x ∈ r,x ∈ ws:= fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws: zz7 ws l = laneVal a.c l + laneVal b.c l + zz7 r l:= by
      rw [zz137 hperm l]; simp only [zz7,List.map_cons,List.sum_cons]; omega
    have hsum_nwr: zz7 (nw :: r) l = laneVal nw.c l + zz7 r l:= by
      simp only [zz7,List.map_cons,List.sum_cons]
    have ⟨_,_,hpz0_eq⟩:= hpz0_props l hl
    have hca1:= (hac_bl.2 l hl).1; have hcb1:= (hbc_bl.2 l hl).1
    by_cases hboth0: laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases zz91 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      · refine ⟨u + 1,av,zz92 hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0: laneVal (a.c &&& b.c) l = 0:= by rw [zz42,hboth0.1,hboth0.2]; rfl
          omega
      · refine ⟨u + 1,insert (nw.tt &&& (lns.getD l (0,0)).1) av,zz103 hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0: laneVal (a.c &&& b.c) l = 0:= by rw [zz42,hboth0.1,hboth0.2]; rfl
          omega
    · have hone: laneVal a.c l = 1 ∨ laneVal b.c l = 1:= by omega
      have hz_in: zz12 (lns.getD l (0,0)).1 av (nw.tt &&& (lns.getD l (0,0)).1):= by
        rcases hone with hca | hcb
        · rcases (zz21 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [zz14,h0]; left; simp
            · rw [zz23,h0,Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [zz14,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hav_ws b hb_in
            · rw [zz23,h1,Nat.or_comm,zz41 (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
        · rcases (zz21 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [zz14,h0]; left; simp
            · rw [zz23,h0,Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [zz14,h1,Nat.and_assoc,Nat.and_self]; exact hav_ws a ha_in
            · rw [zz23,h1,zz41 (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
      refine ⟨u,av,hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel:= (zz241 hca1 hcb1).2 hone
        rw [zz42] at hpz0_eq
        omega
  refine ⟨?_,hsub0.1,fun l hl => ⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsb:= zz6 lns.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have:= (hpz0_props l hl).2.1; have:= (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1; have hcb:= (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc: zz7 (nw :: b :: r) l = laneVal b.c l + zz7 (nw :: r) l:= by
      simp only [zz7,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:= zz6 lns.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1; have hca:= (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc: zz7 (nw :: a :: r) l = laneVal a.c l + zz7 (nw :: r) l:= by
      simp only [zz7,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:= zz6 lns.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; omega)
    have hsab:= zz6 lns.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; have:= (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1
    have hca:= (hac_bl.2 l hl).1; have hcb:= (hbc_bl.2 l hl).1
    rw [hsab.2 l hl,hsa.2 l hl]
    refine ⟨by omega,u',av',hr',hav', ?_⟩
    have hsc: zz7 (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + zz7 (nw :: r) l:= by
      simp only [zz7,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma zz149 {M: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (hL_sub: ∀ p ∈ lns,p.1 &&& M = p.1)
    {k pz: ℕ} {ws r: Ws} {a nw: W}
    (hwf_a: WWF M ps0 lns a)
    (hnw_tt: nw.tt = M ^^^ a.tt) (hnw_c: nw.c = a.c)
    (hz_uop: nw.tt ∈ uopM M a.tt)
    (hperm: ws.Perm (a :: r))
    (hinv: LaneInv avM_fn lns (k + 1) pz ws)
    (hge32: ∀ l < lns.length,32 ≤ laneVal pz l)
    (keepA: Bool) :
    let pz0:= pz - a.c
    let pz':= if keepA then pz0 - a.c else pz0
    let cws:= if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lns k pz' cws ∧
    (pz0 < 64 ^ lns.length ∧ ∀ l < lns.length,laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l):= by
  have hac_bl:= zz29 hwf_a
  have hsub0:= zz6 lns.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have:= hge32 l hl; have:= (hac_bl.2 l hl).1; omega)
  have hstep_lane: ∀ l (hl: l < lns.length),
      let M_l:= (lns.getD l (0,0)).1
      let lb_l:= (lns.getD l (0,0)).2
      ∃ u': ℕ, ∃ av': Nf,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r),zz12 M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + zz7 (nw :: r) l = 32 + u' + k:= by
    intro l hl
    have hmem: lns.getD l (0,0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:= hinv.2 l hl
    have ha_in: a ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hr_in: ∀ x ∈ r,x ∈ ws:= fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws: zz7 ws l = laneVal a.c l + zz7 r l:= by
      rw [zz137 hperm l]; simp only [zz7,List.map_cons,List.sum_cons]
    have hsum_nwr: zz7 (nw :: r) l = laneVal a.c l + zz7 r l:= by
      simp only [zz7,List.map_cons,List.sum_cons,hnw_c]
    have hca1:= (hac_bl.2 l hl).1; have h32:= hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0: laneVal a.c l = 0
    · rcases zz90 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
      · refine ⟨u + 1,av,zz92 hr_av, ?_,by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1,insert (nw.tt &&& (lns.getD l (0,0)).1) av,zz102 hr_av ha' hz', ?_,by omega⟩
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
    · have hca1': laneVal a.c l = 1:= by omega
      have hz_in: zz12 (lns.getD l (0,0)).1 av (nw.tt &&& (lns.getD l (0,0)).1):= by
        rw [hnw_tt,zz68 (hL_sub _ hmem)]
        rcases (zz21 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0,Nat.xor_zero]
        · left; rw [h1,Nat.xor_self]
      refine ⟨u,av,hr_av, ?_,by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_,hsub0.1,fun l hl => ⟨by rw [hsub0.2 l hl]; have:= (hinv.2 l hl).1; omega,hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
  · refine ⟨hsub0.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have:= (hinv.2 l hl).1; omega,u',av',hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsa:= zz6 lns.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have:= hge32 l hl; have:= (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hinv.2 l hl).1; have h32:= hge32 l hl; have hca:= (hac_bl.2 l hl).1
    rw [hsa.2 l hl,hsub0.2 l hl]
    refine ⟨by omega,u',av',hr',hav', ?_⟩
    have hsc: zz7 (nw :: a :: r) l = laneVal a.c l + zz7 (nw :: r) l:= by
      simp only [zz7,List.map_cons,List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma zz215 {M tg0: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (hp: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    (lOk0: ∀ p ∈ lns,p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tg0 &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz: ℕ} {zs: Ns} {ws: Ws}
    (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws,WWF M ps0 lns w)
    (hinv: LaneInv avM_fn lns (k + 3) pz ws)
    (hpor: livePor (bopM M) (uopM M) tg0 ls zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k + 3) (hng: ws.map W.tt ≠ [tg0]) :
    ∃ c ∈ kidsL M (2 ^ ps0.length - 1) (zz8 lns.length) (k + 2) ⟨ls,pz,ws⟩,
      ∃ zs',zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M ps0 lns w) ∧
        LaneInv avM_fn lns (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) tg0 c.ls zs' (c.ws.map W.tt).toFinset:= by
  have htr:= zz27 hpor
  cases zs with
  | nil =>
    obtain ⟨x,rfl,hx⟩:= zz51 hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
    have htl_tr:= zz27 htl_por
    have hzr: z ∉ rest:= fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle': zs'.length ≤ k + 2:= by simp only [List.length_cons] at hle; omega
    have htr_card:= zz24 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32: ∀ l < lns.length,32 ≤ laneVal pz l:=
      (zz30 lns.length pz hinv.1).mp (zz62 lOk0 hnd hwf hinv htr hle)
    let m60:= 2 ^ ps0.length - 1
    let gd:= zz8 lns.length
    have hmem_chk: ∀ (chkT chkS: Bool) (cls cpz: ℕ) (cws: Ws),
        (cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M ps0 lns w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls,cpz,cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws:= by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd:= zz72 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd,m60]
      · have h0:= zz49 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0,m60]
    rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
    · have ha_mem: a_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem: b_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa,hwa_in,rfl⟩:= List.mem_map.mp ha_mem
      obtain ⟨wb,hwb_in,rfl⟩:= List.mem_map.mp hb_mem
      have hwab: wa ≠ wb:= fun he => hab_tt (congrArg W.tt he)
      have go: ∀ {d: Bool} {a b: W} {l0 l1 post: Ws},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt,b.tt}: Nf) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws: Ws,(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M ps0 lns w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ zz38 M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs',zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M ps0 lns w) ∧
              LaneInv avM_fn lns (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) tg0 c.ls zs' (c.ws.map W.tt).toFinset:= by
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
        have hwf_r: ∀ w ∈ r,WWF M ps0 lns w:= fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props:= Finset.mem_filter.mp hz'
        have hfr: zz52 M z ws = true:=
          zz151 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b: porOk ls a.tt b.tt z = true:= zz321 ls a.tt b.tt z hpor_ab
        have hz_op: ∃ isOr: Bool,z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt:= by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false,h⟩
          · exact ⟨true,h⟩
        obtain ⟨isOr,hz_eq⟩:= hz_op
        let zlo:= if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi:= if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1:= zlo ^^^ zhi
        let zs0:= zlo &&& zs1
        let za:= if isOr then a.a &&& b.a else a.a ||| b.a
        let zb:= if isOr then a.b ||| b.b else a.b &&& b.b
        let zc:= za ||| zb
        let nw: W:= ⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
        have hwf_nw: WWF M ps0 lns nw:= by
          cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne: ∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt:= by
          intro v
          have hbase: (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):= by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he: v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt,b.tt}: Nf) ∪ rest:= by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
          constructor
          · intro hv
            have h1: v ≠ a.tt:= fun h => ha_nr (h ▸ hv)
            have h2: v ≠ b.tt:= fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr,h1,h2⟩
          · rintro ⟨hv,h1,h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA: Bool:= decide (a.tt ∈ rest)
        let keepB: Bool:= decide (b.tt ∈ rest)
        let pz0:= (pz + (a.c &&& b.c)) - nw.c
        have hli:= zz132 (nw:= nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv:= hli.1
        have hpz0_lt:= hli.2.1
        have h_cws_def: ∃ cws cpz,
            cws = (match keepA,keepB with | false,false => nw :: r | true,false => nw :: a :: r | false,true => nw :: b :: r | true,true => nw :: a :: b :: r) ∧
            cpz = (match keepA,keepB with | false,false => pz0 | true,false => pz0 - a.c | false,true => pz0 - b.c | true,true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws,WWF M ps0 lns w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3:= by
          have hz_nr: z ∉ r.map W.tt:= fun hm => hzr (henne z |>.mp hm).1
          have hz_na: z ≠ a.tt:= fun he => hout (hset ▸ by simp [he])
          have hz_nb: z ≠ b.tt:= fun he => hout (hset ▸ by simp [he])
          cases hka: keepA <;> cases hkb: keepB
          · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
            have hb': b.tt ∉ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: r).map W.tt).Nodup:= List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
            have hfs_c: ((nw :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv,fun h => ha' (h ▸ hv),fun h => hb' (h ▸ hv)⟩
            have hlen_c: (nw :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r,pz0,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
            have hb': b.tt ∈ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
            have hfs_c: ((nw :: b :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2: v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv,fun h => ha' (h ▸ hv),h2⟩)
            have hlen_c: (nw :: b :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
            have hb': b.tt ∉ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: a :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
            have hfs_c: ((nw :: a :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1: v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv,h1,fun h => hb' (h ▸ hv)⟩)
            have hlen_c: (nw :: a :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
            have hb': b.tt ∈ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: a :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
            have hfs_c: ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1: v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2: v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
            have hlen_c: (nw :: a :: b :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
        obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:= h_cws_def
        have hstep_inv': LaneInv avM_fn lns (k + 2) cpz cws:= by rw [hcws_eq,hcpz_eq]; exact hstep_inv
        have hcpz_gd: cpz &&& gd = gd:= zz62 lOk0 hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd: pz0 &&& gd = gd:= by
          rw [zz30 lns.length pz0 hpz0_lt]
          intro l hl
          have h32c:= (zz30 lns.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le: laneVal cpz l ≤ laneVal pz0 l:= by
            rw [hcpz_eq]
            have hac_bl:= zz29 hwf_a; have hbc_bl:= zz29 hwf_b
            have h31: ∀ j < lns.length,31 ≤ laneVal pz0 j:= by
              intro j hj
              have hq: laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j:= (hli.2.2 j hj).2
              have:= hge32 j hj
              have:= (zz29 hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(zz6 lns.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have:= h31 j hj; have:= (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(zz6 lns.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:= h31 j hj; have:= (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa:= zz6 lns.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:= h31 j hj; have:= (hac_bl.2 j hj).1; omega)
              have hsab:= zz6 lns.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have:= h31 j hj; have:= (hac_bl.2 j hj).1; have:= (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl,hsa.2 l hl]; omega
          omega
        have hcut: ncuts d cws = m60:= hcut_c cws hnc hwfc hfc
        have hbase_cut: Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r:= by
          simp [r,zz174,Nat.or_assoc]
        have hbin: ⟨z,cpz,cws⟩ ∈ zz56 M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr:= by
          unfold zz56
          have hpor': porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true:= by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq, ← hz_eq] using hpor_b
          have hpz0': Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true:= by
            simpa [Nat.beq_eq,land_eq,lor_eq,pz0,nw,zc,za,zb] using hpz0_gd
          have hfr': zz52 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true:= by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq, ← hz_eq] using hfr
          simp only [hpor',Bool.not_true,Bool.false_eq_true, ↓reduceIte,hfr']
          have hcond_pz0: Nat.beq (Nat.land pz0 gd) gd = true:= Nat.beq_eq.mpr hpz0_gd
          have hbase_eq: Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r:= by
            rw [hbase_cut,lor_eq,Nat.or_comm]; cases d <;> rfl
          have hnw_eq: (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩: W) = nw:= by
            cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
          have hz_if: (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:= by
            cases isOr <;> simp [hz_eq]
          have hpz0_if: Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:= by
            cases isOr <;> rfl
          simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true, ↓reduceIte]
          have hbase_if: Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r:= by
            cases isOr <;> simpa [zlo,zhi,zs1,zs0,land_eq,lor_eq,xor_eq] using hbase_eq
          rw [hnw_eq,hz_if,hbase_if]
          simp only [List.mem_append]
          cases hka: keepA <;> cases hkb: keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b: Nat.ble (Nat.sub ws.length 1) (k + 3) = true:= Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b: Nat.beq (wsep d nw ||| ncuts d r) m60 = true:= by simpa [Nat.beq_eq,zz37] using hcut
            simp only [hle_b,hcut_b,Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            have hcut_b: Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true:= by
              rw [Nat.beq_eq,lor_eq, ← hcut,zz37,zz37]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            have hcut_b: Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true:= by
              rw [Nat.beq_eq,lor_eq, ← hcut,zz37,zz37]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b: Nat.ble (Nat.succ ws.length) (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b,hgd_b,Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out: ⟨z,cpz,cws⟩ ∈ zz38 M m60 gd d (k + 3) ws.length ls pz ws ws [] 0:= by
          have htmp: ⟨z,cpz,cws⟩ ∈ zz38 M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0:= by
            apply zz145 l0 [] 0 l1 post ⟨z,cpz,cws⟩
            have hrEq: rOfW (l0.reverse ++ []) l1.reverse post = r:= by simp [rOfW,r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t: ws.length = k + 4:= Nat.beq_eq.mp htight
        have hcut_child: ∀ (cws: Ws),(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M ps0 lns w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60:= by
          intro cws hnc hwfc hfc
          have hwr: ws.length ≤ rest.card + 2:= by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd,hs]
            have h1:= Finset.card_union_le ({wa.tt,wb.tt}: Nf) rest
            have h2:= Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen: cws.length = k + 3:= by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr]; omega
          exact zz49 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair: ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:= by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩:= zz245 hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs,Finset.pair_comm]) (zz258 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0:= zz49 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair: ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:= by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩:= zz245 hwa_in hwb_in hwab
        · obtain ⟨c,hc,rest_ex⟩:= go hws hs hz hpor_pair (fun _ _ hwfc hfc => zz35 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
        · obtain ⟨c,hc,rest_ex⟩:= go hws (by rw [hs,Finset.pair_comm]) (zz258 M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => zz35 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
    · have ha_mem: a_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a,ha_in,rfl⟩:= List.mem_map.mp ha_mem
      have hz_props:= Finset.mem_filter.mp hz
      have hzeq: z = M ^^^ a.tt:= Finset.mem_singleton.mp hz_props.1
      have hws_le: ws.length ≤ k + 3:= by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd,hs]
        have:= Finset.card_union_le ({a.tt}: Nf) rest; rw [Finset.card_singleton] at this; omega
      have hfr: zz52 M z ws = true:=
        zz151 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u: porOk1 ls a.tt z = true:= zz305 ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0,post,hws⟩:= List.append_of_mem ha_in
      let r:= l0 ++ post
      have hperm: ws.Perm (a :: r):= by rw [hws]; exact List.perm_middle
      have hnd_ar: ((a :: r).map W.tt).Nodup:= (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr: a.tt ∉ r.map W.tt:= (List.nodup_cons.mp hnd_ar).1
      have hr_nd: (r.map W.tt).Nodup:= (List.nodup_cons.mp hnd_ar).2
      have hr_len: ws.length = r.length + 1:= by simpa using hperm.length_eq
      have hwf_a: WWF M ps0 lns a:= hwf a ha_in
      have hwf_r: ∀ w ∈ r,WWF M ps0 lns w:= fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw: W:= ⟨z,m60 ^^^ a.lo,m60 ^^^ a.hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩
      have hwf_nw: WWF M ps0 lns nw:= by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h => (lOk0 p h).1) hwf_a
      have henne: ∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt:= by
        intro v
        have hbase: (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:= by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he: v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}: Nf) ∪ rest:= by rw [← hbase, ← hs]
        simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
        constructor
        · intro hv; have hne: v ≠ a.tt:= fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr,hne⟩
        · rintro ⟨hv,hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA: Bool:= decide (a.tt ∈ rest)
      have hli:= zz149 (nw:= nw) (fun p h => (lOk0 p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv:= hli.1
      have hpz0_lt:= hli.2.1
      have hz_nr: z ∉ r.map W.tt:= fun hm => hzr (henne z |>.mp hm).1
      have hz_na: z ≠ a.tt:= fun he => hout (hs ▸ by simp [he])
      let cws:= if keepA then nw :: a :: r else nw :: r
      let cpz:= if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c: (cws.map W.tt).Nodup:= by
        cases hka: keepA <;> simp only [cws,hka, ↓reduceIte,Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
      have hwfc: ∀ w ∈ cws,WWF M ps0 lns w:= by
        cases hka: keepA <;> simp only [cws,hka, ↓reduceIte,Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc: (cws.map W.tt).toFinset = insert z rest:= by
        cases hka: keepA <;> simp only [cws,hka, ↓reduceIte,Bool.false_eq_true]
        · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv,fun h => ha' (h ▸ hv)⟩
        · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1: v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv,h1⟩)
      have hlen_c: cws.length ≤ k + 3:= by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd: cpz &&& gd = gd:= zz62 lOk0 hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd: (pz - a.c) &&& gd = gd:= by
        rw [zz30 lns.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c:= (zz30 lns.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka: keepA <;> simp only [cpz,hka, ↓reduceIte,Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl:= zz29 hwf_a
          have hsa:= zz6 lns.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have:= hge32 j hj; have:= (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut: ncuts true cws = m60:= zz35 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut: Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r:= by
        simp [r,zz174]
      have hun: ⟨z,cpz,cws⟩ ∈ zz100 M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:= by
        unfold zz100
        have hpor': porOk1 ls a.tt (Nat.xor M a.tt) = true:= by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0': Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true:= Nat.beq_eq.mpr hpz0_gd
        have hfr': zz52 M (Nat.xor M a.tt) ws = true:= by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor',Bool.not_true,Bool.false_eq_true, ↓reduceIte,hpz0',hfr',List.mem_append]
        have hnw_eq: (⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩: W) = nw:= by
          simp [nw,hzeq]
        have hbase_eq: Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r:= by
          rw [hbase_cut,lor_eq,Nat.or_comm]; rfl
        rw [hnw_eq,hbase_eq,show Nat.xor M a.tt = z from hzeq.symm]
        cases hka: keepA <;> simp only [cws,cpz,hka, ↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr hws_le
          have hcut_b: Nat.beq (wsep true nw ||| ncuts true r) m60 = true:= by simpa [Nat.beq_eq,zz37] using hcut
          simp only [hle_b,hcut_b,Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b: Nat.ble (Nat.succ ws.length) (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b: Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b,hgd_b,Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un: ⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0:= by
        have htmp: ⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0:= by
          apply zz232 l0 [] 0 post ⟨z,cpz,cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap: Nat.beq ws.length (k + 4) = false:= by
        cases hb: Nat.beq ws.length (k + 4)
        · rfl
        · have:= Nat.beq_eq.mp hb; omega
      simp only [hne_cap,Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩

theorem zz119 {M tg0: ℕ} {avM_fn: ℕ → Nf} {ps0: NPs} {lns: NPs}
    (ht0: tg0 ≠ 0) (ht1: tg0 ≠ M)
    (hp: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false)
    (lOk0: ∀ p ∈ lns,p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tg0 &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz: ℕ) (zs: Ns) (ws: Ws),
      (ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M ps0 lns w) →
      LaneInv avM_fn lns k pz ws →
      livePor (bopM M) (uopM M) tg0 ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M tg0 (M ^^^ tg0) (2 ^ ps0.length - 1) (zz8 lns.length) k ls pz ws = true:= by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0: zs = []:= List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x,rfl,hx⟩:= zz51 hnd hpor
    simp [noptF,zz167,hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact zz104 hnd (zz27 hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact zz178 hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (zz27 hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M tg0 (2 ^ ps0.length - 1) (zz8 lns.length) (k + 2)
          (noptF M tg0 (M ^^^ tg0) (2 ^ ps0.length - 1) (zz8 lns.length) (k + 2)) ls pz ws = true
        have hst:= zz270 M tg0 (2 ^ ps0.length - 1) (zz8 lns.length) (k + 2)
          (noptF M tg0 (M ^^^ tg0) (2 ^ ps0.length - 1) (zz8 lns.length) (k + 2)) ⟨ls,pz,ws⟩
        rw [hst,Bool.or_eq_true]
        by_cases hg: ws.map W.tt = [tg0]
        · left; simp [zz167,hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:= zz215 hp lOk0 hnd hwf hinv hpor hle hg
          exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def zz60 (tt: ℕ): NPs → ℕ
  | [] => 0
  | (m,_) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * zz60 tt rest

def zz59 (tt: ℕ): NPs → ℕ
  | [] => 0
  | (m,_) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * zz59 tt rest

lemma zz164 (tt: ℕ) (lns: NPs) :
    bitLane (zz60 tt lns) lns.length (fun l => tt &&& (lns.getD l (0,0)).1 = 0):= by
  induction lns with
  | nil => exact ⟨by simp [zz60],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold zz60
    have hbit: (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:= by split_ifs <;> decide
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have:= ih.1; omega
    · cases l with
      | zero =>
        rw [zz15]; simp only [List.getD_cons_zero]
        have hm: ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * zz60 tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):= by omega
        rw [hm]; refine ⟨hbit,fun he => ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [zz16]
        have hd: ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * zz60 tt rest) / 64 =
            zz60 tt rest:= by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma zz163 (tt: ℕ) (lns: NPs) :
    bitLane (zz59 tt lns) lns.length (fun l => tt &&& (lns.getD l (0,0)).1 = (lns.getD l (0,0)).1):= by
  induction lns with
  | nil => exact ⟨by simp [zz59],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold zz59
    have hbit: (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:= by split_ifs <;> decide
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have:= ih.1; omega
    · cases l with
      | zero =>
        rw [zz15]; simp only [List.getD_cons_zero]
        have hm: ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * zz59 tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):= by omega
        rw [hm]; refine ⟨hbit,fun he => ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [zz16]
        have hd: ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * zz59 tt rest) / 64 =
            zz59 tt rest:= by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma zz213 {M: ℕ} {ps0: NPs} {lns: NPs}
    {ws: Ws} (hwf: ∀ w ∈ ws,WWF M ps0 lns w) (hlen: ws.length ≤ 63) :
    sumC ws < 64 ^ lns.length ∧
    ∀ l < lns.length,laneVal (sumC ws) l = zz7 ws l ∧ zz7 ws l ≤ ws.length:= by
  induction ws with
  | nil =>
    exact ⟨Nat.pow_pos (by decide),fun l _ => ⟨by simp [sumC,zz7,zz116],by simp [zz7]⟩⟩
  | cons w rest ih =>
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest,WWF M ps0 lns x:= fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r,hl_r⟩:= ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl:= zz29 hwf_w
    have hadd:= zz86 lns.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have:= (hc_bl.2 l hl).1; have:= (hl_r l hl).1; have:= (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1,fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + zz7 rest l ∧
      laneVal w.c l + zz7 rest l ≤ rest.length + 1
    rw [hadd.2 l hl,(hl_r l hl).1]
    have:= (hc_bl.2 l hl).1; have:= (hl_r l hl).2
    exact ⟨rfl,by omega⟩

end Soundness

section CircP

def NM: ℕ:= 36
def zz3: ℕ:= 68719476735
def zz2: ℕ:= 8555115068

lemma zz308: zz3 = 2 ^ NM - 1:= by decide +kernel

lemma zz39 (r: ℕ): zz3.testBit r = decide (r < NM):= by
  rw [zz308,Nat.testBit_two_pow_sub_one]

def zz282: List (Fin 6 × Fin 6):= [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p: Fin 6 × Fin 6): List Bool:= PEqualNP.Represents.oneEach p.1 p.2
def X_FULL: List (List Bool):= zz282.map oneRow
def INP_ALL: Ns:= [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (sk0: Ns) (M: ℕ): Nf:= (sk0.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def zz46 (sk0: Ns) (M k: ℕ): Prop:= ¬ build (bopM M) (uopM M) (zz2 &&& M) k (avM sk0 M)

def checkW (M: ℕ) (ps0: NPs) (lns: NPs) (w: W): Bool:=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf ps0 w.tt) && Nat.beq w.hi (hiOf ps0 w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (zz60 w.tt lns) && Nat.beq w.b (zz59 w.tt lns) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (ps0: NPs) (lns: NPs) (w: ℕ): W:=
  let lo:= loOf ps0 w
  let hi:= hiOf ps0 w
  let s1:= Nat.xor lo hi
  let s0:= Nat.land lo s1
  let a:= zz60 w lns
  let b:= zz59 w lns
  ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩

def zz65: Ns → Ns → Ns
  | [],acc => acc.reverse
  | x :: xs,acc => if acc.contains x then zz65 xs acc else zz65 xs (x :: acc)

def mkInpw (sk0: Ns) (M tg0: ℕ) (lns: NPs): Ws:=
  let ps0:= mkPairs M tg0 (List.range NM)
  let raw:= (sk0.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (zz65 raw []).map (mkW ps0 lns)

def zz95 (sk0: Ns) (M tg0 ngoal m60 gd0 bi0 K: ℕ) (lns: NPs) (iw0: Ws): Bool:=
  let ps0:= mkPairs M tg0 (List.range NM)
  Nat.beq (Nat.land M zz3) M &&
  Nat.beq tg0 (Nat.land zz2 M) && !Nat.beq tg0 0 && !Nat.beq tg0 M &&
  Nat.beq ngoal (Nat.xor M tg0) &&
  Nat.beq m60 (2 ^ ps0.length - 1) &&
  Nat.beq gd0 (zz8 lns.length) &&
  Nat.beq bi0 (zz26 K lns) &&
  Nat.ble K 30 &&
  lns.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land zz2 p.1) 0 && !Nat.beq (Nat.land zz2 p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (iw0.map W.tt).Nodup &&
  iw0.all (checkW M ps0 lns) &&
  sk0.all (fun x => let y:= Nat.land x M; Nat.beq y 0 || Nat.beq y M || (iw0.map W.tt).contains y) &&
  iw0.all (fun w => (sk0.map (fun x => Nat.land x M)).contains w.tt)

lemma zz220 {M: ℕ} {ps0: NPs} {lns: NPs} {w: W}
    (h: checkW M ps0 lns w = true): WWF M ps0 lns w:= by
  unfold checkW at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq,lor_eq,xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:= h
  refine ⟨hsub,hlo,hhi,hs1,hs0, ?_, ?_,hc⟩
  · rw [ha]; exact zz164 w.tt lns
  · rw [hb]; exact zz163 w.tt lns

def step (w: List Bool) (g: Gate): List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W: List (List Bool)) (i: ℕ): ℕ:= enc (W.map fun w => w.getD i false)

theorem zz255 (W: List (List Bool)) (i r: ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]; cases W[r]? <;> simp

theorem zz33 (W: List (List Bool)) (i r: ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false:= by
  rw [beh,zz124,zz255]

theorem zz192 {W: List (List Bool)} {r: ℕ} (h: r < W.length): W.getD r [] ∈ W:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

theorem zz193 {W: List (List Bool)} {r: ℕ} (h: W.length ≤ r): W.getD r [] = []:= by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem zz253 {w: List Bool} {g: Gate} {i: ℕ} (hi: i ≠ w.length) :
    (step w g).getD i false = w.getD i false:= by
  simp only [step,List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

theorem zz254 {w: List Bool} {g: Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false):= by
  simp [step,List.getD_eq_getElem?_getD]

theorem zz200 (W: List (List Bool)) (g: Gate) (r: ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h: r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L) (g: Gate) {i: ℕ}
    (hi: i ≠ L): beh (W.map (fun w => step w g)) i = beh W i:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [zz33,zz33,zz200]
  by_cases h: r < W.length
  · simp only [h, ↓reduceIte]; rw [zz253 (by rw [hl _ (zz192 h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [zz193 (Nat.le_of_not_lt h)]

theorem zz299 {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L) {i: ℕ}
    (hi: L ≤ i): beh W i = 0:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [zz33,Nat.zero_testBit]
  by_cases h: r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (zz192 h)]; exact hi)
  · rw [zz193 (Nat.le_of_not_lt h)]; rfl

theorem zz335 {W: List (List Bool)} (hN: W.length = NM) (i r: ℕ) (hr: NM ≤ r) :
    (beh W i).testBit r = false:= by
  rw [zz33,zz193 (by omega)]; rfl

lemma zz250 {x: ℕ} (hx: ∀ r,NM ≤ r → x.testBit r = false): x &&& zz3 = x:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land,zz39]
  by_cases h: r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma zz273 {x: ℕ} (hx: ∀ r,NM ≤ r → x.testBit r = false): x ||| zz3 = zz3:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,zz39]
  by_cases h: r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g: Gate): Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}: Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L)
    (hN: W.length = NM) (g: Gate) (z: ℕ)
    (hz: ∀ r,(r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [zz33,zz200]
  by_cases h: r < W.length
  · simp only [h, ↓reduceIte]
    have:= zz254 (w:= W.getD r []) (g:= g)
    rw [hl _ (zz192 h)] at this
    rw [this,(hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem zz294 {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L)
    (hN: W.length = NM) (av: Nf) (hinv: ∀ i,zz12 zz3 av (beh W i))
    (g: Gate) (hg: okGateN g) :
    ∃ z,(zz12 zz3 av z ∨ (∃ a ∈ av, ∃ b ∈ av,a ≠ b ∧ z ∈ bopM zz3 a b) ∨
        (∃ a ∈ av,z ∈ uopM zz3 a)) ∧
      beh (W.map (fun w => step w g)) L = z:= by
  obtain ⟨op,inputs⟩:= g
  obtain ⟨hop,hlen⟩:= hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi:= zz335 hN
  have hmk: ∀ r,NM ≤ r → zz3.testBit r = false:= fun r hr => by rw [zz39]; simp; omega
  have hmk': ∀ r,r < NM → zz3.testBit r = true:= fun r hr => by rw [zz39]; simp; omega
  match inputs,hlen with
  | [],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨zz3,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
    · refine ⟨0,Or.inl (Or.inl rfl),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval],fun _ => by simp⟩
    · refine ⟨zz3,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
  | [i],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [zz33,GateOp.eval],hi i r⟩
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [zz33,GateOp.eval],hi i r⟩
    · refine ⟨zz3 ^^^ beh W i, ?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0: zz3 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1: zz3 ^^^ beh W i = zz3
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor,hmk' r hr,zz33,GateOp.eval],
          fun hr => by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | [i,j],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0: beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1: beh W i &&& beh W j = zz3
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1,Nat.and_comm,zz250 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1,zz250 (hi i)]; exact hinv i
              · by_cases he: beh W i = beh W j
                · left; rw [he,Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [zz33,GateOp.eval],fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0: beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1: beh W i ||| beh W j = zz3
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0,Nat.zero_or]; exact hinv j
            · rw [hi1,Nat.or_comm,zz273 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0,Nat.or_zero]; exact hinv i
              · rw [hj1,zz273 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he: beh W i = beh W j
                · left; rw [he,Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [zz33,GateOp.eval],fun hr => by simp [hi i r hr,hi j r hr]⟩
    · refine ⟨zz3 ^^^ beh W i, ?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0: zz3 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1: zz3 ^^^ beh W i = zz3
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor,hmk' r hr,zz33,GateOp.eval],
          fun hr => by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | _ :: _ :: _ :: _,h => simp at h

def stepAll (gs: List Gate) (W: List (List Bool)): List (List Bool):=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem zz283 (gs: List Gate) :
    ∀ W,stepAll gs W = W.map (fun w => gs.foldl step w):= by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih,List.map_map]; rfl

theorem zz300 (gs: List Gate) (hg: ∀ g ∈ gs,okGateN g)
    (ht0: zz2 ≠ 0) (ht1: zz2 ≠ zz3) :
    ∀ (L: ℕ) (W: List (List Bool)) (av: Nf),(∀ w ∈ W,w.length = L) → W.length = NM →
      (∀ i,zz12 zz3 av (beh W i)) → ∀ o,beh (stepAll gs W) o = zz2 →
      build (bopM zz3) (uopM zz3) zz2 gs.length av:= by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z,hz,hbz⟩:= zz294 hl hN av hinv g (hg g (by simp))
    have hl': ∀ w ∈ W.map (fun w => step w g),w.length = L + 1:= by
      intro w hw; obtain ⟨w0,hw0,rfl⟩:= List.mem_map.mp hw; simp [step,hl w0 hw0]
    have hN': (W.map (fun w => step w g)).length = NM:= by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
    · have hinv': ∀ i,zz12 zz3 av (beh (W.map (fun w => step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv': ∀ i,zz12 zz3 (insert z av) (beh (W.map (fun w => step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv': ∀ i,zz12 zz3 (insert z av) (beh (W.map (fun w => step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a,ha,z,hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len: X_FULL.length = NM:= by decide +kernel
lemma hX_wlen: ∀ w ∈ X_FULL,w.length = 12:= by decide +kernel
lemma zz89: zz2 ≠ 0 ∧ zz2 ≠ zz3 ∧ zz2 &&& zz3 = zz2:= by decide +kernel
lemma zz331: (List.range 12).all (fun i =>
    let x:= beh X_FULL i
    Nat.beq x 0 || Nat.beq x zz3 || (INP_ALL.map (fun u => Nat.land u zz3)).contains x) = true:= by decide +kernel
lemma zz332: enc (zz282.map (fun p => (8555115068: ℕ).testBit (6 * p.1.val + p.2.val))) = zz2:= by decide +kernel

def zz319 (M k: Nat) (l: Ws): Prop:= ∀ zs: Ns,
  zz9 (bopM M) (uopM M) (zz2 &&& M) zs (l.map W.tt).toFinset → zs.length ≤ k → False

def GoodCut (M k: Nat) (l: Ws) (d: Nat) (sk0: Ns) (b: Nat): Prop:=
  d &&& M = d ∧ zz2 &&& d ≠ 0 ∧ zz2 &&& d ≠ d ∧
  (∀ w ∈ l,w.tt &&& d = 0 ∨ w.tt &&& d = d ∨ w.tt &&& d ∈ avM sk0 d) ∧
  k ≤ b + (((l.map W.tt).toFinset.filter (fun w => zz5 d w = true)).card)

theorem zz277 {M k: Nat} {l: Ws} {d: Nat} {sk0: Ns} {b: Nat}
    (hr: zz46 sk0 d b) (hc: GoodCut M k l d sk0 b): zz319 M k l:= by
  obtain ⟨hd,h0,h1,hs,hk⟩:= hc
  intro zs h hl
  have he: (zz2 &&& M) &&& d = zz2 &&& d:= by
    rw [Nat.and_assoc,Nat.and_comm M,hd]
  have hh: ∀ w ∈ (l.map W.tt).toFinset,zz12 d (avM sk0 d) (w &&& d):= by
    intro w hw
    obtain ⟨v,hv,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hw)
    exact hs v hv
  obtain ⟨j,hj,hb⟩:= zz70 hd (he ▸ h0) (he ▸ h1) zs _ _ h hh
  rw [he] at hb
  exact hr (zz170 hb (by omega))

structure Cut where
  d: Nat
  xs: Ns
  b: Nat

def onlyCuts (d: Nat) (l: Ws): Nat:= ((l.map W.tt).toFinset.filter (fun w => zz5 d w = true)).card

def cutOK (M k: Nat) (l: Ws) (p: Cut): Bool:=
  decide (p.d &&& M = p.d ∧ zz2 &&& p.d ≠ 0 ∧ zz2 &&& p.d ≠ p.d) &&
  Nat.ble k (p.b + onlyCuts p.d l) &&
  (l.all fun w => st (w.tt &&& p.d) fun x => x == 0 || x == p.d || (p.xs.map (· &&& p.d)).contains x)

theorem zz204 {M k: Nat} {l: Ws} {p: Cut} (h: cutOK M k l p = true) :
    GoodCut M k l p.d p.xs p.b:= by
  simp only [cutOK,onlyCuts,st_eq,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq,List.all_eq_true] at h
  refine ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,?_,h.1.2⟩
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

def zz227 (M t q m g bi K: Nat) (cuts: List Cut) (l: Ws): Bool:=
  cuts.any (cutOK M K l) || !noptF M t q m g K 0 (bi - sumC l) l

theorem zz303 {sk0: Ns} {M tg0 ngoal m60 gd0 bi0 K: ℕ} {lns: NPs} {iw0: Ws} {cuts: List Cut}
    (hchk: zz95 sk0 M tg0 ngoal m60 gd0 bi0 K lns iw0 = true)
    (hL: ∀ p ∈ lns,zz46 sk0 p.1 (p.2 - 1))
    (hc: ∀ p ∈ cuts,zz46 p.xs p.d p.b)
    (hRoots: (iw0.sublists.filter (okRoot m60 gd0 bi0 K)).all
      (zz227 M tg0 ngoal m60 gd0 bi0 K cuts) = true) :
    zz46 sk0 M K:= by
  unfold zz95 at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hG0⟩,hbinit⟩,hK11⟩,hL_chk⟩,hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:= hchk
  have ht0: tg0 ≠ 0:= fun he => by simp [he] at ht0_b
  have ht1: tg0 ≠ M:= fun he => by simp [he] at ht1_b
  let ps0:= mkPairs M tg0 (List.range NM)
  have hP0: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false:= zz17 M tg0 (List.range NM)
  have lPr0: ∀ p ∈ lns,p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tg0 &&& p.1) (p.2 - 1) (avM sk0 p.1):= by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:= hL_chk p hp
    have htp_eq: tg0 &&& p.1 = zz2 &&& p.1:= by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub, ?_, ?_,hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd: ∀ p ∈ lns,1 ≤ p.2 ∧ p.2 ≤ 31:= by
    intro p hp
    have hc:= hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs,hzs_le,S,hS_sub,hpor⟩:= zz122 hb
  let l:= iw0.filter (fun w => decide (w.tt ∈ S))
  have hl_sub: l ∈ iw0.sublists:= List.mem_sublists.mpr List.filter_sublist
  have hnL: (l.map W.tt).Nodup:= by
    have hsubl: (l.map W.tt).Sublist (iw0.map W.tt):= List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwL: ∀ w ∈ l,WWF M ps0 lns w:= fun w hw =>
    zz220 (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs: (l.map W.tt).toFinset = S:= by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av:= hS_sub hxS
      simp only [avM,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩:= List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor': livePor (bopM M) (uopM M) tg0 0 zs (l.map W.tt).toFinset:= hl_fs ▸ hpor
  have htr':= zz27 hpor'
  have hcard_l: l.length ≤ K + 1:= by
    have:= zz24 htr'
    rw [List.toFinset_card_of_nodup hnL,List.length_map] at this; omega
  have hbi:= zz94 K lns (by omega) hL_bnd
  have hsc:= zz213 hwL (by omega)
  have subB:= zz6 lns.length (zz26 K lns) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem: lns.getD idx (0,0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:= hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:= (hsc.2 idx hidx).2; omega)
  have hiL: LaneInv (avM sk0) lns K (bi0 - sumC l) l:= by
    rw [hbinit]
    refine ⟨subB.1,fun idx hidx => ?_⟩
    have hmem: lns.getD idx (0,0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:= lPr0 _ hmem
    have hlb:= hL_bnd _ hmem
    rw [subB.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl:= (hsc.2 idx hidx).2
    refine ⟨by omega,0,avM sk0 (lns.getD idx (0,0)).1,Finset.Subset.refl _, ?_,by omega⟩
    intro w hw
    have hw_inpw: w ∈ iw0:= (List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩:= List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm: w.tt &&& (lns.getD idx (0,0)).1 = u &&& (lns.getD idx (0,0)).1:= by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0: u &&& (lns.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1: u &&& (lns.getD idx (0,0)).1 = (lns.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l: (bi0 - sumC l) &&& gd0 = gd0:= by
    rw [hG0]; exact zz62 lPr0 hnL hwL hiL htr' hzs_le
  have hne: l.isEmpty = false:= by
    cases hl: l
    · exfalso
      have h1:= zz35 hP0 hwL htr'
      rw [hl,zz80] at h1
      have hp_pos: 0 < ps0.length:= by
        have hpos: ∃ b < NM,M.testBit b = true ∧ tg0.testBit b = true:= by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,zz39] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg: ∃ b < NM,M.testBit b = true ∧ tg0.testBit b = false:= by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · have htb: tg0.testBit b = true:= by
                cases h: tg0.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,zz39] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩:= hpos
        obtain ⟨q,hq1,hq2,hq3⟩:= hneg
        have hmem: (p,q) ∈ ps0:= by
          simp only [ps0,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow: 1 < 2 ^ ps0.length:= Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok: okRoot m60 gd0 bi0 K l = true:= by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen: Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact zz35 hP0 hwL htr'
      · simp only [Bool.not_true]; exact zz49 hP0 hnL hwL htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact zz72 hP0 hnL hwL htr' hzs_le h
      · rfl
  have hl_root: l ∈ iw0.sublists.filter (okRoot m60 gd0 bi0 K):= List.mem_filter.mpr ⟨hl_sub,hok⟩
  have res:= List.all_eq_true.mp hRoots l hl_root
  simp only [zz227,Bool.or_eq_true,List.any_eq_true] at res
  rcases res with ⟨p,hp,ho⟩ | he
  · exact zz277 (hc p hp) (zz204 ho) zs (ht_eq ▸ htr') hzs_le
  · have h1:= zz119 ht0 ht1 hP0 lPr0 K 0 (bi0 - sumC l) zs l hnL hwL hiL hpor' hzs_le
    rw [← hngoal, ← hm60, ← hG0] at h1
    rw [h1] at he; exact Bool.noConfusion he

def zz34 (i j w: Nat): Nat:=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem zz177 (i j w k: Nat) :
    (zz34 i j w).testBit k = w.testBit (Equiv.swap i j k):= by
  by_cases eqij: i = j
  · subst j
    simp [zz34]
  by_cases ki: k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h: w.testBit i = w.testBit j
    · simpa only [zz34,if_pos h] using h
    · simp only [zz34,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.true_or]
      cases a: w.testBit i <;> cases b: w.testBit j <;> simp_all
  by_cases kj: k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h: w.testBit i = w.testBit j
    · simpa only [zz34,if_pos h] using h.symm
    · simp only [zz34,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.or_true]
      cases a: w.testBit i <;> cases b: w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold zz34
    split
    · rfl
    · simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def zz4: NPs → Nat → Nat
  | [],w => w
  | (i,j)::xs,w => zz34 i j (zz4 xs w)

def zz99: NPs → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (zz99 xs)

theorem zz45 (xs: NPs) (w k: Nat) :
    (zz4 xs w).testBit k = w.testBit (zz99 xs k):= by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (zz177 i j _ k).trans (ih _)

theorem zz105 (xs: NPs): Function.Injective (zz4 xs):= by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩:= (zz99 xs).surjective k
  simpa only [zz45] using congrArg (fun z: Nat => z.testBit j) eq

theorem zz71 (xs: NPs) (a b: Nat) :
    zz4 xs (a &&& b) = zz4 xs a &&& zz4 xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [zz45,Nat.testBit_land]

theorem zz197 (xs: NPs) (a b: Nat) :
    zz4 xs (a ||| b) = zz4 xs a ||| zz4 xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [zz45,Nat.testBit_lor]

theorem zz179 (xs: NPs) (a b: Nat) :
    zz4 xs (a ^^^ b) = zz4 xs a ^^^ zz4 xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [zz45,Nat.testBit_xor]

theorem zz93 (xs: NPs): zz4 xs 0 = 0:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [zz45]

theorem zz143 (xs: NPs) (m g: Nat) (k: Nat) (s: Nf) :
    build (bopM m) (uopM m) g k s →
    build (bopM (zz4 xs m)) (uopM (zz4 xs m))
      (zz4 xs g) k (s.image (zz4 xs)):= by
  let f:= zz4 xs
  have fi: Function.Injective f:= zz105 xs
  have z0: f 0 = 0:= zz93 xs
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
      refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
        fun e => ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (zz71 xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (zz197 xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩:= Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (zz179 xs m a)
      · simpa only [Finset.image_insert] using ih _ next

theorem zz196 {sstock dstock: Ns} (xs: NPs) {src dst k: ℕ}
    (maskOK: zz4 xs dst = src)
    (goalOK: zz4 xs (zz2 &&& dst) = zz2 &&& src)
    (inputsOK: (avM dstock dst).image (zz4 xs) = avM sstock src)
    (lower: zz46 sstock src k): zz46 dstock dst k:= by
  intro witness
  have transferred:= zz143 xs _ _ _ _ witness
  rw [maskOK,goalOK,inputsOK] at transferred
  exact lower transferred

def pickAxis (mask: Nat): Nat → Ns → Ns
  | _,[] => []
  | i,x::xs => if Nat.beq ((mask >>> i) &&& 1) 1 then x::pickAxis mask (i+1) xs else pickAxis mask (i+1) xs

def zz22 (m: Nat): Ns:= pickAxis m 0 INP_ALL

def box (rc: Nat): Nat:= ((zz22 (rc &&& 63)).foldr Nat.lor 0) &&& ((zz22 (rc &&& 4032)).foldr Nat.lor 0)

def B (rc sk0 k: Nat): Prop:= zz46 (zz22 sk0) (box rc) k

def laneOf (p: Nat × Nat): Nat × Nat:= (box p.1,p.2)
def cutOf (p: Nat × Nat × Nat): Cut:= ⟨box p.1,zz22 p.2.1,p.2.2⟩

def weq (s rc: Nat): Prop:= avM (zz22 s) (box rc) = avM (zz22 (s &&& rc)) (box rc)
instance (s rc: Nat): Decidable (weq s rc):= inferInstanceAs (Decidable (_ = _))

def zz243 (a: Nat): NPs:=
  if a == 72 then (List.range 36).filterMap fun i => if i / 6 < i % 6 then some (i,6*(i%6)+i/6) else none
  else let u:= a % 36 / 6; let v:= a % 6
       (List.range 6).map fun i => if a < 36 then (6*u+i,6*v+i) else (6*i+u,6*i+v)

def zz156: NPs → Nat → Nat
  | [],w => w
  | (a,b)::l,w => stT (zz156 l w) (zz34 a b)

theorem zz203 (xs: NPs) (w: Nat): zz156 xs w = zz4 xs w:= by
  induction xs with
  | nil => rfl
  | cons p l ih => cases p; simp only [zz156,stT_eq,ih,zz4]

def avList (l: Ns) (m: Nat):= (l.map (· &&& m)).filter fun x => x != 0 && x != m

theorem zz118 (l: Ns) (m: Nat): (avList l m).toFinset = avM l m:= by
  ext w; simp [avList,avM]

theorem zz318 (xs: NPs) (l: Ns) (m: Nat) :
    (avM l m).image (zz4 xs) = avM (l.map (zz4 xs)) (zz4 xs m):= by
  let f:= zz4 xs
  have inj:= zz105 xs
  have zero:= zz93 xs
  ext x
  simp only [avM,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,⟨⟨w,hw,rfl⟩,hn,hm⟩,rfl⟩
    exact ⟨⟨_,⟨w,hw,rfl⟩,(zz71 xs w m).symm⟩,fun e => hn (inj (e.trans zero.symm)),fun e => hm (inj e)⟩
  · rintro ⟨⟨_,⟨w,hw,rfl⟩,rfl⟩,hn,hm⟩
    rw [← zz71] at hn hm ⊢
    exact ⟨_,⟨⟨w,hw,rfl⟩,fun e => hn (e ▸ zero),fun e => hm (congrArg f e)⟩,rfl⟩

def zz191 (a b: Ns): Bool:= a.all b.contains && b.all a.contains

theorem zz226 {a b: Ns} (h: zz191 a b = true): a.toFinset = b.toFinset:= by
  have hh:= Bool.and_eq_true_iff.mp h
  ext x; simp only [List.mem_toFinset]
  exact ⟨fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp hh.1 x hx),fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp hh.2 x hx)⟩

theorem zz224 {r s rr ss k: Nat} (codes: Ns) (h: B r s k)
    (ok: let f:= zz156 (codes.flatMap zz243);
      f (box rr) = box r ∧ f (zz2 &&& box rr) = zz2 &&& box r ∧
      zz191 (avList ((zz22 ss).map f) (box r)) (avList (zz22 s) (box r)) = true): B rr ss k:= by
  simp only [zz203] at ok
  apply zz196 _ ok.1 ok.2.1 _ h
  rw [zz318,ok.1,← zz118,← zz118]
  apply zz226
  simpa only [← funext (zz203 (codes.flatMap zz243))] using ok.2.2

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
  let t:= zz2 &&& m
  let l:= ls.map laneOf
  ⟨m,t,m ^^^ t,2 ^ (mkPairs m t (List.range NM)).length - 1,zz8 l.length,
   zz26 k l,k,zz22 st,l,cs.map cutOf⟩

def Params.inputs (p: Params):= mkInpw p.sk0 p.m p.t p.ls
def Params.roots (p: Params):= p.inputs.sublists.filter (okRoot p.sp p.g p.bi p.k)
def Params.hit (p: Params) (l: Ws):= p.cs.any (cutOK p.m p.k l)
def Params.states (p: Params): List St:= (p.roots.filter (fun l => !p.hit l)).map (fun l => ⟨0,p.bi - sumC l,l⟩)
def Params.bad (p: Params) (k: Nat) (s: St): Bool:= !noptF p.m p.t p.q p.sp p.g k s.ls s.pz s.ws
def Params.next (p: Params) (k: Nat) (L: List St): List St:= L.flatMap (kidsL p.m p.sp p.g k)
theorem Params.prev (p: Params) (k: Nat) (L: List St)
    (hn: L.all (fun s => !isGoalW p.t s.ws) = true)
    (h: (p.next (k+2) L).all (p.bad (k+2)) = true): L.all (p.bad (k+3)) = true:=
  zz236 p.m p.t p.q p.sp p.g k L hn h

def Params.init (p: Params): Bool:= zz95 p.sk0 p.m p.t p.q p.sp p.g p.bi p.k p.ls p.inputs

deriving instance DecidableEq for W
deriving instance DecidableEq for St

def zz74 (p: Params) (k: Nat) (s: St): Prop:=
  ∃ zs: Ns,zs.length ≤ k ∧ (s.ws.map W.tt).Nodup ∧
    (∀ w ∈ s.ws,WWF p.m (mkPairs p.m p.t (List.range NM)) p.ls w) ∧
    LaneInv (avM p.sk0) p.ls k s.pz s.ws ∧
    livePor (bopM p.m) (uopM p.m) p.t s.ls zs (s.ws.map W.tt).toFinset

structure ContextOK (p: Params): Prop where
  ht: p.t = zz2 &&& p.m
  hp0: p.t ≠ 0
  hp1: p.t ≠ p.m
  hq: p.q = p.m ^^^ p.t
  hs: p.sp = 2 ^ (mkPairs p.m p.t (List.range NM)).length - 1
  hg: p.g = zz8 p.ls.length
  hl: ∀ q ∈ p.ls,q.1 &&& p.m = q.1 ∧ p.t &&& q.1 ≠ 0 ∧ p.t &&& q.1 ≠ q.1 ∧
    1 ≤ q.2 ∧ ¬ build (bopM q.1) (uopM q.1) (p.t &&& q.1) (q.2-1) (avM p.sk0 q.1)

theorem zz74.fallback {p: Params} {k: Nat} {s: St} (hc: ContextOK p)
    (h: zz74 p k s): p.bad k s = false:= by
  obtain ⟨zs,hlen,hnd,hwf,hinv,hpor⟩:= h
  have hr:= zz119 hc.hp0 hc.hp1 (zz17 p.m p.t (List.range NM)) hc.hl
    k s.ls s.pz zs s.ws hnd hwf hinv hpor hlen
  unfold Params.bad
  rw [hc.hq,hc.hs,hc.hg,hr]
  rfl

theorem zz74.child {p: Params} {k: Nat} {s: St} (hc: ContextOK p)
    (h: zz74 p (k+3) s) (hg: isGoalW p.t s.ws = false) :
    ∃ c ∈ kidsL p.m p.sp p.g (k+2) s,zz74 p (k+2) c:= by
  obtain ⟨zs,hlen,hnd,hwf,hinv,hpor⟩:= h
  have hn: s.ws.map W.tt ≠ [p.t]:= by
    intro he; simp [zz167,he] at hg
  rw [hc.hs,hc.hg]
  obtain ⟨c,hm,z,h1,h2,h3,h4,h5⟩:=
    zz215 (zz17 p.m p.t (List.range NM)) hc.hl hnd hwf hinv hpor hlen hn
  exact ⟨c,hm,z,h1,h2,h3,h4,h5⟩

set_option maxHeartbeats 0 in
theorem zz261 {sk0: Ns} {M tg0 ngoal m60 gd0 bi0 K: ℕ} {lns: NPs} {iw0: Ws} {cuts: List Cut}
    (hchk: zz95 sk0 M tg0 ngoal m60 gd0 bi0 K lns iw0 = true)
    (hL: ∀ p ∈ lns,zz46 sk0 p.1 (p.2 - 1))
    (hc: ∀ p ∈ cuts,zz46 p.xs p.d p.b)
    (hin: iw0 = mkInpw sk0 M tg0 lns)
    (hRoots: let p: Params:= ⟨M,tg0,ngoal,m60,gd0,bi0,K,sk0,lns,cuts⟩;
              ContextOK p → ∀ s ∈ p.states, ¬zz74 p K s) :
    zz46 sk0 M K:= by
  unfold zz95 at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hG0⟩,hbinit⟩,hK11⟩,hL_chk⟩,hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:= hchk
  have ht0: tg0 ≠ 0:= fun he => by simp [he] at ht0_b
  have ht1: tg0 ≠ M:= fun he => by simp [he] at ht1_b
  let ps0:= mkPairs M tg0 (List.range NM)
  have hP0: ∀ pq ∈ ps0,M.testBit pq.1 = true ∧ tg0.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ tg0.testBit pq.2 = false:= zz17 M tg0 (List.range NM)
  have lPr0: ∀ p ∈ lns,p.1 &&& M = p.1 ∧ tg0 &&& p.1 ≠ 0 ∧ tg0 &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tg0 &&& p.1) (p.2 - 1) (avM sk0 p.1):= by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:= hL_chk p hp
    have htp_eq: tg0 &&& p.1 = zz2 &&& p.1:= by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub, ?_, ?_,hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd: ∀ p ∈ lns,1 ≤ p.2 ∧ p.2 ≤ 31:= by
    intro p hp
    have hc:= hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs,hzs_le,S,hS_sub,hpor⟩:= zz122 hb
  let l:= iw0.filter (fun w => decide (w.tt ∈ S))
  have hl_sub: l ∈ iw0.sublists:= List.mem_sublists.mpr List.filter_sublist
  have hnL: (l.map W.tt).Nodup:= by
    have hsubl: (l.map W.tt).Sublist (iw0.map W.tt):= List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwL: ∀ w ∈ l,WWF M ps0 lns w:= fun w hw =>
    zz220 (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs: (l.map W.tt).toFinset = S:= by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av:= hS_sub hxS
      simp only [avM,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩:= List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor': livePor (bopM M) (uopM M) tg0 0 zs (l.map W.tt).toFinset:= hl_fs ▸ hpor
  have htr':= zz27 hpor'
  have hcard_l: l.length ≤ K + 1:= by
    have:= zz24 htr'
    rw [List.toFinset_card_of_nodup hnL,List.length_map] at this; omega
  have hbi:= zz94 K lns (by omega) hL_bnd
  have hsc:= zz213 hwL (by omega)
  have subB:= zz6 lns.length (zz26 K lns) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem: lns.getD idx (0,0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:= hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:= (hsc.2 idx hidx).2; omega)
  have hiL: LaneInv (avM sk0) lns K (bi0 - sumC l) l:= by
    rw [hbinit]
    refine ⟨subB.1,fun idx hidx => ?_⟩
    have hmem: lns.getD idx (0,0) ∈ lns:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:= lPr0 _ hmem
    have hlb:= hL_bnd _ hmem
    rw [subB.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl:= (hsc.2 idx hidx).2
    refine ⟨by omega,0,avM sk0 (lns.getD idx (0,0)).1,Finset.Subset.refl _, ?_,by omega⟩
    intro w hw
    have hw_inpw: w ∈ iw0:= (List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩:= List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm: w.tt &&& (lns.getD idx (0,0)).1 = u &&& (lns.getD idx (0,0)).1:= by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0: u &&& (lns.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1: u &&& (lns.getD idx (0,0)).1 = (lns.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l: (bi0 - sumC l) &&& gd0 = gd0:= by
    rw [hG0]; exact zz62 lPr0 hnL hwL hiL htr' hzs_le
  have hne: l.isEmpty = false:= by
    cases hl: l
    · exfalso
      have h1:= zz35 hP0 hwL htr'
      rw [hl,zz80] at h1
      have hp_pos: 0 < ps0.length:= by
        have hpos: ∃ b < NM,M.testBit b = true ∧ tg0.testBit b = true:= by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,zz39] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg: ∃ b < NM,M.testBit b = true ∧ tg0.testBit b = false:= by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · have htb: tg0.testBit b = true:= by
                cases h: tg0.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,zz39] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩:= hpos
        obtain ⟨q,hq1,hq2,hq3⟩:= hneg
        have hmem: (p,q) ∈ ps0:= by
          simp only [ps0,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow: 1 < 2 ^ ps0.length:= Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok: okRoot m60 gd0 bi0 K l = true:= by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen: Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact zz35 hP0 hwL htr'
      · simp only [Bool.not_true]; exact zz49 hP0 hnL hwL htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact zz72 hP0 hnL hwL htr' hzs_le h
      · rfl
  have hl_root: l ∈ iw0.sublists.filter (okRoot m60 gd0 bi0 K):= List.mem_filter.mpr ⟨hl_sub,hok⟩
  let p: Params:= ⟨M,tg0,ngoal,m60,gd0,bi0,K,sk0,lns,cuts⟩
  have ctx: ContextOK p:= ⟨ht_eq,ht0,ht1,hngoal,hm60,hG0,lPr0⟩
  by_cases hit: p.hit l = true
  · obtain ⟨c,hm,ho⟩:= List.any_eq_true.mp hit
    exact zz277 (hc c hm) (zz204 ho) zs (ht_eq ▸ htr') hzs_le
  · have hm: l ∈ p.roots:= by
      change l ∈ (mkInpw sk0 M tg0 lns).sublists.filter _
      rwa [← hin]
    have hf: l ∈ p.roots.filter (fun v => !p.hit v):= List.mem_filter.mpr ⟨hm,by simpa using hit⟩
    have hs: (⟨0,bi0 - sumC l,l⟩: St) ∈ p.states:= List.mem_map.mpr ⟨l,hf,rfl⟩
    exact hRoots ctx _ hs ⟨zs,hzs_le,hnL,hwL,hiL,hpor'⟩

theorem zz313 {rc st k: Nat} {ls: NPs} {cs: List (Nat × Nat × Nat)}
    (hl: ∀ p ∈ ls,B p.1 (st &&& p.1) (p.2-1))
    (hc: ∀ p ∈ cs,B p.1 p.2.1 p.2.2)
    (hw: ls.all (fun z => decide (weq st z.1)) = true)
    (hi: (params rc st k ls cs).init = true)
    (hr: let p:= params rc st k ls cs; ContextOK p → ∀ s ∈ p.states, ¬zz74 p k s): B rc st k:= by
  apply zz261 (hchk:= hi) (hin:= rfl) (hRoots:= hr)
  · intro p hp
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hp
    have e:= of_decide_eq_true (List.all_eq_true.mp hw q hq)
    unfold weq at e
    change ¬ build _ _ _ _ (avM (zz22 st) (box q.1))
    rw [e]; exact hl q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hp
    exact hc q hq

abbrev DownBit (w p q: Nat):= w.testBit p = true ∧ w.testBit q = false
inductive Hue where
  | up | dn | key
  deriving DecidableEq
abbrev Colors:= Nat → Hue
theorem diffDir {w p q: Nat} (h: DownBit w p q): w.testBit p ≠ w.testBit q:= by simp [h.1,h.2]

inductive Weave (M T: Nat): Nat → Multiset Nat → Prop where
  | done {s}: Weave M T s {T}
  | join {k a b z r}: z ∈ bopM M a b → z ≠ a → z ≠ b → Weave M T k (z ::ₘ r) → Weave M T k (a ::ₘ b ::ₘ r)
  | flip {k a z r}: z ∈ uopM M a → Weave M T k (z ::ₘ r) → Weave M T (k+1) (a ::ₘ r)
  | fork {k a r}: Weave M T k (a ::ₘ a ::ₘ r) → Weave M T (k+1) (a ::ₘ r)

theorem Weave.stretch {M T k: Nat} {s: Multiset Nat} (h: Weave M T k s) (j: Nat): Weave M T (k+j) s:= by
  induction h with
  | done => exact .done
  | join op a b _ ih => exact .join op a b ih
  | flip op _ ih => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using Weave.flip op ih
  | fork _ ih => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using Weave.fork ih

theorem Weave.weaken {M T k n: Nat} {s: Multiset Nat} (h: Weave M T k s) (le: k ≤ n): Weave M T n s:= by
  obtain ⟨j,rfl⟩:= Nat.exists_eq_add_of_le le; exact h.stretch j

theorem Weave.copyMem {M T k a: Nat} {s: Multiset Nat} (ha: a ∈ s) (h: Weave M T k (a ::ₘ s)): Weave M T (k+1) s:= by
  obtain ⟨r,rfl⟩:= Multiset.exists_cons_of_mem ha; exact .fork h

theorem Weave.copies {M T k: Nat} {s x: Multiset Nat} (ha: ∀ a ∈ x,a ∈ s) (h: Weave M T k (x+s)): Weave M T (k+x.card) s:= by
  induction x using Multiset.induction_on generalizing k with
  | empty => simpa using h
  | cons a xs ih =>
    have hin: a ∈ xs+s:= Multiset.mem_add.mpr (Or.inr (ha a (by simp)))
    have hh:= Weave.copyMem hin (by simpa only [Multiset.cons_add] using h)
    have r:= ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz)) hh
    simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using r

theorem zz269 (a b: Nf): a.val+b.val = (a ∩ b).val+(a ∪ b).val:= by
  ext i
  by_cases ha: i ∈ a <;> by_cases hb: i ∈ b <;> simp [Multiset.count_add,ha,hb]

theorem zz217 {M T k: Nat} {a b: Nf} (h: Weave M T k (a.val+b.val)): Weave M T (k+(a ∩ b).card) (a ∪ b).val:= by
  rw [zz269] at h; apply Weave.copies _ h
  intro x hx; exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hx).1)

theorem toWeave {M T: Nat} {zs: Ns} {s: Nf} (h: zz9 (bopM M) (uopM M) T zs s)
    {k: Nat} (hk: zs.length+1 ≤ s.card+k): Weave M T k s.val:= by
  induction zs generalizing s k with
  | nil => change s = {T} at h; subst s; exact .done
  | cons z zs ih =>
    obtain ⟨_,⟨A,r,hok,hout,rfl,rfl⟩,tail⟩:= h
    have hz: z ∉ r:= fun j => hout (Finset.mem_union_right _ j)
    have ch:= Finset.card_insert_of_notMem hz
    have low:= zz24 tail
    let j:= zs.length+1 - (insert z r).card
    have eq: (insert z r).card+j=zs.length+1:= by dsimp [j]; omega
    have hl:= ih tail (k:=j) (by omega)
    rw [Finset.insert_val_of_notMem hz] at hl
    have hi:= Finset.card_union_add_card_inter A r
    simp only [List.length_cons] at hk
    rcases hok with ⟨a,b,ab,rfl,op⟩ | ⟨a,rfl,op⟩
    · have hza: z ≠ a:= by intro e; subst z; apply hout; simp
      have hzb: z ≠ b:= by intro e; subst z; apply hout; simp
      have w: Weave M T j (({a,b}: Nf).val+r.val):= by
        simpa [Finset.insert_val_of_notMem (show a ∉ ({b}: Nf) by simpa using ab)] using Weave.join op hza hzb hl
      apply (zz217 w).weaken
      rw [show ({a,b}: Nf).card = 2 by simp [ab]] at hi; omega
    · have w: Weave M T (j+1) (({a}: Nf).val+r.val):= by simpa using Weave.flip op hl
      apply (zz217 w).weaken
      simp only [Finset.card_singleton] at hi; omega

abbrev DiffAt (w: Nat) (a: Nat × Nat):= w.testBit a.1 ≠ w.testBit a.2
abbrev Need (ps: NPs) (b: Nat → Nat) (U A: Nf) (x: Nat):=
  ∀ a ∈ ps,DiffAt x a ∨ ∃ i ∈ U,i ∉ A ∧ DiffAt (b i) a

inductive zz13 (M: Nat) (b: Nat → Nat): Nf → Nat → Prop where
  | leaf (i: Nat): zz13 M b {i} (b i)
  | branch {A B a c z}: zz13 M b A a → zz13 M b B c → Disjoint A B →
      z ∈ bopM M a c → z ≠ a → z ≠ c → zz13 M b (A ∪ B) z

theorem zz13.sep {M: Nat} {b: Nat → Nat} {A: Nf} {w: Nat} (h: zz13 M b A w)
    (d: Nat × Nat) (hd: DiffAt w d): ∃ i ∈ A,DiffAt (b i) d:= by
  induction h with
  | leaf i => exact ⟨i,by simp,hd⟩
  | @branch X Y u v z _ _ _ op _ _ il ir =>
    rcases zz158 M d.1 d.2 u v z op hd with a|a
    · obtain ⟨i,hi,hh⟩:= il a; exact ⟨i,Finset.mem_union_left _ hi,hh⟩
    · obtain ⟨i,hi,hh⟩:= ir a; exact ⟨i,Finset.mem_union_right _ hi,hh⟩

theorem zz134 {A B: Nf} (hd: Disjoint A B): (A ∪ B).val = A.val+B.val:= by
  rw [zz269,Finset.disjoint_iff_inter_eq_empty.mp hd]; simp

theorem zz13.replay {M T: Nat} {b: Nat → Nat} {A: Nf} {w: Nat} (h: zz13 M b A w)
    {k: Nat} {r: Multiset Nat} (q: Weave M T k (w ::ₘ r)): Weave M T k (A.val.map b+r):= by
  induction h generalizing r with
  | leaf i => simpa using q
  | @branch X Y a c z _ _ hd op na nb il ir =>
    rw [zz134 hd,Multiset.map_add,add_assoc]
    have t:= il (Weave.join op na nb q)
    have t': Weave M T k (c ::ₘ (X.val.map b + r)):= by simpa [Multiset.add_cons] using t
    simpa [add_comm,add_assoc,add_left_comm] using ir t'

structure StemCover (M: Nat) (ps: NPs) (b: Nat → Nat) (U: Nf) (E: Nf → Nat → Prop): Prop where
  leaf: ∀ i ∈ U,E {i} (b i)
  branch: ∀ {A B a c z},E A a → E B c → Disjoint A B → z ∈ bopM M a c → z ≠ a → z ≠ c → Need ps b U (A ∪ B) z → E (A ∪ B) z

theorem zz13.cover {M: Nat} {ps: NPs} {b: Nat → Nat} {U A: Nf} {x: Nat}
    {E: Nf → Nat → Prop} (cat: StemCover M ps b U E) (h: zz13 M b A x) (sub: A ⊆ U) (need: Need ps b U A x): E A x:= by
  induction h with
  | leaf i => exact cat.leaf i (sub (by simp))
  | @branch A B a c z pl pr hd op na nb il ir =>
    have al: A ⊆ U:= fun _ h => sub (Finset.mem_union_left _ h)
    have br: B ⊆ U:= fun _ h => sub (Finset.mem_union_right _ h)
    apply cat.branch (il al ?_) (ir br ?_) hd op na nb need
    · intro d hm; rcases need d hm with hz | ⟨i,hi,hn,hv⟩
      · rcases zz158 M d.1 d.2 a c z op hz with h|h; exact Or.inl h
        obtain ⟨i,hi,hx⟩:= pr.sep _ h; exact Or.inr ⟨i,br hi,fun l => Finset.disjoint_left.mp hd l hi,hx⟩
      · exact Or.inr ⟨i,hi,fun hh => hn (Finset.mem_union_left _ hh),hv⟩
    · intro d hm; rcases need d hm with hz | ⟨i,hi,hn,hv⟩
      · rcases zz158 M d.1 d.2 a c z op hz with h|h
        · obtain ⟨i,hi,hx⟩:= pl.sep _ h; exact Or.inr ⟨i,al hi,fun r => Finset.disjoint_left.mp hd hi r,hx⟩
        · exact Or.inl h
      · exact Or.inr ⟨i,hi,fun hh => hn (Finset.mem_union_right _ hh),hv⟩

theorem Weave.sep {M T k: Nat} {s: Multiset Nat} (h: Weave M T k s) {d: Nat × Nat}
    (hm: M.testBit d.1 = true ∧ M.testBit d.2 = true) (ht: DiffAt T d): ∃ w ∈ s,DiffAt w d:= by
  induction h with
  | done => exact ⟨T,by simp,ht⟩
  | @join _ a b z r op _ _ _ ih =>
    obtain ⟨w,hw,hh⟩:= ih; rcases Multiset.mem_cons.mp hw with rfl | hr
    · rcases zz158 M d.1 d.2 a b _ op hh with h|h; exact ⟨a,by simp,h⟩; exact ⟨b,by simp,h⟩
    · exact ⟨w,by simp [hr],hh⟩
  | @flip _ a z r op _ ih =>
    obtain ⟨w,hw,hh⟩:= ih; rcases Multiset.mem_cons.mp hw with rfl | hr
    · exact ⟨a,by simp,zz183 M d.1 d.2 hm.1 hm.2 a _ op hh⟩
    · exact ⟨w,by simp [hr],hh⟩
  | fork _ ih => obtain ⟨w,hw,hh⟩:= ih; exact ⟨w,by simpa using hw,hh⟩

structure Piece where
  ids: Nf
  val: Nat
  deriving DecidableEq

def atoms (fr: Multiset Piece): Multiset Nat:= fr.bind (fun p => p.ids.val)
@[simp] theorem atoms_empty: atoms 0 = 0:= by simp [atoms]
@[simp] theorem atoms_next (p: Piece) (fr: Multiset Piece): atoms (p ::ₘ fr) = p.ids.val+atoms fr:= by simp [atoms]

theorem zz172 {M T k: Nat} {b: Nat → Nat} {fr: Multiset Piece} (ok: ∀ p ∈ fr,zz13 M b p.ids p.val)
    {s: Multiset Nat} (h: Weave M T k (fr.map Piece.val + s)): Weave M T k ((atoms fr).map b + s):= by
  induction fr using Multiset.induction_on generalizing s with
  | empty => simpa using h
  | cons p fr ih =>
    have hp:= ok p (by simp)
    have h': Weave M T k (p.val ::ₘ (fr.map Piece.val+s)):= by simpa using h
    have hl:= hp.replay h'
    have h'': Weave M T k (fr.map Piece.val+(p.ids.val.map b+s)):= by simpa [add_comm,add_left_comm,add_assoc] using hl
    have hz:= ih (fun q hq => ok q (Multiset.mem_cons_of_mem hq)) h''
    simpa [add_comm,add_left_comm,add_assoc] using hz

theorem zz107 {fr: Multiset Piece} {s: Multiset Nat} {w: Nat} (h: fr.map Piece.val = w ::ₘ s) :
    ∃ p fr',fr = p ::ₘ fr' ∧ p.val = w ∧ fr'.map Piece.val = s:= by
  have hw: w ∈ fr.map Piece.val:= h ▸ Multiset.mem_cons_self ..
  obtain ⟨p,hp,rfl⟩:= Multiset.mem_map.mp hw
  obtain ⟨f,rfl⟩:= Multiset.exists_cons_of_mem hp
  exact ⟨p,f,rfl,rfl,by simpa using h⟩

theorem zz36 {U: Nf} {p: Piece} {fr: Multiset Piece} (h: atoms (p ::ₘ fr) = U.val) :
    p.ids ⊆ U ∧ atoms fr = (U \ p.ids).val:= by
  rw [atoms_next] at h
  have hs: p.ids ⊆ U:= by intro i hi; change i ∈ U.val; rw [← h]; exact Multiset.mem_add.mpr (Or.inl hi)
  refine ⟨hs,?_⟩
  have hd: Disjoint p.ids (U \ p.ids):= Finset.disjoint_left.mpr (fun _ x y => (Finset.mem_sdiff.mp y).2 x)
  have hu: p.ids ∪ (U \ p.ids) = U:= by
    ext i; simp only [Finset.mem_union,Finset.mem_sdiff]; by_cases hi: i ∈ p.ids
    · simp [hi,hs hi]
    · simp [hi]
  apply add_left_cancel (a:=p.ids.val); rw [h,← zz134 hd,hu]

abbrev Admissible (M T: Nat) (ps: NPs):= ∀ d ∈ ps,
  M.testBit d.1 = true ∧ M.testBit d.2 = true ∧ DiffAt T d

theorem zz202 {M T k: Nat} {b: Nat → Nat} {U: Nf} {p: Piece} {fr: Multiset Piece} {ps: NPs}
    (obs: Admissible M T ps) (ok: ∀ q ∈ fr,zz13 M b q.ids q.val)
    (part: atoms (p ::ₘ fr) = U.val) (w: Weave M T k (p.val ::ₘ fr.map Piece.val)): Need ps b U p.ids p.val:= by
  have sub:= (zz36 part).2
  intro d hd; have ob:= obs d hd
  obtain ⟨x,hx,he⟩:= w.sep ⟨ob.1,ob.2.1⟩ ob.2.2
  rcases Multiset.mem_cons.mp hx with rfl | hm
  · exact Or.inl he
  · obtain ⟨q,hq,rfl⟩:= Multiset.mem_map.mp hm
    obtain ⟨i,hi,hh⟩:= (ok _ hq).sep d he
    have hi0: i ∈ atoms fr:= Multiset.mem_bind.mpr ⟨q,hq,hi⟩
    rw [sub] at hi0
    exact Or.inr ⟨i,(Finset.mem_sdiff.mp hi0).1,(Finset.mem_sdiff.mp hi0).2,hh⟩

abbrev RawStock (b: Nat → Nat) (U A: Nf):= (U \ A).val.map b

structure RuleData (M T: Nat) (ps: NPs) (b: Nat → Nat) (U: Nf)
    (s: Nat) (E: Nf → Nat → Prop): Prop where
  cover: StemCover M ps b U E
  nohit: ∀ {A},A ⊆ U → zz13 M b A T → ¬ E A T
  nonot: 0 < s → ∀ {A x},A ⊆ U → zz13 M b A x → E A x → ∀ z ∈ uopM M x, ¬ Weave M T (s-1) (z ::ₘ RawStock b U A)
  nocopy: 0 < s → ∀ {A x},A ⊆ U → zz13 M b A x → E A x → ¬ Weave M T (s-1) (x ::ₘ x ::ₘ RawStock b U A)

set_option maxHeartbeats 0 in
theorem zz287 {M T: Nat} {ps: NPs} {b: Nat → Nat} {U: Nf} {s: Nat} {E: Nf → Nat → Prop}
    (obs: Admissible M T ps) (rd: RuleData M T ps b U s E) {k: Nat} {xs: Multiset Nat} (w: Weave M T k xs) (le: k ≤ s)
    (fr: Multiset Piece) (eq: fr.map Piece.val = xs) (part: atoms fr = U.val)
    (ok: ∀ p ∈ fr,zz13 M b p.ids p.val): False:= by
  induction w generalizing fr with
  | done =>
    obtain ⟨p,f,rfl,hv,hf⟩:= zz107 (s:=0) (by simpa using eq)
    have need:= zz202 obs (fun q hq => ok q (Multiset.mem_cons_of_mem hq)) part (k:=0) (by rw [hv,hf]; exact .done)
    exact rd.nohit (zz36 part).1 (hv ▸ ok p (by simp)) (hv ▸ (ok p (by simp)).cover rd.cover (zz36 part).1 need)
  | @join lk a c z r op na nc tail ih =>
    obtain ⟨p,f,rfl,pa,hf⟩:= zz107 eq
    obtain ⟨q,g,rfl,qc,hg⟩:= zz107 hf
    obtain ⟨psub,hg0⟩:= zz36 part
    obtain ⟨qsub,_⟩:= zz36 hg0
    have hd: Disjoint p.ids q.ids:= Finset.disjoint_left.mpr (fun _ hp hq => (Finset.mem_sdiff.mp (qsub hq)).2 hp)
    let t: Piece:= ⟨p.ids ∪ q.ids,z⟩
    refine ih le (t ::ₘ g) (by simp [t,hg]) ?_ ?_
    · simpa only [atoms_next,t,zz134 hd,add_assoc] using part
    · intro u hu; rcases Multiset.mem_cons.mp hu with rfl | hm
      · apply zz13.branch (a:=a) (c:=c)
        · rw [←pa]; exact ok p (by simp)
        · rw [←qc]; exact ok q (by simp)
        · exact hd
        · exact op
        · exact na
        · exact nc
      · exact ok u (by simp [hm])
  | @flip lk a z r op tail ih =>
    obtain ⟨p,f,rfl,pa,hf⟩:= zz107 eq
    have good:= fun q hq => ok q (Multiset.mem_cons_of_mem hq)
    have hwhole: Weave M T (lk+1) (p.val ::ₘ f.map Piece.val):= by rw [pa,hf]; exact .flip op tail
    have haveP:= (ok p (by simp)).cover rd.cover (zz36 part).1 (zz202 obs good part hwhole)
    have rep:= zz172 (T:=T) good (s:={z}) (k:=lk) (by rw [hf,add_comm]; simpa using tail)
    have q:= rd.nonot (by omega) (zz36 part).1 (ok p (by simp)) haveP z (pa ▸ op)
    apply q; apply Weave.weaken (k:=lk) _ (by omega)
    rw [add_comm] at rep; simpa [RawStock,(zz36 part).2] using rep
  | @fork lk a r tail ih =>
    obtain ⟨p,f,rfl,pa,hf⟩:= zz107 eq
    have good:= fun q hq => ok q (Multiset.mem_cons_of_mem hq)
    have hwhole: Weave M T (lk+1) (p.val ::ₘ f.map Piece.val):= by rw [pa,hf]; exact .fork tail
    have haveP:= (ok p (by simp)).cover rd.cover (zz36 part).1 (zz202 obs good part hwhole)
    have rep:= zz172 (T:=T) good (s:=a ::ₘ ({a}: Multiset Nat)) (k:=lk) (by rw [hf,add_comm]; simpa using tail)
    apply rd.nocopy (by omega) (zz36 part).1 (ok p (by simp)) haveP; apply Weave.weaken (k:=lk) _ (by omega)
    rw [add_comm] at rep; simpa [RawStock,pa,(zz36 part).2] using rep

def zz148 (b: Nat → Nat) (i: Nat): Piece:= ⟨{i},b i⟩

theorem zz307 (b: Nat → Nat) (v: Multiset Nat): atoms (v.map (zz148 b)) = v:= by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons a r ih => simp [zz148,ih,atoms_next]

theorem zz139 {M T: Nat} {ps: NPs} {b: Nat → Nat} {U: Nf} {s: Nat} {E: Nf → Nat → Prop}
    (obs: Admissible M T ps) (rd: RuleData M T ps b U s E): ¬ Weave M T s (U.val.map b):= by
  intro w
  apply zz287 obs rd w (Nat.le_refl _) (U.val.map (zz148 b)) (by simp [Multiset.map_map,Function.comp_def,zz148]) (zz307 ..)
  intro p hp; obtain ⟨i,_,rfl⟩:= Multiset.mem_map.mp hp; exact .leaf i

abbrev Tagged:= Nat × Hue
abbrev Chosen (c: Hue) (g: Multiset Tagged) (p q: Nat):= ∃ x ∈ g,x.2 = c ∧ DownBit x.1 p q
abbrev ChSign (g: Multiset Tagged) (p q: Nat):= Chosen .up g p q ∨ Chosen .dn g q p
abbrev BagSigns (ps: NPs) (s: Multiset Nat):= ∃ g: Multiset Tagged,g.map Prod.fst = s ∧ ∀ d ∈ ps,ChSign g d.1 d.2
abbrev BagTwo (M: Nat) (ps: NPs) (s: Multiset Nat):= ∃ (g: Multiset Tagged) (v: Nat),g.map Prod.fst = s ∧
  (∀ p q,M.testBit p = true → M.testBit q = true → DownBit v p q → Chosen .key g p q) ∧
  (∀ d ∈ ps,v.testBit d.1 ≠ v.testBit d.2 ∨ ChSign g d.1 d.2)

theorem takeTag {g: Multiset Tagged} {s: Multiset Nat} {w: Nat} (h: g.map Prod.fst = w ::ₘ s) :
    ∃ c f,g = (w,c) ::ₘ f ∧ f.map Prod.fst = s:= by
  have hw: w ∈ g.map Prod.fst:= h ▸ Multiset.mem_cons_self ..
  obtain ⟨⟨a,c⟩,hp,rfl⟩:= Multiset.mem_map.mp hw
  obtain ⟨f,rfl⟩:= Multiset.exists_cons_of_mem hp
  exact ⟨c,f,rfl,by simpa using h⟩

theorem zz150 {M a b z p q: Nat} {g: Multiset Tagged} {c d: Hue} (op: z ∈ bopM M a b)
    (h: Chosen c ((z,d) ::ₘ g) p q): Chosen c ((a,d) ::ₘ (b,d) ::ₘ g) p q:= by
  obtain ⟨v,hv,hh,hd⟩:= h
  rcases Multiset.mem_cons.mp hv with rfl | hm
  · rcases zz66 M p q a b z op hd with h|h; exact ⟨(a,d),by simp,hh,h⟩; exact ⟨(b,d),Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..),hh,h⟩
  · exact ⟨v,by simp [hm],hh,hd⟩

theorem Weave.mono {M T k: Nat} {s: Multiset Nat} (w: Weave M T k s) (h: k = 0)
    {p q: Nat} (hd: DownBit T p q): ∃ a ∈ s,DownBit a p q:= by
  induction w with
  | done => exact ⟨T,by simp,hd⟩
  | @join _ a b z r op _ _ _ ih =>
    obtain ⟨x,hx,he⟩:= ih h; rcases Multiset.mem_cons.mp hx with rfl | hh
    · rcases zz66 M p q a b _ op he with j|j; exact ⟨a,by simp,j⟩; exact ⟨b,by simp,j⟩
    · exact ⟨x,by simp [hh],he⟩
  | flip => omega
  | fork => omega

def asUp (xs: Multiset Nat): Multiset Tagged:= xs.map fun w => (w,.up)
@[simp] theorem asUp_back (xs: Multiset Nat): (asUp xs).map Prod.fst = xs:= by simp [asUp,Multiset.map_map,Function.comp_def]

theorem Weave.uni {M T k: Nat} {s: Multiset Nat} {ps: NPs} (w: Weave M T k s)
    (hp: ∀ a ∈ ps,M.testBit a.1 = true ∧ T.testBit a.1 = true ∧ M.testBit a.2 = true ∧ T.testBit a.2 = false)
    (h: k ≤ 1): BagSigns ps s:= by
  induction w with
  | done => exact ⟨asUp _,asUp_back _,fun d hd => Or.inl ⟨(T,.up),by simp [asUp],rfl,(hp d hd).2.1,(hp d hd).2.2.2⟩⟩
  | @join _ a b z r op _ _ _ ih =>
    obtain ⟨g,eg,cover⟩:= ih h
    obtain ⟨c,f,rfl,ef⟩:= takeTag eg
    exact ⟨(a,c) ::ₘ (b,c) ::ₘ f,by simp [ef],fun d hd => (cover d hd).imp (zz150 op) (zz150 op)⟩
  | @fork j a r tail ih =>
    refine ⟨asUp _,asUp_back _,?_⟩
    intro d hd; have dd:= hp d hd; obtain ⟨x,hx,hxv⟩:= tail.mono (by omega) ⟨dd.2.1,dd.2.2.2⟩
    have hx': x ∈ a ::ₘ r:= by simpa using hx
    exact Or.inl ⟨(x,.up),Multiset.mem_map.mpr ⟨x,hx',rfl⟩,rfl,hxv⟩
  | @flip j a z r op tail ih =>
    refine ⟨(a,.dn) ::ₘ asUp r,by simp,?_⟩
    intro d hd; have dd:= hp d hd; obtain ⟨x,hx,hxv⟩:= tail.mono (by omega) ⟨dd.2.1,dd.2.2.2⟩
    rcases Multiset.mem_cons.mp hx with rfl | hr
    · have eq:= (Finset.mem_singleton.mp (Finset.mem_filter.mp op).1)
      rw [eq] at hxv; simp [DownBit,Nat.testBit_xor,dd.1,dd.2.2.1] at hxv
      exact Or.inr ⟨(a,.dn),by simp,rfl,hxv.2,hxv.1⟩
    · exact Or.inl ⟨(x,.up),Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨x,hr,rfl⟩),rfl,hxv⟩

theorem zz288 {M: Nat} {ps: NPs} {s: Multiset Nat} (u: BagSigns ps s): BagTwo M ps s:= by
  obtain ⟨g,eg,hh⟩:= u; exact ⟨g,0,eg,fun p q _ _ hd => by simp [DownBit] at hd,fun d hd => Or.inr (hh d hd)⟩

theorem Weave.two {M T k: Nat} {s: Multiset Nat} {ps: NPs} (w: Weave M T k s)
    (hp: ∀ a ∈ ps,M.testBit a.1 = true ∧ T.testBit a.1 = true ∧ M.testBit a.2 = true ∧ T.testBit a.2 = false)
    (h: k ≤ 2): BagTwo M ps s:= by
  induction w with
  | done => exact zz288 ((Weave.done (M:=M) (T:=T) (s:=0)).uni hp (by decide))
  | @join _ a b z r op _ _ _ ih =>
    obtain ⟨g,v,eg,hm,ho⟩:= ih h
    obtain ⟨c,f,rfl,ef⟩:= takeTag eg
    refine ⟨(a,c) ::ₘ (b,c) ::ₘ f,v,by simp [ef],fun p q u j d => zz150 op (hm p q u j d),?_⟩
    exact fun d hd => (ho d hd).imp id (fun e => e.imp (zz150 op) (zz150 op))
  | @flip j a z r op tail ih =>
    obtain ⟨g,eg,ho⟩:= tail.uni hp (by omega)
    obtain ⟨c,f,rfl,ef⟩:= takeTag eg
    refine ⟨(a,.key) ::ₘ f,a,by simp [ef],fun p q _ _ d => ⟨_,Multiset.mem_cons_self ..,rfl,d⟩,?_⟩
    intro d hd; have dm:= hp d hd
    rcases ho d hd with ⟨x,hx,hc,hw⟩ | ⟨x,hx,hc,hw⟩ <;> rcases Multiset.mem_cons.mp hx with rfl|hx
    · exact Or.inl (zz183 M d.1 d.2 dm.1 dm.2.2.1 a _ op (diffDir hw))
    · exact Or.inr (Or.inl ⟨x,Multiset.mem_cons_of_mem hx,hc,hw⟩)
    · exact Or.inl (Ne.symm (zz183 M d.2 d.1 dm.2.2.1 dm.1 a _ op (diffDir hw)))
    · exact Or.inr (Or.inr ⟨x,Multiset.mem_cons_of_mem hx,hc,hw⟩)
  | @fork j a r tail ih =>
    obtain ⟨g,eg,ho⟩:= tail.uni hp (by omega)
    obtain ⟨c,f,rfl,ef⟩:= takeTag eg
    obtain ⟨b,v,rfl,ev⟩:= takeTag ef
    refine ⟨(a,.key) ::ₘ v,a,by simp [ev],fun p q _ _ d => ⟨_,Multiset.mem_cons_self ..,rfl,d⟩,?_⟩
    intro d hd
    rcases ho d hd with ⟨x,hx,hc,hw⟩ | ⟨x,hx,hc,hw⟩ <;> rcases Multiset.mem_cons.mp hx with rfl|hx
    · exact Or.inl (diffDir hw)
    · rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact Or.inl (diffDir hw)
      · exact Or.inr (Or.inl ⟨x,Multiset.mem_cons_of_mem hx,hc,hw⟩)
    · exact Or.inl (Ne.symm (diffDir hw))
    · rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact Or.inl (Ne.symm (diffDir hw))
      · exact Or.inr (Or.inr ⟨x,Multiset.mem_cons_of_mem hx,hc,hw⟩)

abbrev BitLE (a b: Nat):= ∀ i,a.testBit i = true → b.testBit i = true

def bands: Nat → Nat
  | 0 => 0
  | k+1 => 1 ||| (bands k <<< 36)
def slab: Ns → Nat
  | [] => 0
  | w::ws => (w &&& 0xfffffffff) ||| (slab ws <<< 36)
def stripe (c: Hue): List Tagged → Nat
  | [] => 0
  | a::r => (if a.2 = c then 1 else 0) ||| (stripe c r <<< 36)

theorem bandBit (n j: Nat) (hj: j < n): (bands n).testBit (36*j) = true:= by
  induction n generalizing j with
  | zero => omega
  | succ n ih => cases j with
    | zero => simp [bands]
    | succ j => simp [bands,Nat.testBit_shiftLeft,Nat.mul_succ,ih j (by omega)]

theorem zz208 (n i: Nat) (h: (bands n).testBit i = true): ∃ j < n,i = 36*j:= by
  induction n generalizing i with
  | zero => simp [bands] at h
  | succ n ih =>
    have one: (1: Nat).testBit i = decide (i = 0):= by change (2^0: Nat).testBit i = _; rw [Nat.testBit_two_pow]; simp [eq_comm]
    simp only [bands,Nat.testBit_lor,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,one,decide_eq_true_eq] at h
    rcases h with rfl | ⟨hl,hh⟩
    · exact ⟨0,by omega,rfl⟩
    · obtain ⟨j,hj,h0⟩:= ih _ hh; exact ⟨j+1,by omega,by omega⟩

theorem slabBit (ws: Ns) (j p: Nat) (hj: j < ws.length) (hp: p < 36) :
    (slab ws).testBit (36*j+p) = ws[j].testBit p:= by
  induction ws generalizing j with
  | nil => simp at hj
  | cons w r ih => cases j with
    | zero => have hm: (0xfffffffff: Nat).testBit p = true:= by change (2^36-1: Nat).testBit p = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hp
              simp [slab,Nat.testBit_shiftLeft,hm,Nat.not_le.mpr hp]
    | succ j =>
      have lo: 36 ≤ 36*(j+1)+p:= by omega
      have hm: (0xfffffffff: Nat).testBit (36*(j+1)+p) = false:= by change (2^36-1: Nat).testBit _ = false; rw [Nat.testBit_two_pow_sub_one]; simp only [decide_eq_false_iff_not]; omega
      have sub: 36*(j+1)+p-36 = 36*j+p:= by omega
      simp [slab,Nat.testBit_shiftLeft,hm,lo,sub,ih j (by simpa using hj)]

theorem zz79 (g: List Tagged) (c: Hue) (i: Nat): (stripe c g).testBit i = true ↔
    ∃ (j: Nat) (hj: j < g.length),i = 36*j ∧ g[j].2 = c:= by
  induction g generalizing i with
  | nil => simp [stripe]
  | cons a r ih =>
    have base: ((if a.2 = c then 1 else 0): Nat).testBit i = true ↔ i = 0 ∧ a.2 = c:= by
      have one: (1: Nat).testBit i = decide (i = 0):= by change (2^0: Nat).testBit i = _; rw [Nat.testBit_two_pow]; simp [eq_comm]
      split <;> simp_all [one]
    simp only [stripe,Nat.testBit_lor,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,base,ih]
    constructor
    · rintro (⟨rfl,hh⟩ | ⟨hl,j,hj,h0,hh⟩)
      · exact ⟨0,by simp,rfl,hh⟩
      · exact ⟨j+1,by simpa using hj,by omega,hh⟩
    · rintro ⟨j,hj,rfl,hh⟩; cases j with
      | zero => exact Or.inl ⟨rfl,hh⟩
      | succ j => exact Or.inr ⟨by omega,j,by simpa using hj,by omega,hh⟩

def sample (b u p: Nat):= (b >>> p) &&& u
def delta (b u p q: Nat):= let x:= sample b u p; x &&& (x ^^^ sample b u q)

theorem zz186 (ws: Ns) (i p q: Nat) (hi: i < ws.length) (hp: p < 36) (hq: q < 36) :
    (delta (slab ws) (bands ws.length) p q).testBit (36*i) = (ws[i].testBit p && !ws[i].testBit q):= by
  simp only [delta,sample,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight,bandBit _ _ hi,Bool.and_true]
  rw [Nat.add_comm p,Nat.add_comm q,slabBit ws i p hi hp,slabBit ws i q hi hq]
  cases ws[i].testBit p <;> cases ws[i].testBit q <;> rfl

structure Encoding (M T b u: Nat) where
  pos: Nat
  neg: Nat
  keys: Nat
  hidden: Nat
  psub: BitLE pos u
  nsub: BitLE neg u
  ksub: BitLE keys u
  covered: BitLE u (pos ||| neg ||| keys)
  pn: pos &&& neg = 0
  pk: pos &&& keys = 0
  nk: neg &&& keys = 0
  mono: ∀ p q,p < 36 → q < 36 → M.testBit p = true → M.testBit q = true → DownBit hidden p q → keys &&& delta b u p q ≠ 0
  out: ∀ p q,p < 36 → q < 36 → M.testBit p = true → M.testBit q = true → DownBit T p q →
    hidden.testBit p ≠ hidden.testBit q ∨ pos &&& delta b u p q ≠ 0 ∨ neg &&& delta b u q p ≠ 0

theorem zz306 (ws: Ns) (g: Multiset Tagged) (h: g.map Prod.fst = (ws: Multiset Nat)) :
    ∃ l: List Tagged,(l: Multiset Tagged) = g ∧ l.map Prod.fst = ws:= by
  induction ws generalizing g with
  | nil => have: g = 0:= by simpa using h
           exact ⟨[],this.symm,rfl⟩
  | cons w ws ih =>
    change g.map Prod.fst = w ::ₘ (ws: Multiset Nat) at h
    obtain ⟨c,f,rfl,hf⟩:= takeTag h
    obtain ⟨v,rfl,hv⟩:= ih f hf
    exact ⟨(w,c)::v,rfl,by simp [hv]⟩

theorem zz176 {M T: Nat} {ws: Ns} (ls: List Tagged) (v: Nat) (ml: ls.map Prod.fst = ws)
    (hv: ∀ p q,M.testBit p = true → M.testBit q = true → DownBit v p q → Chosen .key (ls: Multiset Tagged) p q)
    (ht: ∀ a ∈ mkPairs M T (List.range 36),v.testBit a.1 ≠ v.testBit a.2 ∨ ChSign (ls: Multiset Tagged) a.1 a.2) :
    ∃ e: Encoding M T (slab ws) (bands ws.length),e.keys = stripe .key ls ∧ e.neg = stripe .dn ls ∧ e.hidden = v:= by
  have ln: ls.length = ws.length:= by simpa using congrArg List.length ml
  have bound (c: Hue): BitLE (stripe c ls) (bands ws.length):= by
    intro i hi; obtain ⟨j,hj,rfl,_⟩:= (zz79 ..).mp hi; exact bandBit _ _ (by omega)
  have dis (c d: Hue) (ne: c ≠ d): stripe c ls &&& stripe d ls = 0:= by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_land,Nat.zero_testBit]
    cases h1: (stripe c ls).testBit i <;> cases h2: (stripe d ls).testBit i <;> try rfl
    obtain ⟨j,hj,ej,hc⟩:= (zz79 ..).mp h1; obtain ⟨k,hk,ek,hd⟩:= (zz79 ..).mp h2
    have e: j = k:= by omega
    subst k; exact False.elim (ne (hc.symm.trans hd))
  have mark (p q: Nat) (hp: p < 36) (hq: q < 36) (c: Hue) (hc: Chosen c (ls: Multiset Tagged) p q): stripe c ls &&& delta (slab ws) (bands ws.length) p q ≠ 0:= by
    obtain ⟨a,ha,eh,hb⟩:= hc; obtain ⟨j,hj,rfl⟩:= List.getElem_of_mem (by simpa using ha: a ∈ ls)
    have hj': j < ws.length:= by omega
    have he: ws[j] = ls[j].1:= by simp [← ml]
    have hh:= (zz79 ls c (36*j)).mpr ⟨j,hj,rfl,eh⟩
    intro e; have bb:= congrArg (fun x: Nat => x.testBit (36*j)) e
    simp [Nat.testBit_land,hh,zz186 ws j p q hj' hp hq,he,hb.1,hb.2] at bb
  refine ⟨⟨stripe .up ls,stripe .dn ls,stripe .key ls,v,bound _,bound _,bound _,?_,dis _ _ (by decide),dis _ _ (by decide),dis _ _ (by decide),?_,?_⟩,rfl,rfl,rfl⟩
  · intro i hi; obtain ⟨j,hj,rfl⟩:= zz208 _ _ hi; have jh: j < ls.length:= by omega
    simp only [Nat.testBit_lor,Bool.or_eq_true,zz79]
    cases e: ls[j].2 with
    | up => exact Or.inl (Or.inl ⟨j,jh,rfl,e⟩)
    | dn => exact Or.inl (Or.inr ⟨j,jh,rfl,e⟩)
    | key => exact Or.inr ⟨j,jh,rfl,e⟩
  · intro p q hp hq hm hn hd; exact mark p q hp hq _ (hv p q hm hn hd)
  · intro p q hp hq hm hn hd
    have eq: (p,q) ∈ mkPairs M T (List.range 36):= by
      simp only [mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp,hm,hd.1⟩,q,⟨hq,hn,hd.2⟩,rfl⟩
    rcases ht _ eq with he|po|ng; exact Or.inl he; exact Or.inr (Or.inl (mark p q hp hq _ po)); exact Or.inr (Or.inr (mark q p hq hp _ ng))

theorem zz310 {M T: Nat} {ws: Ns} (h: BagTwo M (mkPairs M T (List.range 36)) (ws: Multiset Nat)) :
    Nonempty (Encoding M T (slab ws) (bands ws.length)):= by
  obtain ⟨g,v,eg,hv,ht⟩:= h
  obtain ⟨ls,rfl,ml⟩:= zz306 ws g eg
  obtain ⟨e,_,_,_⟩:= zz176 ls v ml hv ht
  exact ⟨e⟩

structure Caps where
  p: Nat
  n: Nat
  k: Nat
abbrev Admits {M T b u: Nat} (e: Encoding M T b u) (c: Caps):= BitLE e.pos c.p ∧ BitLE e.neg c.n ∧ BitLE e.keys c.k

def zz61 (x y: Nat):= x ^^^ (x &&& y)
theorem zz231 {x y i: Nat}: (zz61 x y).testBit i = true ↔ x.testBit i = true ∧ y.testBit i = false:= by
  simp only [zz61,Nat.testBit_xor,Nat.testBit_land]; cases x.testBit i <;> cases y.testBit i <;> decide

theorem zz10 {x z y: Nat} (hx: BitLE x z) (ne: x &&& y = 0): BitLE x (zz61 z y):= by
  intro i hi; apply zz231.mpr; refine ⟨hx i hi,?_⟩
  have t:= congrArg (fun w: Nat => w.testBit i) ne; simpa [hi] using t

theorem zz112 {x y z: Nat} (h: BitLE x y) (hz: y &&& z = 0): x &&& z = 0:= by
  apply Nat.eq_of_testBit_eq; intro i
  have t:= congrArg (fun w: Nat => w.testBit i) hz
  cases e: x.testBit i with
  | false => simp [e]
  | true => simpa [e,h i e] using t

theorem noBit {x y i: Nat} (h: x &&& y = 0) (hh: x.testBit i = true): y.testBit i = false:= by
  have t:= congrArg (fun w: Nat => w.testBit i) h; simpa [hh] using t

theorem zz11 {x i: Nat} (h: x.testBit i = false): x &&& 2^i = 0:= by
  apply Nat.eq_of_testBit_eq; intro j; by_cases eq: j = i
  · subst j; simp [h]
  · simp [Nat.testBit_two_pow,eq,Ne.symm eq]

def zz201 (b u: Nat) (pq: Nat × Nat) (c: Caps): Caps:=
  stT (delta b u pq.1 pq.2) fun a => stT (delta b u pq.2 pq.1) fun d =>
  if Nat.beq a 0 then if d.isPowerOfTwo then ⟨zz61 c.p d,c.n,c.k⟩ else c
  else if Nat.beq d 0 && decide a.isPowerOfTwo then ⟨c.p,zz61 c.n a,c.k⟩ else c

theorem zz296 {M T b u: Nat} {e: Encoding M T b u} {c: Caps} {p q: Nat}
    (hp: p < 36) (hq: q < 36) (mp: M.testBit p = true) (mq: M.testBit q = true) (tg: DownBit T p q)
    (adm: Admits e c): Admits e (zz201 b u (p,q) c):= by
  have keydiff: e.hidden.testBit p ≠ e.hidden.testBit q → e.keys &&& delta b u p q ≠ 0 ∨ e.keys &&& delta b u q p ≠ 0:= by
    intro h; cases a: e.hidden.testBit p <;> cases d: e.hidden.testBit q
    · exact False.elim (h (a.trans d.symm))
    · exact Or.inr (e.mono q p hq hp mq mp ⟨d,a⟩)
    · exact Or.inl (e.mono p q hp hq mp mq ⟨a,d⟩)
    · exact False.elim (h (a.trans d.symm))
  have ou:= e.out p q hp hq mp mq tg
  simp only [zz201,stT_eq,Nat.beq_eq,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h; split
    · rename_i pow; obtain ⟨j,hj⟩:= pow
      have hb: e.pos.testBit j = false:= by
        by_contra hh0; have hh:= Bool.eq_true_of_not_eq_false hh0; have hn:= zz11 (noBit e.pn hh); have hk:= zz11 (noBit e.pk hh)
        rw [h,hj] at ou keydiff; simp only [Nat.and_zero,ne_eq,not_true_eq_false,false_or,hn,hk,or_false] at ou keydiff
        exact keydiff ou
      exact ⟨zz10 adm.1 (hj ▸ zz11 hb),adm.2⟩
    · exact adm
  · split
    · rename_i hh; obtain ⟨h,⟨j,hj⟩⟩:= hh
      have hb: e.neg.testBit j = false:= by
        by_contra hn0; have hn:= Bool.eq_true_of_not_eq_false hn0
        have pp:= zz11 (noBit (Nat.and_comm e.pos e.neg ▸ e.pn) hn); have kk:= zz11 (noBit e.nk hn)
        rw [h,hj] at ou keydiff; simp only [Nat.and_zero,ne_eq,not_true_eq_false,false_or,pp,kk,or_false] at ou keydiff
        exact keydiff ou
      exact ⟨adm.1,zz10 adm.2.1 (hj ▸ zz11 hb),adm.2.2⟩
    · exact adm

def zz154 (b u: Nat): NPs → Caps → Caps
  | [],c => c
  | h::t,c => zz154 b u t (zz201 b u h c)

def zz57 (M T: Nat) (z: Nat × Nat): Prop:= z.1 < 36 ∧ z.2 < 36 ∧ M.testBit z.1 = true ∧ M.testBit z.2 = true ∧ DownBit T z.1 z.2

theorem zz244 {M T b u: Nat} (e: Encoding M T b u) (l: NPs) (ok: ∀ a ∈ l,zz57 M T a) (c: Caps) (adm: Admits e c): Admits e (zz154 b u l c):= by
  induction l generalizing c with
  | nil => exact adm
  | cons h t ih =>
    obtain ⟨a,d,m,n,tg⟩:= ok h (by simp)
    exact ih (fun z hz => ok z (by simp [hz])) _ (zz296 a d m n tg adm)

def zz144 (b u: Nat) (c: Caps) (p q: Nat):= Nat.beq (c.p &&& delta b u p q) 0 && Nat.beq (c.n &&& delta b u q p) 0

def stepOK (M T b u: Nat) (c: Caps) (l r: Nat):=
  let p:= l >>> 1; let q:= r >>> 1
  p < 36 && q < 36 && M.testBit p && M.testBit q &&
  (if l.testBit 0 == r.testBit 0 then
    if l.testBit 0 then Nat.beq (c.k &&& delta b u p q) 0 else Nat.beq (c.k &&& delta b u q p) 0
   else if T.testBit p then !T.testBit q && zz144 b u c p q else T.testBit q && zz144 b u c q p)

abbrev HoldsBit (w l: Nat):= w.testBit (l >>> 1) = l.testBit 0

theorem zz40 {M T b u: Nat} {e: Encoding M T b u} {c: Caps} {l r: Nat}
    (ad: Admits e c) (ok: stepOK M T b u c l r = true) (h: HoldsBit e.hidden l): HoldsBit e.hidden r:= by
  let p:= l >>> 1; let q:= r >>> 1
  change e.hidden.testBit p = l.testBit 0 at h
  change e.hidden.testBit q = r.testBit 0
  simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,hq⟩,mp⟩,mq⟩,cond⟩:= ok
  have ou (i j: Nat) (hi: i < 36) (hj: j < 36) (mi: M.testBit i = true) (mj: M.testBit j = true) (d: DownBit T i j) (o: zz144 b u c i j = true): e.hidden.testBit i ≠ e.hidden.testBit j:= by
    obtain ⟨aa,bb⟩:= Bool.and_eq_true_iff.mp o
    exact (e.out i j hi hj mi mj d).resolve_right (fun k => k.elim (fun q => q (zz112 ad.1 (Nat.beq_eq.mp aa))) (fun q => q (zz112 ad.2.1 (Nat.beq_eq.mp bb))))
  by_cases eq: l.testBit 0 = r.testBit 0
  · simp only [beq_iff_eq,eq_self,eq,ite_true] at cond
    cases a: r.testBit 0 with
    | true =>
      have cc: c.k &&& delta b u p q = 0:= by simpa [a,p,q] using cond
      cases z: e.hidden.testBit q with
      | true => rfl
      | false => exact False.elim (e.mono p q hp hq mp mq ⟨h.trans (eq.trans a),z⟩ (zz112 ad.2.2 cc))
    | false =>
      have cc: c.k &&& delta b u q p = 0:= by simpa [a,p,q] using cond
      cases z: e.hidden.testBit q with
      | false => rfl
      | true => exact False.elim (e.mono q p hq hp mq mp ⟨z,h.trans (eq.trans a)⟩ (zz112 ad.2.2 cc))
  · simp only [beq_iff_eq,eq,ite_false] at cond
    have no: e.hidden.testBit p ≠ e.hidden.testBit q:= by
      cases tp: T.testBit p with
      | true =>
        have xp: T.testBit (l >>> 1) = true:= tp
        have c': T.testBit q = false ∧ zz144 b u c p q = true:= by simpa [xp] using cond
        exact ou p q hp hq mp mq ⟨tp,c'.1⟩ c'.2
      | false =>
        have xp: T.testBit (l >>> 1) = false:= tp
        have c': T.testBit q = true ∧ zz144 b u c q p = true:= by simpa [xp] using cond
        exact Ne.symm (ou q p hq hp mq mp ⟨c'.1,tp⟩ c'.2)
    cases a: l.testBit 0 <;> cases d: r.testBit 0 <;> cases z: e.hidden.testBit q <;> simp_all

inductive ProofTag where
  | clash (a b: Nat) (ab ba: Ns)
  | branch (slot up down inner: Nat)

def steps (edge: Nat → Nat → Bool) (x y: Nat): Ns → Bool
  | [] => edge x y
  | j::js => edge x j && steps edge j y js

theorem zz214 {edge: Nat → Nat → Bool} {P: Nat → Prop} (em: ∀ a b,edge a b = true → P a → P b)
    {x y: Nat} {cs: Ns} (h: steps edge x y cs = true) (hh: P x): P y:= by
  induction cs generalizing x with
  | nil => exact em x y h hh
  | cons c cs ih => have hv:= Bool.and_eq_true_iff.mp h; exact ih hv.2 (em x c hv.1 hh)

def cycleOK (edge: Nat → Nat → Bool) (a b: Nat) (ab ba: Ns):=
  Nat.beq (a >>> 1) (b >>> 1) && (a.testBit 0 != b.testBit 0) && steps edge a b ab && steps edge b a ba

theorem zz187 {edge: Nat → Nat → Bool} {v a b: Nat} {ab ba: Ns}
    (em: ∀ a b,edge a b = true → HoldsBit v a → HoldsBit v b) (h: cycleOK edge a b ab ba = true): False:= by
  obtain ⟨⟨⟨eq,ne⟩,s⟩,t⟩:= by simpa only [cycleOK,Bool.and_eq_true,Nat.beq_eq,bne_iff_ne] using h
  have st:= zz214 em s; have ts:= zz214 em t
  unfold HoldsBit at st ts; rw [← eq] at st ts
  have no: ∀ (x y z: Bool),x ≠ y → (z = x → z = y) → (z = y → z = x) → False:= by decide
  exact no _ _ _ ne st ts

def banCap (x pos: Nat):= zz61 x (2^pos)

def satEval (db: Nat → ProofTag) (M T b u: Nat): Nat → Nat → Caps → Bool
  | 0,j,c => match db j with
    | .clash l r a z => cycleOK (stepOK M T b u c) l r a z
    | .branch .. => false
  | depth+1,j,c => match db j with
    | .clash l r a z => cycleOK (stepOK M T b u c) l r a z
    | .branch i jp jn jk => let h:= 36*i
      u.testBit h && (!c.p.testBit h || satEval db M T b u depth jp ⟨c.p,banCap c.n h,banCap c.k h⟩) &&
      (!c.n.testBit h || satEval db M T b u depth jn ⟨banCap c.p h,c.n,banCap c.k h⟩) &&
      (!c.k.testBit h || satEval db M T b u depth jk ⟨banCap c.p h,banCap c.n h,c.k⟩)

theorem zz216 (db: Nat → ProofTag) {M T b u: Nat} (e: Encoding M T b u) {depth j: Nat} {c: Caps}
    (ad: Admits e c) (h: satEval db M T b u depth j c = true): False:= by
  have valid (x y: Nat):= @zz40 M T b u e c x y ad
  induction depth generalizing c j with
  | zero => simp only [satEval] at h; split at h; exact zz187 valid h; contradiction
  | succ dep ih =>
    simp only [satEval] at h; split at h
    · exact zz187 valid h
    · rename_i i jp jn jk e0
      let a:= 36*i
      obtain ⟨⟨⟨hu,up⟩,dn⟩,ke⟩:= by simpa only [Bool.and_eq_true] using h
      have cov:= e.covered a hu
      simp only [Nat.testBit_lor,Bool.or_eq_true] at cov
      rcases cov with (hc|hc)|hc
      · have n0:= zz11 (noBit e.pn hc); have k0:= zz11 (noBit e.pk hc)
        have hit:= (Bool.or_eq_true_iff.mp up).resolve_left (by have v: c.p.testBit (36*i) = true:= ad.1 a hc; simp [v])
        exact ih (c:=⟨c.p,banCap c.n a,banCap c.k a⟩) ⟨ad.1,zz10 ad.2.1 n0,zz10 ad.2.2 k0⟩ hit (fun x y => zz40 ⟨ad.1,zz10 ad.2.1 n0,zz10 ad.2.2 k0⟩)
      · have p0:= zz11 (noBit (Nat.and_comm e.pos e.neg ▸ e.pn) hc); have k0:= zz11 (noBit e.nk hc)
        have hit:= (Bool.or_eq_true_iff.mp dn).resolve_left (by have v: c.n.testBit (36*i) = true:= ad.2.1 a hc; simp [v])
        exact ih (c:=⟨banCap c.p a,c.n,banCap c.k a⟩) ⟨zz10 ad.1 p0,ad.2.1,zz10 ad.2.2 k0⟩ hit (fun x y => zz40 ⟨zz10 ad.1 p0,ad.2.1,zz10 ad.2.2 k0⟩)
      · have p0:= zz11 (noBit (Nat.and_comm e.pos e.keys ▸ e.pk) hc); have n0:= zz11 (noBit (Nat.and_comm e.neg e.keys ▸ e.nk) hc)
        have hit:= (Bool.or_eq_true_iff.mp ke).resolve_left (by have v: c.k.testBit (36*i) = true:= ad.2.2 a hc; simp [v])
        exact ih (c:=⟨banCap c.p a,banCap c.n a,c.k⟩) ⟨zz10 ad.1 p0,zz10 ad.2.1 n0,ad.2.2⟩ hit (fun x y => zz40 ⟨zz10 ad.1 p0,zz10 ad.2.1 n0,ad.2.2⟩)

def zz77 (c: Caps) (f: Caps → Bool):= st c.p fun p => st c.n fun n => st c.k fun k => f ⟨p,n,k⟩

def zz161 (M T: Nat) (db: Nat → ProofTag) (ps: NPs) (ws: Ns) (j: Nat): Bool:=
  st (slab ws) fun b => st (bands ws.length) fun u => zz77 (zz154 b u ps ⟨u,u,u⟩) (satEval db M T b u 12 j)

theorem zz225 {M T k: Nat} {db: Nat → ProofTag} {ps: NPs} {ws: Ns} {j: Nat}
    (ok: ∀ a ∈ ps,zz57 M T a) (hh: zz161 M T db ps ws j = true) (hk: k ≤ 2): ¬Weave M T k (ws: Multiset Nat):= by
  intro w; obtain ⟨e⟩:= zz310 (w.two (zz17 M T (List.range 36)) hk)
  unfold zz161 at hh; simp only [st_eq,zz77] at hh
  exact zz216 db e (zz244 e ps ok _ ⟨e.psub,e.nsub,e.ksub⟩) hh

def zz184 (u: Nat) (allow: Nat → Bool) (c: Caps):= Nat.beq (c.k &&& (c.p ||| c.n)) 0 && Nat.beq (c.k &&& u) c.k && allow c.k

theorem atEnd {M T b u: Nat} {e: Encoding M T b u} {c: Caps} {allow: Nat → Bool} (ad: Admits e c) (h: zz184 u allow c = true): allow e.keys = true:= by
  obtain ⟨⟨dis,sub⟩,ok⟩:= by simpa only [zz184,Bool.and_eq_true,Nat.beq_eq] using h
  have eq: e.keys = c.k:= by
    apply Nat.eq_of_testBit_eq; intro i
    cases a: e.keys.testBit i with
    | true => exact (ad.2.2 i a).symm
    | false =>
      cases k: c.k.testBit i with
      | false => rfl
      | true =>
        have st:= congrArg (fun x: Nat => x.testBit i) sub
        have ub: u.testBit i = true:= by simpa [k] using st
        have h1:= e.covered i ub; simp only [Nat.testBit_lor,Bool.or_eq_true,a] at h1
        have ds:= congrArg (fun x: Nat => x.testBit i) dis
        rcases h1 with (p|n)|bad
        · simp [k,ad.1 i p] at ds
        · simp [k,ad.2.1 i n] at ds
        · contradiction
  rw [eq]; exact ok

def zz83 (db: Nat → ProofTag) (M T b u: Nat) (allow: Nat → Bool): Nat → Nat → Caps → Bool
  | 0,j,c => match db j with
    | .clash l r a z => if l == r then zz184 u allow c else cycleOK (stepOK M T b u c) l r a z
    | .branch .. => false
  | depth+1,j,c => match db j with
    | .clash l r a z => if l == r then zz184 u allow c else cycleOK (stepOK M T b u c) l r a z
    | .branch i jp jn jk => let h:= 36*i
      u.testBit h && (!c.p.testBit h || zz83 db M T b u allow depth jp ⟨c.p,banCap c.n h,banCap c.k h⟩) &&
      (!c.n.testBit h || zz83 db M T b u allow depth jn ⟨banCap c.p h,c.n,banCap c.k h⟩) &&
      (!c.k.testBit h || zz83 db M T b u allow depth jk ⟨banCap c.p h,banCap c.n h,c.k⟩)

theorem zz252 (db: Nat → ProofTag) {M T b u: Nat} (e: Encoding M T b u) (allow: Nat → Bool) {depth j: Nat} {c: Caps}
    (ad: Admits e c) (h: zz83 db M T b u allow depth j c = true): allow e.keys = true:= by
  have valid (x y: Nat):= @zz40 M T b u e c x y ad
  induction depth generalizing c j with
  | zero => simp only [zz83] at h; split at h; split at h; exact atEnd ad h; exact False.elim (zz187 valid h); contradiction
  | succ dep ih =>
    simp only [zz83] at h; split at h
    · split at h; exact atEnd ad h; exact False.elim (zz187 valid h)
    · rename_i i jp jn jk e0
      let a:= 36*i
      obtain ⟨⟨⟨hu,up⟩,dn⟩,ke⟩:= by simpa only [Bool.and_eq_true] using h
      have cov:= e.covered a hu
      simp only [Nat.testBit_lor,Bool.or_eq_true] at cov
      rcases cov with (hc|hc)|hc
      · have n0:= zz11 (noBit e.pn hc); have k0:= zz11 (noBit e.pk hc)
        have hit:= (Bool.or_eq_true_iff.mp up).resolve_left (by have v: c.p.testBit (36*i) = true:= ad.1 a hc; simp [v])
        exact ih (c:=⟨c.p,banCap c.n a,banCap c.k a⟩) ⟨ad.1,zz10 ad.2.1 n0,zz10 ad.2.2 k0⟩ hit (fun x y => zz40 ⟨ad.1,zz10 ad.2.1 n0,zz10 ad.2.2 k0⟩)
      · have p0:= zz11 (noBit (Nat.and_comm e.pos e.neg ▸ e.pn) hc); have k0:= zz11 (noBit e.nk hc)
        have hit:= (Bool.or_eq_true_iff.mp dn).resolve_left (by have v: c.n.testBit (36*i) = true:= ad.2.1 a hc; simp [v])
        exact ih (c:=⟨banCap c.p a,c.n,banCap c.k a⟩) ⟨zz10 ad.1 p0,ad.2.1,zz10 ad.2.2 k0⟩ hit (fun x y => zz40 ⟨zz10 ad.1 p0,ad.2.1,zz10 ad.2.2 k0⟩)
      · have p0:= zz11 (noBit (Nat.and_comm e.pos e.keys ▸ e.pk) hc); have n0:= zz11 (noBit (Nat.and_comm e.neg e.keys ▸ e.nk) hc)
        have hit:= (Bool.or_eq_true_iff.mp ke).resolve_left (by have v: c.k.testBit (36*i) = true:= ad.2.2 a hc; simp [v])
        exact ih (c:=⟨banCap c.p a,banCap c.n a,c.k⟩) ⟨zz10 ad.1 p0,zz10 ad.2.1 n0,ad.2.2⟩ hit (fun x y => zz40 ⟨zz10 ad.1 p0,zz10 ad.2.1 n0,ad.2.2⟩)

abbrev Point:= Nat × Nat

def plane (f: Point → Bool): List Point → Nat
  | [] => 0
  | x::r => (if f x then 1 else 0) ||| (plane f r <<< 16)

theorem zz247 (f: Point → Bool) (ps: List Point) (i: Nat): (plane f ps).testBit i = true ↔
    ∃ (j: Nat) (hj: j < ps.length),i = 16*j ∧ f ps[j] = true:= by
  induction ps generalizing i with
  | nil => simp [plane]
  | cons a r ih =>
    have base: ((if f a then 1 else 0): Nat).testBit i = true ↔ i = 0 ∧ f a = true:= by
      have one: (1: Nat).testBit i = decide (i = 0):= by change (2^0: Nat).testBit i = _; rw [Nat.testBit_two_pow]; simp [eq_comm]
      split <;> simp_all [one]
    simp only [plane,Nat.testBit_lor,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,base,ih]
    constructor
    · rintro (⟨rfl,hh⟩ | ⟨hl,j,hj,h0,hh⟩)
      · exact ⟨0,by simp,rfl,hh⟩
      · exact ⟨j+1,by simpa using hj,by omega,hh⟩
    · rintro ⟨j,hj,rfl,hh⟩; cases j with
      | zero => exact Or.inl ⟨rfl,hh⟩
      | succ j => exact Or.inr ⟨by omega,j,by simpa using hj,by omega,hh⟩

theorem zz195 (f: Point → Bool) {ps: List Point} {j: Nat} (hj: j < ps.length) :
    (plane f ps).testBit (16*j) = f ps[j]:= by
  apply Bool.eq_iff_iff.mpr; rw [zz247]; constructor
  · rintro ⟨k,hk,eq,hf⟩; have hh: j=k:= by omega
    subst k; exact hf
  · intro h; exact ⟨j,hj,rfl,h⟩

def spread: Nat → Nat → Nat
  | 0,x => x
  | k+1,x => stT (spread k x) fun z => z ||| (z >>> (2^k))

theorem zz284 (k x p i: Nat) (hi: i < 2^k) (hh: x.testBit (p+i) = true): (spread k x).testBit p = true:= by
  induction k generalizing p i with
  | zero =>
    have e: i = 0:= by simpa using hi
    simpa [e,spread] using hh
  | succ k ih =>
    simp only [spread,stT_eq,Nat.testBit_lor,Nat.testBit_shiftRight,Bool.or_eq_true]
    by_cases h: i < 2^k
    · exact Or.inl (ih p i h hh)
    · have h2: i-2^k < 2^k:= by rw [Nat.pow_succ] at hi; omega
      exact Or.inr (ih _ _ h2 (by simpa only [show 2^k+p+(i-2^k) = p+i by omega] using hh))

def zz1 (n m: Nat):= (Finset.range n).filter fun i => m.testBit i = true

theorem zz88 (n a b: Nat): zz1 n (a ||| b) = zz1 n a ∪ zz1 n b:= by
  ext i; simp [zz1]; tauto

theorem zz157 {n a b: Nat} (ha: a < 2^n) (hd: Disjoint (zz1 n a) (zz1 n b)): a &&& b = 0:= by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land,Nat.zero_testBit]
  cases aa: a.testBit i <;> cases bb: b.testBit i <;> try rfl
  have hi: i < n:= by by_contra hb; have u:= Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide: 0 < 2) (Nat.le_of_not_gt hb)); rw [Nat.testBit_lt_two_pow u] at aa; contradiction
  have h1: i ∈ zz1 n a:= by simp [zz1,hi,aa]
  exact False.elim (Finset.disjoint_left.mp hd h1 (by simp [zz1,hi,bb]))

structure Atom where
  m: Nat
  x: Nat
  lo: Nat
  hi: Nat
  outside: Nat

def pLo (l: List Point) (x: Nat):= plane (fun a => x.testBit a.1) l
def pHi (l: List Point) (x: Nat):= plane (fun a => x.testBit a.2) l

def zz115 (b: Nat → Nat) (l: List Point) (m: Nat): Nat → Nat
  | 0 => 0
  | n+1 => zz115 b l m n ||| (if m.testBit n then 0 else (pLo l (b n) ^^^ pHi l (b n)) <<< n)

structure AtomOK (ps: List Point) (b: Nat → Nat) (n: Nat) (a: Atom): Prop where
  bound: a.m < 2^n
  low: ∀ i (hi: i < ps.length),a.lo.testBit (16*i) = a.x.testBit ps[i].1
  high: ∀ i (hi: i < ps.length),a.hi.testBit (16*i) = a.x.testBit ps[i].2
  ext: ∀ i (hi: i < ps.length) j,j < n → a.m.testBit j = false → DiffAt (b j) ps[i] → a.outside.testBit (16*i+j) = true

theorem outBits (b: Nat → Nat) {l: List Point} {m i: Nat} (hi: i < l.length) {j n: Nat} (hj: j < n) (hm: m.testBit j = false)
    (byD: DiffAt (b j) l[i]): (zz115 b l m n).testBit (16*i+j) = true:= by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [zz115,Nat.testBit_lor,Bool.or_eq_true]
    by_cases less: j < n
    · exact Or.inl (ih less)
    · have eq: j=n:= by omega
      subst j; right; rw [hm,if_neg (by decide: ¬ false = true),Nat.testBit_shiftLeft]
      simp only [show 16*i+n ≥ n by omega,decide_true,Bool.true_and,show 16*i+n-n=16*i by omega,pLo,pHi,Nat.testBit_xor,zz195 _ hi]
      cases e: (b n).testBit l[i].1 <;> cases f: (b n).testBit l[i].2 <;> simp_all [DiffAt]

def zz205 (ps: List Point) (b: Nat → Nat) (n: Nat) (e: Nat × Nat): Atom:= ⟨e.1,e.2,pLo ps e.2,pHi ps e.2,zz115 b ps e.1 n⟩

theorem zz267 (ps: List Point) (b: Nat → Nat) (n: Nat) (e: Nat × Nat) (hm: e.1 < 2^n): AtomOK ps b n (zz205 ps b n e):=
  ⟨hm,fun _ hi => zz195 _ hi,fun _ hi => zz195 _ hi,fun _ hi _ hj hx hd => outBits b hi hj hx hd⟩

def binVal (op: Bool) (a b: Nat):= if op then a ||| b else a &&& b

theorem binBit (op: Bool) (a b j: Nat): (binVal op a b).testBit j = (if op then a.testBit j || b.testBit j else a.testBit j && b.testBit j):= by cases op <;> simp [binVal]

theorem zz324 {ps: List Point} {b: Nat → Nat} {n: Nat} (hn: n ≤ 16) {a c: Atom}
    (ha: AtomOK ps b n a) (hc: AtomOK ps b n c) (op: Bool)
    (need: Need ps b (Finset.range n) (zz1 n a.m ∪ zz1 n c.m) (binVal op a.x c.x)) :
    (spread 4 (a.outside &&& c.outside) ||| (binVal op a.lo c.lo ^^^ binVal op a.hi c.hi)) &&& plane (fun _ => true) ps = plane (fun _ => true) ps:= by
  apply Nat.eq_of_testBit_eq; intro j
  cases h: (plane (fun _ => true) ps).testBit j with
  | false => simp [h]
  | true =>
    rw [Nat.testBit_land,h,Bool.and_true,Nat.testBit_lor,Bool.or_eq_true]
    obtain ⟨i,hi,rfl,_⟩:= (zz247 ..).mp h
    rcases need ps[i] (List.getElem_mem hi) with hv | ⟨j,hj,houtside,hd⟩
    · right; rw [Nat.testBit_xor,binBit,binBit,ha.low i hi,hc.low i hi,ha.high i hi,hc.high i hi]
      unfold DiffAt at hv; rw [binBit,binBit] at hv
      cases op <;> simp_all
    · left; have jn:= Finset.mem_range.mp hj
      have no: a.m.testBit j = false ∧ c.m.testBit j = false:= by simpa [zz1,jn] using houtside
      apply zz284 4 _ _ j (by omega)
      simp [Nat.testBit_land,ha.ext i hi j jn no.1 hd,hc.ext i hi j jn no.2 hd]

def found (xs: List Atom) (m x: Nat):= xs.any fun a => Nat.beq a.m m && Nat.beq a.x x

def tryGate (M gd0 out: Nat) (xs: List Atom) (a c: Atom) (op: Bool): Bool:=
  let x:= binVal op a.x c.x
  Nat.beq x 0 || Nat.beq x M || Nat.beq x a.x || Nat.beq x c.x ||
    !Nat.beq ((out ||| (binVal op a.lo c.lo ^^^ binVal op a.hi c.hi)) &&& gd0) gd0 || found xs (a.m ||| c.m) x

abbrev Listed (n: Nat) (xs: List Atom) (A: Nf) (x: Nat):= ∃ a ∈ xs,zz1 n a.m = A ∧ a.x = x

abbrev value (ws: Ns) (i: Nat):= ws.getD i 0
abbrev slots (ws: Ns):= Finset.range ws.length
abbrev markedSlots (n x: Nat):= (Finset.range n).filter (fun i => x.testBit (36*i) = true)

def named (ws: Ns) (L: Colors): List Tagged:= (List.range ws.length).map fun i => (value ws i,L i)

theorem zz171 (ws: Ns) (L: Colors): (named ws L).map Prod.fst = ws:= by
  apply List.ext_getElem
  · simp [named]
  · intro i h1 h2; simp [named,value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2]

theorem zz249 (ws: Ns) (L: Colors): markedSlots ws.length (stripe .key (named ws L)) = (slots ws).filter (fun i => L i = .key):= by
  ext i; simp only [Finset.mem_filter,Finset.mem_range,zz79,markedSlots,slots]
  constructor
  · rintro ⟨hi,j,hj,eq,hc⟩; have ee: i = j:= by omega
    subst j; exact ⟨hi,by simpa [named] using hc⟩
  · rintro ⟨hi,hc⟩; exact ⟨hi,i,by simpa [named] using hi,rfl,by simpa [named] using hc⟩

theorem zz262 (ws: Ns) (L: Colors) (h: ∀ i ∈ slots ws,L i ≠ .dn): stripe .dn (named ws L) = 0:= by
  apply Nat.eq_of_testBit_eq; intro i
  cases e: (stripe .dn (named ws L)).testBit i
  · simp
  · obtain ⟨j,hj,_,hh⟩:= (zz79 ..).mp e
    exact False.elim (h j (by simpa [named,slots] using hj) (by simpa [named] using hh))

abbrev Source (ws: Ns) (L: Colors) (c: Hue) (p q: Nat):= ∃ i ∈ slots ws,L i = c ∧ DownBit (value ws i) p q

theorem zz199 {ws: Ns} {L: Colors} {c: Hue} {p q: Nat} (h: Source ws L c p q): Chosen c ((named ws L: List Tagged): Multiset Tagged) p q:= by
  obtain ⟨i,hi,hc,hd⟩:= h
  exact ⟨(value ws i,L i),List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩,hc,hd⟩

abbrev Roles (M T: Nat) (ws: Ns) (L: Colors) (v: Nat):=
  (∀ p q,M.testBit p = true → M.testBit q = true → DownBit v p q → Source ws L .key p q) ∧
  (∀ d ∈ mkPairs M T (List.range 36),v.testBit d.1 ≠ v.testBit d.2 ∨ Source ws L .up d.1 d.2 ∨ Source ws L .dn d.2 d.1)

theorem zz140 {M T: Nat} {ws: Ns} {L: Colors} {v: Nat} (h: Roles M T ws L v) :
    ∃ e: Encoding M T (slab ws) (bands ws.length),markedSlots ws.length e.keys = (slots ws).filter (fun i => L i = .key) ∧
      ((∀ i ∈ slots ws,L i ≠ .dn) → e.neg = 0):= by
  obtain ⟨e,ek,en,ev⟩:= zz176 (named ws L) v (zz171 ws L) (fun p q a b k => zz199 (h.1 p q a b k)) (fun d hd => (h.2 d hd).imp id (fun z => z.imp zz199 zz199))
  exact ⟨e,ek ▸ zz249 ws L,fun hh => en ▸ zz262 ws L hh⟩

theorem reTag (b: Nat → Nat) (S: Nf) (g: Multiset Tagged) (h: g.map Prod.fst = S.val.map b): ∃ L: Colors,g = S.val.map (fun i => (b i,L i)):= by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => have e: g = 0:= by simpa using h
             exact ⟨fun _ => .up,by simp [e]⟩
  | @insert a S ha ih =>
    rw [Finset.insert_val_of_notMem ha,Multiset.map_cons] at h
    obtain ⟨c,f,rfl,hf⟩:= takeTag h; obtain ⟨L,hl⟩:= ih f hf
    refine ⟨fun x => if x = a then c else L x,?_⟩
    rw [Finset.insert_val_of_notMem ha,Multiset.map_cons,hl]; simp only [↓reduceIte,Multiset.cons_inj_left]
    congr 1; apply Multiset.map_congr rfl
    intro i hi; have ne: i ≠ a:= fun e => ha (e ▸ hi); simp [ne]

theorem zz13.dir {M: Nat} {b: Nat → Nat} {A: Nf} {w: Nat} (h: zz13 M b A w)
    {p q: Nat} (hd: DownBit w p q): ∃ i ∈ A,DownBit (b i) p q:= by
  induction h with
  | leaf i => exact ⟨i,by simp,hd⟩
  | @branch X Y u v z _ _ _ op _ _ il ir =>
    rcases zz66 M p q u v z op hd with a|a
    · obtain ⟨i,hi,hh⟩:= il a; exact ⟨i,Finset.mem_union_left _ hi,hh⟩
    · obtain ⟨i,hi,hh⟩:= ir a; exact ⟨i,Finset.mem_union_right _ hi,hh⟩

def zz48 (h: Hue): Hue:= if h = .dn then .dn else .up

theorem zz285 {M T: Nat} {ws: Ns} {A: Nf} {v: Nat} (ha: A ⊆ slots ws)
    (pv: zz13 M (value ws) A v) (one: BagSigns (mkPairs M T (List.range 36)) (v ::ₘ v ::ₘ RawStock (value ws) (slots ws) A)) :
    ∃ L,Roles M T ws L v ∧ (slots ws).filter (fun i => L i = .key) = A:= by
  obtain ⟨g,eg,hh⟩:= one
  obtain ⟨c,f,rfl,ef⟩:= takeTag eg; obtain ⟨d,r,rfl,er⟩:= takeTag ef
  obtain ⟨rr,rfl⟩:= reTag (value ws) (slots ws \ A) r er
  let L: Colors:= fun i => if i ∈ A then .key else zz48 (rr i)
  have outside {p q: Nat} {h: Hue} (ne: h ≠ .key) (hit: Chosen h ((slots ws \ A).val.map (fun i => (value ws i,rr i))) p q): Source ws L h p q:= by
    obtain ⟨_,hm,he,hd⟩:= hit; obtain ⟨i,hi,rfl⟩:= Multiset.mem_map.mp hm
    have hs:= Finset.mem_sdiff.mp hi
    refine ⟨i,hs.1,?_,hd⟩; change rr i = h at he; cases h <;> simp_all [L,zz48]
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro p q _ _ hd; obtain ⟨i,hi,dd⟩:= pv.dir hd; exact ⟨i,ha hi,by simp [L,hi],dd⟩
  · intro z hz; rcases hh z hz with ⟨w,hw,hc,hd⟩ | ⟨w,hw,hc,hd⟩ <;> simp only [Multiset.mem_cons] at hw
    · rcases hw with rfl | rfl | hw
      · exact Or.inl (diffDir hd)
      · exact Or.inl (diffDir hd)
      · exact Or.inr (Or.inl (outside (by decide: Hue.up ≠ Hue.key) ⟨w,hw,hc,hd⟩))
    · rcases hw with rfl | rfl | hw
      · exact Or.inl (Ne.symm (diffDir hd))
      · exact Or.inl (Ne.symm (diffDir hd))
      · exact Or.inr (Or.inr (outside (by decide: Hue.dn ≠ Hue.key) ⟨w,hw,hc,hd⟩))
  · ext i; by_cases hi: i ∈ A
    · simp [L,hi,Finset.mem_range.mp (ha hi)]
    · cases e: rr i <;> simp [L,hi,zz48,e]

abbrev FullPairs (M T: Nat):= mkPairs M T (List.range 36)
abbrev MonoOn (M T: Nat) (ws: Ns):= ∀ d ∈ FullPairs M T, ∃ i ∈ slots ws,DownBit (value ws i) d.1 d.2

theorem zz165 {M T: Nat} {ws: Ns} (h: MonoOn M T ws): ∃ e: Encoding M T (slab ws) (bands ws.length),markedSlots ws.length e.keys = ∅ ∧ e.neg = 0:= by
  have ro: Roles M T ws (fun _ => .up) 0:= by
    constructor
    · intro p q _ _ hd; simp [DownBit] at hd
    · intro d hd; obtain ⟨i,hi,hh⟩:= h d hd; exact Or.inr (Or.inl ⟨i,hi,rfl,hh⟩)
  obtain ⟨e,ek,en⟩:= zz140 ro
  exact ⟨e,by simpa using ek,en (by simp)⟩

theorem zz228 {M T: Nat} {ws: Ns} {A: Nf} (ha: A ⊆ slots ws) (pure: zz13 M (value ws) A T): MonoOn M T ws:= by
  intro d hd; have ob:= zz17 M T (List.range 36) d hd
  obtain ⟨i,hi,hh⟩:= pure.dir ⟨ob.2.1,ob.2.2.2⟩; exact ⟨i,ha hi,hh⟩

theorem zz173 {M T: Nat} {ws: Ns} {A: Nf} {x: Nat} (ha: A ⊆ slots ws) (pure: zz13 M (value ws) A x)
    (w: Weave M T 0 (x ::ₘ x ::ₘ RawStock (value ws) (slots ws) A)): MonoOn M T ws:= by
  intro d hd; have ob:= zz17 M T (List.range 36) d hd
  obtain ⟨u,hu,hh⟩:= w.mono rfl ⟨ob.2.1,ob.2.2.2⟩
  simp only [Multiset.mem_cons,or_self_left] at hu
  rcases hu with rfl | hu
  · obtain ⟨i,hi,hh⟩:= pure.dir hh; exact ⟨i,ha hi,hh⟩
  · obtain ⟨i,hi,rfl⟩:= Multiset.mem_map.mp hu; exact ⟨i,(Finset.mem_sdiff.mp hi).1,hh⟩

theorem zz113 {M a z p q: Nat} (op: z ∈ uopM M a) (hp: M.testBit p = true) (hq: M.testBit q = true) (hd: DownBit z p q): DownBit a q p:= by
  have ez:= Finset.mem_singleton.mp (Finset.mem_filter.mp op).1
  rw [ez] at hd; simp [DownBit,Nat.testBit_xor,hp,hq] at hd; exact ⟨hd.2,hd.1⟩

theorem zz309 {M T z: Nat} {ws: Ns} {A: Nf} {v: Nat} (ha: A ⊆ slots ws)
    (pv: zz13 M (value ws) A v) (op: z ∈ uopM M v) (one: BagSigns (FullPairs M T) (z ::ₘ RawStock (value ws) (slots ws) A)) :
    ∃ e: Encoding M T (slab ws) (bands ws.length),markedSlots ws.length e.keys = ∅:= by
  obtain ⟨g,eg,hh⟩:= one
  obtain ⟨c,f,rfl,ef⟩:= takeTag eg
  obtain ⟨rr,rfl⟩:= reTag (value ws) (slots ws \ A) f ef
  let inside: Hue:= if c = .up then .dn else .up
  let L: Colors:= fun i => if i ∈ A then inside else zz48 (rr i)
  have outside {p q: Nat} {h: Hue} (ne: h ≠ .key) (hit: Chosen h ((slots ws \ A).val.map (fun i => (value ws i,rr i))) p q): Source ws L h p q:= by
    obtain ⟨_,hm,he,hd⟩:= hit; obtain ⟨i,hi,rfl⟩:= Multiset.mem_map.mp hm
    have hs:= Finset.mem_sdiff.mp hi
    refine ⟨i,hs.1,?_,hd⟩; change rr i = h at he; cases h <;> simp_all [L,zz48]
  have ro: Roles M T ws L 0:= by
    constructor
    · intro p q _ _ hd; simp [DownBit] at hd
    · intro d hd; have ob:= zz17 M T (List.range 36) d hd
      right; rcases hh d hd with ⟨q,hq,hc,hi⟩ | ⟨q,hq,hc,hi⟩ <;> rcases Multiset.mem_cons.mp hq with rfl|hq
      · obtain ⟨i,im,hx⟩:= pv.dir (zz113 op ob.1 ob.2.2.1 hi)
        exact Or.inr ⟨i,ha im,by change c = .up at hc; simp [L,im,inside,hc],hx⟩
      · exact Or.inl (outside (by decide: Hue.up ≠ Hue.key) ⟨q,hq,hc,hi⟩)
      · obtain ⟨i,im,hx⟩:= pv.dir (zz113 op ob.2.2.1 ob.1 hi)
        exact Or.inl ⟨i,ha im,by change c = .dn at hc; simp [L,im,inside,hc],hx⟩
      · exact Or.inr (outside (by decide: Hue.dn ≠ Hue.key) ⟨q,hq,hc,hi⟩)
  obtain ⟨e,eq,_⟩:= zz140 ro; refine ⟨e,eq.trans ?_⟩
  ext i; by_cases im: i ∈ A <;> cases c <;> cases a: rr i <;> simp [L,inside,im,zz48,a]

theorem zz274 {M T z: Nat} {ws: Ns} {A: Nf} {v: Nat} (ha: A ⊆ slots ws)
    (pv: zz13 M (value ws) A v) (op: z ∈ uopM M v) (tail: Weave M T 0 (z ::ₘ RawStock (value ws) (slots ws) A)) :
    ∃ e: Encoding M T (slab ws) (bands ws.length),markedSlots ws.length e.keys = A ∧ e.neg = 0:= by
  let L: Colors:= fun i => if i ∈ A then .key else .up
  have ro: Roles M T ws L v:= by
    constructor
    · intro p q _ _ hd; obtain ⟨i,hi,hx⟩:= pv.dir hd; exact ⟨i,ha hi,by simp [L,hi],hx⟩
    · intro d hd; have ob:= zz17 M T (List.range 36) d hd
      obtain ⟨w,hw,hh⟩:= tail.mono rfl ⟨ob.2.1,ob.2.2.2⟩
      rcases Multiset.mem_cons.mp hw with rfl|hw
      · exact Or.inl (Ne.symm (diffDir (zz113 op ob.1 ob.2.2.1 hh)))
      · obtain ⟨i,hi,rfl⟩:= Multiset.mem_map.mp hw; have hs:= Finset.mem_sdiff.mp hi
        exact Or.inr (Or.inl ⟨i,hs.1,by simp [L,hs.2],hh⟩)
  obtain ⟨e,eq,en⟩:= zz140 ro; refine ⟨e,eq.trans ?_,en ?_⟩
  · ext i; by_cases hi: i ∈ A
    · simp [L,hi,Finset.mem_range.mp (ha hi)]
    · simp [L,hi]
  · intro i hi; by_cases a: i ∈ A <;> simp [L,a]

abbrev Policy (M T: Nat) (ws: Ns) (onlyPos: Bool) (gs: Ns):= ∀ e: Encoding M T (slab ws) (bands ws.length),
  (onlyPos = true → e.neg = 0) → ∃ g ∈ gs,markedSlots ws.length e.keys = zz1 ws.length g

def scatter (m: Nat): Nat → Nat
  | 0 => 0
  | n+1 => scatter m n ||| (if m.testBit n then 2^(36*n) else 0)

theorem zz126 (m n i: Nat): (scatter m n).testBit (36*i) = (decide (i < n) && m.testBit i):= by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    by_cases h: i = n
    · subst i; simp [scatter,ih,Nat.testBit_two_pow]; cases m.testBit n <;> simp
    · have ne: 36*n ≠ 36*i:= by omega
      have eq: (i < n+1) ↔ i<n:= by omega
      cases e: m.testBit n <;> simp [scatter,ih,Nat.testBit_two_pow,ne,eq,e]

theorem zz233 (m n: Nat): markedSlots n (scatter m n) = zz1 n m:= by
  ext i; simp [markedSlots,zz1,zz126]

def zz76 (M T: Nat) (book: Nat → ProofTag) (ps: List Point) (ws gs: Ns) (onlyPos: Bool) (j: Nat):=
  st (slab ws) fun b => st (bands ws.length) fun u =>
  zz77 (zz154 b u ps ⟨u,if onlyPos then 0 else u,u⟩)
    (zz83 book M T b u (fun key => gs.any fun g => Nat.beq (scatter g ws.length) key) 15 j)

theorem zz166 {M T: Nat} {book: Nat → ProofTag} {ps: List Point} {ws gs: Ns} {flag: Bool} {j: Nat}
    (hp: ∀ a ∈ ps,zz57 M T a) (hh: zz76 M T book ps ws gs flag j = true): Policy M T ws flag gs:= by
  intro e hn; have ad: Admits e ⟨bands ws.length,if flag then 0 else bands ws.length,bands ws.length⟩:= by
    refine ⟨e.psub,?_,e.ksub⟩; cases flag with
    | false => exact e.nsub
    | true => rw [hn rfl]; exact fun _ h => h
  simp only [zz76,zz77,st_eq] at hh
  have allow:= zz252 book e _ (zz244 e ps hp _ ad) hh
  obtain ⟨g,hg,eq⟩:= List.any_eq_true.mp allow
  refine ⟨g,hg,?_⟩; rw [←Nat.beq_eq.mp eq,zz233]

theorem zz75 (ws: Ns): (slots ws).val.map (value ws) = (ws: Multiset Nat):= by
  have eq:= zz171 ws (fun _ => .up)
  simp only [named,List.map_map,Function.comp_def] at eq
  change ((List.range ws.length).map (value ws): Ns) = ws at eq
  exact congrArg (fun l: Ns => (l: Multiset Nat)) eq

theorem zz209 {M T: Nat} {ws: Ns} (h: BagSigns (FullPairs M T) (ws: Multiset Nat)) :
    ∃ e: Encoding M T (slab ws) (bands ws.length),e.keys = 0:= by
  obtain ⟨g,eg,hh⟩:= h; rw [←zz75 ws] at eg
  obtain ⟨rr,rfl⟩:= reTag (value ws) (slots ws) g eg
  let L: Colors:= fun i => zz48 (rr i)
  have get {p q: Nat} {h: Hue} (ne: h ≠ .key) (hit: Chosen h ((slots ws).val.map (fun i => (value ws i,rr i))) p q): Source ws L h p q:= by
    obtain ⟨_,hm,he,hd⟩:= hit; obtain ⟨i,hi,rfl⟩:= Multiset.mem_map.mp hm
    refine ⟨i,hi,?_,hd⟩; change rr i = h at he; cases h <;> simp_all [L,zz48]
  have ro: Roles M T ws L 0:= by
    refine ⟨fun _ _ _ _ h => by simp [DownBit] at h,?_⟩
    exact fun d hd => Or.inr ((hh d hd).imp (get (by decide)) (get (by decide)))
  obtain ⟨e,eq,_⟩:= zz140 ro
  have em: (slots ws).filter (fun i => L i = .key) = ∅:= by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro i hi
    have ee:= (Finset.mem_filter.mp hi).2
    change zz48 (rr i) = .key at ee
    cases a: rr i <;> simp [zz48,a] at ee
  rw [em] at eq; refine ⟨e,?_⟩; apply Nat.eq_of_testBit_eq; intro i; cases hi: e.keys.testBit i
  · simp
  · obtain ⟨j,hj,rfl⟩:= zz208 _ _ (e.ksub i hi)
    have e0: j ∈ markedSlots ws.length e.keys:= by simp [markedSlots,hj,hi]
    rw [eq] at e0; simp at e0

def zz125 (M T: Nat) (db: Nat → ProofTag) (ps: List Point) (ws: Ns) (j: Nat):=
  st (slab ws) fun b => st (bands ws.length) fun u => zz77 (zz154 b u ps ⟨u,u,0⟩) (satEval db M T b u 15 j)

theorem zz210 {M T: Nat} {book: Nat → ProofTag} {ps: List Point} {ws: Ns} {j: Nat}
    (hp: ∀ a ∈ ps,zz57 M T a) (hc: zz125 M T book ps ws j = true): ¬Weave M T 1 (ws: Multiset Nat):= by
  intro w; obtain ⟨e,ek⟩:= zz209 (w.uni (zz17 M T (List.range 36)) (by decide))
  have ad: Admits e ⟨bands ws.length,bands ws.length,0⟩:= ⟨e.psub,e.nsub,by rw [ek]; exact fun _ h => h⟩
  simp only [zz125,zz77,st_eq] at hc; exact zz216 book e (zz244 e ps hp _ ad) hc

abbrev Cares (n: Nat) (gs: Ns) (A: Nf):= ∃ g ∈ gs,A ⊆ zz1 n g
abbrev WildList (n: Nat) (gs: Ns) (xs: List Atom) (A: Nf) (x: Nat):= ¬Cares n gs A ∨ Listed n xs A x

def fits (gs: Ns) (m: Nat):= gs.any fun g => Nat.beq (m &&& g) m

theorem zz276 {n m: Nat} {gs: Ns} (hm: m < 2^n) (h: Cares n gs (zz1 n m)): fits gs m = true:= by
  obtain ⟨g,hg,hc⟩:= h; apply List.any_eq_true.mpr; refine ⟨g,hg,Nat.beq_eq.mpr ?_⟩
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_land]
  cases hi: m.testBit i with
  | false => rfl
  | true =>
    have inn: i < n:= by by_contra hb; have u:= Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide: 0 < 2) (Nat.le_of_not_gt hb)); rw [Nat.testBit_lt_two_pow u] at hi; contradiction
    have vv: i ∈ zz1 n g:= hc (by simp [zz1,hi,inn])
    simp [zz1] at vv; simp [vv.2]

def zz110 (M U: Nat) (gs: Ns) (xs: List Atom) (a c: Atom):=
  !Nat.beq (a.m &&& c.m) 0 || !fits gs (a.m ||| c.m) ||
    st (spread 4 (a.outside &&& c.outside)) fun out => tryGate M U out xs a c false && tryGate M U out xs a c true

def zz109 (M U n: Nat) (gs: Ns) (ws: Ns) (xs: List Atom):=
  (List.range n).all (fun i => !fits gs (2^i) || found xs (2^i) (ws.getD i 0)) &&
  xs.all (fun a => xs.all (zz110 M U gs xs a))

theorem zz312 {M: Nat} {ps: List Point} {ws: Ns} {gs: Ns} {xs: List Atom}
    (hn: ws.length ≤ 16) (ok: ∀ a ∈ xs,AtomOK ps (fun i => ws.getD i 0) ws.length a)
    (ck: zz109 M (plane (fun _ => true) ps) ws.length gs ws xs = true) :
    StemCover M ps (fun i => ws.getD i 0) (Finset.range ws.length) (WildList ws.length gs xs):= by
  obtain ⟨base,close⟩:= Bool.and_eq_true_iff.mp ck
  have hit {A x: Nat} (h: found xs A x = true): Listed ws.length xs (zz1 ws.length A) x:= by
    obtain ⟨v,hv,hh⟩:= List.any_eq_true.mp h
    obtain ⟨a,b⟩:= Bool.and_eq_true_iff.mp hh; rw [Nat.beq_eq] at a b
    exact ⟨v,hv,by rw [a],b⟩
  constructor
  · intro i hi; by_cases care: Cares ws.length gs {i}
    · have eq: zz1 ws.length (2^i) = {i}:= by
        ext j; simp only [zz1,Finset.mem_filter,Finset.mem_range,Nat.testBit_two_pow,decide_eq_true_eq,Finset.mem_singleton]
        constructor; intro h; exact h.2.symm; rintro rfl; exact ⟨Finset.mem_range.mp hi,rfl⟩
      have h:= List.all_eq_true.mp base i hi
      have f:= zz276 (Nat.pow_lt_pow_right (by decide: 1 < 2) (Finset.mem_range.mp hi)) (eq ▸ care)
      simp only [f,Bool.not_true,Bool.false_or] at h; exact Or.inr (eq ▸ hit h)
    · exact Or.inl care
  · rintro A B a0 c0 z aa cc hd op na nc need
    by_cases care: Cares ws.length gs (A ∪ B)
    · have ca: Cares ws.length gs A:= by obtain ⟨g,hg,hh⟩:= care; exact ⟨g,hg,fun _ h => hh (Finset.mem_union_left _ h)⟩
      have cb: Cares ws.length gs B:= by obtain ⟨g,hg,hh⟩:= care; exact ⟨g,hg,fun _ h => hh (Finset.mem_union_right _ h)⟩
      obtain ⟨a,ha,rfl,rfl⟩:= aa.resolve_left (by simpa using ca)
      obtain ⟨c,hc,rfl,rfl⟩:= cc.resolve_left (by simpa using cb)
      have g:= List.all_eq_true.mp (List.all_eq_true.mp close a ha) c hc
      have dis:= zz157 (ok _ ha).bound hd
      have bound:= Nat.or_lt_two_pow (ok _ ha).bound (ok _ hc).bound
      have hh:= zz276 bound (zz88 ws.length a.m c.m ▸ care)
      simp only [zz110,dis,Nat.beq_refl,Bool.not_true,false_or,hh,Bool.false_or,st_eq,Bool.and_eq_true] at g
      have fin (bit: Bool) (eq: z = binVal bit a.x c.x) (h: tryGate M (plane (fun _ => true) ps) (spread 4 (a.outside &&& c.outside)) xs a c bit = true): Listed ws.length xs (zz1 ws.length a.m ∪ zz1 ws.length c.m) z:= by
        have sem:= zz324 hn (ok _ ha) (ok _ hc) bit (eq ▸ need)
        have nz:= (Finset.mem_filter.mp op).2
        simp only [tryGate,←eq,sem,Nat.beq_refl,Bool.not_true,Bool.or_false,Bool.or_eq_true,Nat.beq_eq] at h
        rw [←zz88]; exact hit (by tauto)
      rcases (by simpa [bopM] using (Finset.mem_filter.mp op).1: z = a.x &&& c.x ∨ z = a.x ||| c.x) with h|h
      · exact Or.inr (fin false h g.1)
      · exact Or.inr (fin true h g.2)
    · exact Or.inl care

structure Rec where
  m: Nat
  x: Nat
  un: Nat
  fork: Nat

def asAtoms (ps: List Point) (ws: Ns) (rs: List Rec):= rs.map (fun r => zz205 ps (value ws) ws.length (r.m,r.x))

def remain (ws: Ns) (m: Nat):= ((List.range ws.length).filter (fun i => !m.testBit i)).map (value ws)

theorem zz194 (ws: Ns) (m: Nat): (remain ws m: Multiset Nat) = RawStock (value ws) (slots ws) (zz1 ws.length m):= by
  have eq: slots ws \ zz1 ws.length m = (slots ws).filter (fun i => !m.testBit i):= by ext i; simp [slots,zz1]; tauto
  rw [RawStock,eq]; rfl

def putWord (x: Nat): Ns → Ns
  | [] => [x]
  | y::r => if Nat.ble x y then x::y::r else y::putWord x r

def canon: Ns → Ns
  | [] => []
  | x::r => putWord x (canon r)

theorem putBag (x: Nat) (l: Ns): (putWord x l: Multiset Nat) = x ::ₘ (l: Multiset Nat):= by
  induction l with
  | nil => rfl
  | cons y r ih =>
    simp only [putWord]; split
    · rfl
    · change y ::ₘ (putWord x r: Multiset Nat) = x ::ₘ y ::ₘ (r: Multiset Nat)
      rw [ih]; exact Multiset.cons_swap ..

theorem zz280 (l: Ns): (canon l: Multiset Nat) = (l: Multiset Nat):= by
  induction l with
  | nil => rfl
  | cons x r ih =>
    change (putWord x (canon r): Multiset Nat) = x ::ₘ (r: Multiset Nat)
    rw [putBag,ih]

def zz85 (m: Nat): Ns → Nat → Ns
  | [],_ => []
  | x::r,i => if m.testBit i then zz85 m r (i+1) else x::zz85 m r (i+1)

theorem zz302 (m: Nat) (b: Nat → Nat) (i n: Nat): zz85 m ((List.range' i n).map b) i = ((List.range' i n).filter fun j => !m.testBit j).map b:= by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ,List.map_cons,zz85,List.filter_cons]; cases e: m.testBit i <;> simp [e,ih]

theorem skip_eq (m: Nat) (ws: Ns): zz85 m ws 0 = remain ws m:= by
  have eq:= zz171 ws (fun _ => .up)
  simp only [named,List.map_map,Function.comp_def] at eq
  change (List.range ws.length).map (value ws) = ws at eq
  have h:= zz302 m (value ws) 0 ws.length
  simpa only [←List.range_eq_range',eq,remain] using h

def zz25 (M: Nat) (ws: Ns) (r: Rec) (inv: Bool):=
  if inv then putWord (M ^^^ r.x) (zz85 r.m ws 0) else putWord r.x (putWord r.x (zz85 r.m ws 0))

theorem zz278 {M: Nat} {ws: Ns} {r: Rec} {z: Nat} (op: z ∈ uopM M r.x) :
    (zz25 M ws r true: Multiset Nat) = z ::ₘ RawStock (value ws) (slots ws) (zz1 ws.length r.m):= by
  have ez:= Finset.mem_singleton.mp (Finset.mem_filter.mp op).1
  rw [ez,zz25,if_pos rfl,putBag,skip_eq,← zz194]

theorem zz279 (M: Nat) (ws: Ns) (r: Rec) :
    (zz25 M ws r false: Multiset Nat) = r.x ::ₘ r.x ::ₘ RawStock (value ws) (slots ws) (zz1 ws.length r.m):= by
  rw [zz25,if_neg (by decide: ¬ false = true),putBag,putBag,skip_eq,← zz194]

def ptrsOK (M s: Nat) (ws gs: Ns) (mode: Nat) (call: Nat → Nat → Ns → Bool) (r: Rec):=
  if mode = 0 then s = 0 || (call (s-1) r.un (zz25 M ws r true) && call (s-1) r.fork (zz25 M ws r false))
  else !gs.contains r.m || (if mode = 1 then call 0 r.un (zz25 M ws r true) else call 1 r.fork (zz25 M ws r false))

abbrev CValid (M T: Nat) (call: Nat → Nat → Ns → Bool):= ∀ k j l,call k j l = true → ¬ Weave M T k (l: Multiset Nat)

theorem zz98 {n a b: Nat} (ha: a < 2^n) (hb: b < 2^n) (eq: zz1 n a = zz1 n b): a = b:= by
  apply Nat.eq_of_testBit_eq; intro i; by_cases hi: i < n
  · have iff:= Finset.ext_iff.mp eq i; apply Bool.eq_iff_iff.mpr; simpa only [zz1,Finset.mem_filter,Finset.mem_range,hi,true_and] using iff
  · have pw:= Nat.pow_le_pow_right (by decide: 0 < 2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le pw),Nat.testBit_lt_two_pow (hb.trans_le pw)]

theorem zz198 {n g: Nat} (hb: g < 2^n) (hg: g ≠ 0): zz1 n g ≠ ∅:= by
  intro e; have eq: zz1 n 0 = ∅:= by ext i; simp [zz1]
  exact hg (zz98 hb (Nat.two_pow_pos n) (e.trans eq.symm))

structure FrameOK (M T s: Nat) (ws gs: Ns) (ps: List Point) (rs: List Rec) (mode: Nat) (call: Nat → Nat → Ns → Bool): Prop where
  points: Admissible M T ps
  width: ws.length ≤ 16
  groups: ∀ g ∈ gs,g < 2^ws.length
  bounds: ∀ r ∈ rs,r.m < 2^ws.length
  nohit: ∀ r ∈ rs,r.x ≠ T
  close: zz109 M (plane (fun _ => true) ps) ws.length gs ws (asAtoms ps ws rs) = true
  ptrs: ∀ r ∈ rs,ptrsOK M s ws gs mode call r = true

theorem zz168 {M T s mode: Nat} {ws gs: Ns} {ps: List Point} {rs: List Rec} {call: Nat → Nat → Ns → Bool}
    (f: FrameOK M T s ws gs ps rs mode call): StemCover M ps (value ws) (slots ws) (WildList ws.length gs (asAtoms ps ws rs)):= by
  apply zz312 f.width _ f.close
  rintro a ha; obtain ⟨r,hr,rfl⟩:= List.mem_map.mp ha; exact zz267 _ _ _ _ (f.bounds r hr)

theorem zz185 {ps: List Point} {ws gs: Ns} {rs: List Rec} {A: Nf} {x: Nat}
    (e: WildList ws.length gs (asAtoms ps ws rs) A x) (ca: Cares ws.length gs A): ∃ r ∈ rs,zz1 ws.length r.m = A ∧ r.x = x:= by
  obtain ⟨a,ha,hm,hx⟩:= e.resolve_left (by simpa using ca)
  obtain ⟨r,hr,rfl⟩:= List.mem_map.mp ha; exact ⟨r,hr,hm,hx⟩

theorem zz295 {M T s: Nat} {ws gs: Ns} {ps: List Point} {rs: List Rec} {call: Nat → Nat → Ns → Bool}
    (cv: CValid M T call) (f: FrameOK M T s ws gs ps rs 0 call) (full: 2^ws.length-1 ∈ gs): ¬Weave M T s (ws: Multiset Nat):= by
  rw [← zz75 ws]; apply zz139 f.points
  have care {A: Nf} (ha: A ⊆ slots ws): Cares ws.length gs A:= by
    refine ⟨_,full,fun i hi => ?_⟩; have il:= Finset.mem_range.mp (ha hi); simp [zz1,Nat.testBit_two_pow_sub_one,il]
  refine ⟨zz168 f,?_,?_,?_⟩
  · intro A sub _ e; obtain ⟨r,hr,_,h⟩:= zz185 e (care sub); exact f.nohit r hr h
  · intro hs A x sub _ e z op; obtain ⟨r,hr,rfl,rfl⟩:= zz185 e (care sub)
    have hc: call (s-1) r.un (zz25 M ws r true) = true ∧ call (s-1) r.fork (zz25 M ws r false) = true:= by simpa [ptrsOK,Nat.ne_of_gt hs] using f.ptrs r hr
    rw [← zz278 op]; exact cv _ _ _ hc.1
  · intro hs A x sub _ e; obtain ⟨r,hr,rfl,rfl⟩:= zz185 e (care sub)
    have hc: call (s-1) r.un (zz25 M ws r true) = true ∧ call (s-1) r.fork (zz25 M ws r false) = true:= by simpa [ptrsOK,Nat.ne_of_gt hs] using f.ptrs r hr
    rw [← zz279 M ws r]; exact cv _ _ _ hc.2

theorem zz127 {M T s mode: Nat} {ws gs: Ns} {ps: List Point} {rs: List Rec} {call: Nat → Nat → Ns → Bool}
    (f: FrameOK M T s ws gs ps rs mode call) (ne: 0 ∉ gs) {A: Nf} (h: ∃ g ∈ gs,A = zz1 ws.length g) (eq: A = ∅): False:= by
  obtain ⟨g,hg,rfl⟩:= h; exact zz198 (f.groups g hg) (fun u => ne (u ▸ hg)) eq

theorem zz248 {M T s mode: Nat} {ws gs: Ns} {ps: List Point} {rs: List Rec} {call: Nat → Nat → Ns → Bool}
    (f: FrameOK M T s ws gs ps rs mode call) {A: Nf} {x: Nat}
    (e: WildList ws.length gs (asAtoms ps ws rs) A x) (h: ∃ g ∈ gs,A = zz1 ws.length g): ∃ r ∈ rs,zz1 ws.length r.m = A ∧ r.x = x ∧ r.m ∈ gs:= by
  obtain ⟨g,hg,eq⟩:= h; obtain ⟨r,hr,m,v⟩:= zz185 e (show Cares ws.length gs A from ⟨g,hg,eq ▸ Finset.Subset.refl _⟩)
  have he:= zz98 (f.bounds r hr) (f.groups g hg) (m.trans eq); exact ⟨r,hr,m,v,he ▸ hg⟩

theorem zz334 {M T: Nat} {ws gs: Ns} {ps: List Point} {rs: List Rec} {call: Nat → Nat → Ns → Bool}
    (cv: CValid M T call) (f: FrameOK M T 1 ws gs ps rs 1 call) (no: 0 ∉ gs) (policy: Policy M T ws true gs): ¬Weave M T 1 (ws: Multiset Nat):= by
  have imp (h: MonoOn M T ws): False:= by
    obtain ⟨e,ek,en⟩:= zz165 h; exact zz127 f no (policy e (fun _ => en)) ek
  rw [←zz75 ws]; apply zz139 f.points
  refine ⟨zz168 f,?_,?_,?_⟩
  · intro A ha p _; exact imp (zz228 ha p)
  · intro _ A x ha p e z op tail; obtain ⟨w,ek,en⟩:= zz274 ha p op tail
    obtain ⟨g,hg,hh⟩:= policy w (fun _ => en)
    obtain ⟨r,hr,rfl,rfl,hm⟩:= zz248 f e ⟨g,hg,ek.symm.trans hh⟩
    have hc: call 0 r.un (zz25 M ws r true) = true:= by simpa [ptrsOK,hm] using f.ptrs r hr
    exact cv _ _ _ hc (zz278 op ▸ tail)
  · intro _ A x ha p _ tail; exact imp (zz173 ha p tail)

theorem zz333 {M T: Nat} {ws gs: Ns} {ps: List Point} {rs: List Rec} {call: Nat → Nat → Ns → Bool}
    (cv: CValid M T call) (f: FrameOK M T 2 ws gs ps rs 2 call) (no: 0 ∉ gs) (policy: Policy M T ws false gs): ¬Weave M T 2 (ws: Multiset Nat):= by
  rw [←zz75 ws]; apply zz139 f.points
  refine ⟨zz168 f,?_,?_,?_⟩
  · intro A ha p _; obtain ⟨e,ek,_⟩:= zz165 (zz228 ha p); exact zz127 f no (policy e (by simp)) ek
  · intro _ A x ha p _ z op tail
    obtain ⟨e,ek⟩:= zz309 ha p op (tail.uni (zz17 M T (List.range 36)) (by decide)); exact zz127 f no (policy e (by simp)) ek
  · intro _ A x ha p ee tail; obtain ⟨L,ro,ek⟩:= zz285 ha p (tail.uni (zz17 M T (List.range 36)) (by decide))
    obtain ⟨e,em,_⟩:= zz140 ro; obtain ⟨g,hg,hh⟩:= policy e (by simp)
    obtain ⟨r,hr,rfl,rfl,hm⟩:= zz248 f ee ⟨g,hg,(em.trans ek).symm.trans hh⟩
    have hc: call 1 r.fork (zz25 M ws r false) = true:= by simpa [ptrsOK,hm] using f.ptrs r hr
    exact cv _ _ _ hc (zz279 M ws r ▸ tail)

structure Past (M T: Nat) where
  budget: Nat
  ws: Ns
  no: ¬ Weave M T budget (ws: Multiset Nat)

def zz69 (M T p q: Nat):= Nat.blt p 36 && Nat.blt q 36 && M.testBit p && M.testBit q && T.testBit p && !T.testBit q

theorem zz47 {M T p q: Nat} (h: zz69 M T p q = true): zz57 M T (p,q):= by simpa [zz69,zz57,DownBit,Nat.blt_eq,and_assoc] using h

def monoCut (M T: Nat) (ws: Ns) (v: Nat):= let p:= v &&& 63; let q:= v >>> 6
  zz69 M T p q && Nat.beq (delta (slab ws) (bands ws.length) p q) 0

theorem zz291 {M T: Nat} {ws: Ns} {v: Nat} (h: monoCut M T ws v = true): ¬ Weave M T 0 (ws: Multiset Nat):= by
  obtain ⟨hp,hq⟩:= Bool.and_eq_true_iff.mp h
  obtain ⟨a,b,_,_,ht⟩:= zz47 hp
  intro w; obtain ⟨x,hx,hd⟩:= w.mono rfl ht
  obtain ⟨i,hi,rfl⟩:= List.getElem_of_mem (by simpa using hx: x ∈ ws)
  have t:= congrArg (fun z: Nat => z.testBit (36*i)) (Nat.beq_eq.mp hq)
  simpa [zz186 ws i _ _ hi a b,hd.1,hd.2] using t

def zz101 (M T: Nat) (bk: Nat → ProofTag) (ps: List Point) (refs: Nat → Option (Past M T)) (s code: Nat) (ws: Ns):=
  let id:= code >>> 2
  match code &&& 3 with
  | 0 => match refs id with
    | none => false
    | some e => Nat.beq s e.budget && ws == e.ws
  | 1 => if Nat.beq s 1 then zz125 M T bk ps ws id else Nat.beq s 2 && zz161 M T bk ps ws id
  | 2 => Nat.beq s 0 && monoCut M T ws id
  | _ => false

theorem zz63 (M T: Nat) (bk: Nat → ProofTag) (ps: List Point) (refs: Nat → Option (Past M T))
    (ok: ∀ a ∈ ps,zz57 M T a): CValid M T (zz101 M T bk ps refs):= by
  intro s j ws h
  unfold zz101 at h; dsimp only at h; split at h
  · split at h
    · contradiction
    · rename_i e he; obtain ⟨hs,hw⟩:= Bool.and_eq_true_iff.mp h; rw [Nat.beq_eq.mp hs,beq_iff_eq.mp hw]; exact e.no
  · split at h
    · rename_i h1; rw [Nat.beq_eq.mp h1]; exact zz210 ok h
    · obtain ⟨hs,hh⟩:= Bool.and_eq_true_iff.mp h; rw [Nat.beq_eq.mp hs]; exact zz225 ok hh (by decide)
  · obtain ⟨hs,hh⟩:= Bool.and_eq_true_iff.mp h; rw [Nat.beq_eq.mp hs]; exact zz291 hh
  · contradiction

def zz84: List Atom → (List Atom → Bool) → Bool
  | [],f => f []
  | a::r,f => st a.m fun m => st a.x fun x => st a.lo fun lo => st a.hi fun hi => st a.outside fun o =>
    zz84 r fun t => f (⟨m,x,lo,hi,o⟩::t)

theorem zz121 (l: List Atom) (f: List Atom → Bool): zz84 l f = f l:= by
  induction l generalizing f with
  | nil => rfl
  | cons a r ih => simp only [zz84,st_eq,ih]

def zz153 (M T: Nat) (ws gs: Ns) (ps: List Point) (rs: List Rec):=
  (ps.all fun z => zz69 M T z.1 z.2) && Nat.ble ws.length 16 &&
  gs.all (fun g => Nat.blt g (2^ws.length)) && rs.all (fun r => Nat.blt r.m (2^ws.length) && !Nat.beq r.x T)

def zz108 (M: Nat) (ws gs: Ns) (ps: List Point) (rs: List Rec):=
  st (plane (fun _ => true) ps) fun g => zz84 (asAtoms ps ws rs) (zz109 M g ws.length gs ws)

theorem zz257 {M T s mode: Nat} {ws gs: Ns} {ps: List Point} {rs: List Rec} {call: Nat → Nat → Ns → Bool}
    (misc: zz153 M T ws gs ps rs = true) (tab: zz108 M ws gs ps rs = true)
    (br: rs.all (ptrsOK M s ws gs mode call) = true): FrameOK M T s ws gs ps rs mode call:= by
  obtain ⟨⟨⟨obs,width⟩,groups⟩,r⟩:= by simpa only [zz153,Bool.and_eq_true,Nat.ble_eq] using misc
  have po (a: Point) (ha: a ∈ ps):= zz47 (List.all_eq_true.mp obs a ha)
  have rv (a: Rec) (ha: a ∈ rs):= Bool.and_eq_true_iff.mp (List.all_eq_true.mp r a ha)
  refine ⟨fun a ha => ⟨(po a ha).2.2.1,(po a ha).2.2.2.1,diffDir (po a ha).2.2.2.2⟩,width,fun g hg => Nat.blt_eq.mp (List.all_eq_true.mp groups g hg),fun a ha => Nat.blt_eq.mp (rv a ha).1,fun a ha => ?_,?_,List.all_eq_true.mp br⟩
  · have hh:= (rv a ha).2; intro eq; rw [eq,Nat.beq_refl] at hh; contradiction
  · simpa only [zz108,st_eq,zz121] using tab

structure Packet where
  ws: Ns
  groups: Ns
  points: List Point
  rows: List Rec
  cert: Nat

def Packet.common (d: Packet) (M T s mode: Nat) (call: Nat → Nat → Ns → Bool):=
  zz153 M T d.ws d.groups d.points d.rows && zz108 M d.ws d.groups d.points d.rows && d.rows.all (ptrsOK M s d.ws d.groups mode call)

theorem Packet.commonOK (d: Packet) {M T s mode: Nat} {call: Nat → Nat → Ns → Bool} (h: d.common M T s mode call = true): FrameOK M T s d.ws d.groups d.points d.rows mode call:= by
  obtain ⟨⟨a,b⟩,c⟩:= by simpa only [Packet.common,Bool.and_eq_true] using h
  exact zz257 a b c

def Packet.chk (d: Packet) (M T s: Nat) (bk: Nat → ProofTag) (ps: List Point) (call: Nat → Nat → Ns → Bool):=
  if s = 1 then d.common M T 1 1 call && !d.groups.contains 0 && zz76 M T bk ps d.ws d.groups true d.cert
  else if s = 2 then d.common M T 2 2 call && !d.groups.contains 0 && zz76 M T bk ps d.ws d.groups false d.cert
  else d.common M T s 0 call && d.groups.contains (2^d.ws.length-1)

theorem Packet.no (d: Packet) (M T s: Nat) (bk: Nat → ProofTag) (ps: List Point) (call: Nat → Nat → Ns → Bool)
    (ok: ∀ a ∈ ps,zz57 M T a) (cv: CValid M T call) (hc: d.chk M T s bk ps call = true): ¬Weave M T s (d.ws: Multiset Nat):= by
  unfold Packet.chk at hc
  split at hc
  · rename_i h; subst s; obtain ⟨⟨a,b⟩,c⟩:= by simpa only [Bool.and_eq_true] using hc
    exact zz334 cv (d.commonOK a) (by simpa using b) (zz166 ok c)
  · split at hc
    · rename_i h; subst s; obtain ⟨⟨a,b⟩,c⟩:= by simpa only [Bool.and_eq_true] using hc
      exact zz333 cv (d.commonOK a) (by simpa using b) (zz166 ok c)
    · obtain ⟨a,b⟩:= Bool.and_eq_true_iff.mp hc; exact zz295 cv (d.commonOK a) (List.contains_iff_mem.mp b)

def sweep {α: Type} (f: α → α → Bool): List α → Bool
  | [] => true
  | a::r => f a a && r.all (f a) && sweep f r

theorem zz301 {α: Type} (f: α → α → Bool) (hc: ∀ a b,f a b = f b a) (l: List α) :
    sweep f l = true ↔ ∀ a ∈ l, ∀ b ∈ l,f a b = true:= by
  induction l with
  | nil => simp [sweep]
  | cons a r ih =>
    simp only [sweep,Bool.and_eq_true,List.all_eq_true,ih]
    constructor
    · rintro ⟨⟨aa,ar⟩,rr⟩ x hx y hy
      rcases List.mem_cons.mp hx with rfl|hx0 <;> rcases List.mem_cons.mp hy with rfl|hy
      · exact aa
      · exact ar _ hy
      · rw [hc]; exact ar _ hx0
      · exact rr _ hx0 _ hy
    · intro h; exact ⟨⟨h _ (by simp) _ (by simp),fun _ hq => h _ (by simp) _ (by simp [hq])⟩,fun _ hp _ hq => h _ (by simp [hp]) _ (by simp [hq])⟩

theorem binSym (o: Bool) (a b: Nat): binVal o a b = binVal o b a:= by cases o <;> simp [binVal,Nat.and_comm,Nat.or_comm]

theorem trySym (M u t: Nat) (xs: List Atom) (a b: Atom) (g: Bool): tryGate M u t xs a b g = tryGate M u t xs b a g:= by
  unfold tryGate
  rw [binSym g a.x b.x,binSym g a.lo b.lo,binSym g a.hi b.hi,Nat.or_comm a.m b.m]
  ac_rfl

theorem wildSym (M u: Nat) (gs: Ns) (xs: List Atom) (a b: Atom): zz110 M u gs xs a b = zz110 M u gs xs b a:= by
  simp only [zz110,st_eq]
  rw [Nat.and_comm a.m b.m,Nat.or_comm a.m b.m,Nat.and_comm a.outside b.outside,trySym _ _ _ _ a b false,trySym _ _ _ _ a b true]

def zz238 (M U n: Nat) (gs ws: Ns) (xs: List Atom):=
  (List.range n).all (fun i => !fits gs (2^i) || found xs (2^i) (ws.getD i 0)) && sweep (zz110 M U gs xs) xs

theorem zz266 (M U n: Nat) (gs ws: Ns) (xs: List Atom): zz238 M U n gs ws xs = zz109 M U n gs ws xs:= by
  unfold zz238 zz109; congr 1; apply Bool.eq_iff_iff.mpr
  simp only [zz301 _ (wildSym M U gs xs),List.all_eq_true]

def bindNs: Ns → (Ns → Bool) → Bool
  | [],f => f []
  | n::r,f => st n fun v => bindNs r fun t => f (v::t)

def bindPts: List Point → (List Point → Bool) → Bool
  | [],f => f []
  | p::r,f => st p.1 fun a => st p.2 fun b => bindPts r fun t => f ((a,b)::t)

def zz188: List Rec → (List Rec → Bool) → Bool
  | [],f => f []
  | p::r,f => st p.m fun m => st p.x fun x => st p.un fun n => st p.fork fun d => zz188 r fun t => f (⟨m,x,n,d⟩::t)

theorem zz315 (l: Ns) (f: Ns → Bool): bindNs l f = f l:= by induction l generalizing f <;> simp [bindNs,st_eq, *]
theorem zz223 (l: List Point) (f: List Point → Bool): bindPts l f = f l:= by induction l generalizing f <;> simp [bindPts,st_eq, *]
theorem zz268 (l: List Rec) (f: List Rec → Bool): zz188 l f = f l:= by induction l generalizing f <;> simp [zz188,st_eq, *]

def colsFor (ps: List Point) (b: Nat → Nat) (n: Nat):= (List.range n).map fun i => (i,(pLo ps (b i) ^^^ pHi ps (b i)) <<< i)

def zz73 (m: Nat): List Point → Nat
  | [] => 0
  | (i,x)::r => (if m.testBit i then 0 else x) ||| zz73 m r

theorem zz289 (m: Nat) (l r: List Point): zz73 m (l++r) = zz73 m l ||| zz73 m r:= by
  induction l with
  | nil => simp [zz73]
  | cons p l ih => cases p; simp [zz73,ih,Nat.or_assoc]

theorem cols_eq (ps: List Point) (b: Nat → Nat) (n m: Nat): zz73 m (colsFor ps b n) = zz115 b ps m n:= by
  induction n with
  | zero => rfl
  | succ n ih => simp only [colsFor,List.range_succ,List.map_append,zz289,List.map_cons,List.map_nil,zz73,Nat.or_zero,zz115]; exact congrArg (fun x => x ||| _) ih

def observationBits (ps: List Point) (f: Point → Nat): Nat:=
  ps.foldr (fun p t => f p ||| (t <<< 16)) 0

theorem observationBits_eq (ps: List Point) (w: Nat) (side: Bool):
    observationBits ps (fun p => (w >>> (if side then p.1 else p.2)) &&& 1) =
      plane (fun p => w.testBit (if side then p.1 else p.2)) ps:= by
  have bit (x j: Nat): (x >>> j) &&& 1 = if x.testBit j then 1 else 0:= by
    rw [Nat.and_one_is_mod]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h: (x >>> j) % 2 < 2:= Nat.mod_lt _ (by decide)
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.shiftRight_eq_div_pow] at h
    split <;> simp_all <;> omega
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change ((w >>> (if side then p.1 else p.2)) &&& 1) |||
      (observationBits ps (fun q => (w >>> (if side then q.1 else q.2)) &&& 1) <<< 16) = _
    rw [bit,ih]
    rfl

def zz256 (ps: List Point) (cs: List Point) (rs: List Rec):= rs.map fun r => (⟨r.m,r.x,observationBits ps (fun p => (r.x >>> p.1) &&& 1),observationBits ps (fun p => (r.x >>> p.2) &&& 1),zz73 r.m cs⟩: Atom)

def zz235 (M: Nat) (ws gs: Ns) (ps: List Point) (rs: List Rec):=
  bindPts (colsFor ps (value ws) ws.length) fun cs => st (plane (fun _ => true) ps) fun g => zz84 (zz256 ps cs rs) (zz238 M g ws.length gs ws)

theorem zz264 (M: Nat) (ws gs: Ns) (ps: List Point) (rs: List Rec): zz235 M ws gs ps rs = zz108 M ws gs ps rs:= by
  simp only [zz235,zz223,zz108,st_eq,zz121,zz256,asAtoms,zz205,cols_eq,zz266,
    show ∀ x, observationBits ps (fun p => (x >>> p.1) &&& 1) = pLo ps x from fun x => observationBits_eq ps x true,
    show ∀ x, observationBits ps (fun p => (x >>> p.2) &&& 1) = pHi ps x from fun x => observationBits_eq ps x false]

def rapid (d: Packet) (M T s: Nat) (bk: Nat → ProofTag) (ps: List Point) (call: Nat → Nat → Ns → Bool):=
  bindNs d.ws fun ws => bindNs d.groups fun gs => bindPts d.points fun pv => zz188 d.rows fun rs =>
  let mode:= if Nat.beq s 1 then 1 else if Nat.beq s 2 then 2 else 0
  zz153 M T ws gs pv rs && zz235 M ws gs pv rs && rs.all (ptrsOK M s ws gs mode call) &&
    (if mode == 0 then gs.contains (2^ws.length-1) else !gs.contains 0 && zz76 M T bk ps ws gs (mode == 1) d.cert)

theorem zz320 (d: Packet) (M T s: Nat) (bk: Nat → ProofTag) (ps: List Point) (call: Nat → Nat → Ns → Bool) :
    rapid d M T s bk ps call = d.chk M T s bk ps call:= by
  simp only [rapid,zz315,zz268,zz223,zz264,Packet.chk,Packet.common]
  by_cases a: s = 1 <;> by_cases b: s = 2 <;> simp_all [Bool.and_assoc,Nat.beq_eq]

theorem rapidNo (d: Packet) (M T s: Nat) (bk: Nat → ProofTag) (ps: List Point) (call: Nat → Nat → Ns → Bool)
    (ok: ∀ a ∈ ps,zz57 M T a) (cv: CValid M T call) (hc: rapid d M T s bk ps call = true): ¬Weave M T s (d.ws: Multiset Nat):= by
  rw [zz320] at hc; exact d.no M T s bk ps call ok cv hc

abbrev PosNeed (ps: List Point) (b: Nat → Nat) (U A: Nf) (x: Nat):= ∀ d ∈ ps,
  DownBit x d.1 d.2 ∨ ∃ i ∈ U,i ∉ A ∧ DownBit (b i) d.1 d.2

structure PosCover (M: Nat) (ps: List Point) (b: Nat → Nat) (U: Nf) (E: Nf → Nat → Prop): Prop where
  atom: ∀ i ∈ U,E {i} (b i)
  gate: ∀ {A B a c z},E A a → E B c → Disjoint A B → z ∈ bopM M a c → z ≠ a → z ≠ c → PosNeed ps b U (A ∪ B) z → E (A ∪ B) z

theorem zz13.posCover {M: Nat} {ps: List Point} {b: Nat → Nat} {U A: Nf} {x: Nat} {E: Nf → Nat → Prop}
    (cat: PosCover M ps b U E) (h: zz13 M b A x) (sub: A ⊆ U) (need: PosNeed ps b U A x): E A x:= by
  induction h with
  | leaf i => exact cat.atom i (sub (by simp))
  | @branch A B a c z pl pr hd op na nb il ir =>
    have al: A ⊆ U:= fun _ h => sub (Finset.mem_union_left _ h)
    have br: B ⊆ U:= fun _ h => sub (Finset.mem_union_right _ h)
    apply cat.gate (il al ?_) (ir br ?_) hd op na nb need
    · intro d hm; rcases need d hm with hz | ⟨i,hi,hn,hv⟩
      · rcases zz66 M d.1 d.2 a c z op hz with h|h; exact Or.inl h
        obtain ⟨i,hi,hx⟩:= pr.dir h; exact Or.inr ⟨i,br hi,fun l => Finset.disjoint_left.mp hd l hi,hx⟩
      · exact Or.inr ⟨i,hi,fun hh => hn (Finset.mem_union_left _ hh),hv⟩
    · intro d hm; rcases need d hm with hz | ⟨i,hi,hn,hv⟩
      · rcases zz66 M d.1 d.2 a c z op hz with h|h
        · obtain ⟨i,hi,hx⟩:= pl.dir h; exact Or.inr ⟨i,al hi,fun r => Finset.disjoint_left.mp hd hi r,hx⟩
        · exact Or.inl h
      · exact Or.inr ⟨i,hi,fun hh => hn (Finset.mem_union_right _ hh),hv⟩

structure PT where
  m: Nat
  x: Nat
  link: Nat
structure LinkObs where
  a: Nat
  b: Nat
  c: Nat
  d: Nat
structure zz44 where
  group: Nat
  tests: List LinkObs
  terms: List PT

def zz44.pts (f: zz44):= f.tests.map fun e => (e.a,e.b)
def ptHas (xs: List PT) (m x: Nat):= xs.any fun e => Nat.beq e.m m && Nat.beq e.x x

def isDown (x p q: Nat):= x.testBit p && !x.testBit q

theorem zz251 {x p q: Nat}: isDown x p q = true ↔ DownBit x p q:= by simp [isDown,DownBit]

def posTry (M slab0 bands0 g v n: Nat) (ps: List Point) (es: List PT) (a c z: Nat): Bool:=
  Nat.beq z 0 || Nat.beq z M || Nat.beq z a || Nat.beq z c || ptHas es v z ||
    ps.any fun p => !isDown z p.1 p.2 && Nat.beq (delta slab0 bands0 p.1 p.2 &&& scatter (zz61 g v) n) 0

def posPair (M b u n: Nat) (f: zz44) (a c: PT):= !Nat.beq (a.m &&& c.m) 0 ||
  (posTry M b u f.group (a.m ||| c.m) n f.pts f.terms a.x c.x (a.x &&& c.x) && posTry M b u f.group (a.m ||| c.m) n f.pts f.terms a.x c.x (a.x ||| c.x))

def zz142 (M: Nat) (ws: Ns) (f: zz44):=
  Nat.blt f.group (2^ws.length) && f.tests.all (fun p => Nat.blt p.a 36 && Nat.blt p.b 36) &&
  f.terms.all (fun e => Nat.blt e.m (2^ws.length)) &&
  (List.range ws.length).all (fun i => !f.group.testBit i || ptHas f.terms (2^i) (value ws i)) &&
  st (slab ws) fun b => st (bands ws.length) fun u => f.terms.all fun a => f.terms.all (posPair M b u ws.length f a)

abbrev PListed (n: Nat) (es: List PT) (A: Nf) (x: Nat):= ∃ e ∈ es,zz1 n e.m = A ∧ e.x = x

theorem zz246 {M: Nat} {ws: Ns} {f: zz44} (h: zz142 M ws f = true) :
    PosCover M f.pts (value ws) (zz1 ws.length f.group) (PListed ws.length f.terms):= by
  simp only [zz142,st_eq,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg,dom⟩,eb⟩,base⟩,close⟩:= h
  have hit {A x: Nat} (h: ptHas f.terms A x = true): PListed ws.length f.terms (zz1 ws.length A) x:= by
    obtain ⟨v,hv,hh⟩:= List.any_eq_true.mp h
    obtain ⟨a,b⟩:= Bool.and_eq_true_iff.mp hh; rw [Nat.beq_eq] at a b
    exact ⟨v,hv,by rw [a],b⟩
  constructor
  · intro i hi; obtain ⟨ir,ib⟩:= Finset.mem_filter.mp hi
    have hb:= List.all_eq_true.mp base i ir; simp only [ib,Bool.not_true,Bool.false_or] at hb
    have eq: zz1 ws.length (2^i) = {i}:= by
      ext j; simp only [zz1,Finset.mem_filter,Finset.mem_range,Nat.testBit_two_pow,decide_eq_true_eq,Finset.mem_singleton]
      constructor; intro h; exact h.2.symm; rintro rfl; exact ⟨Finset.mem_range.mp ir,rfl⟩
    exact eq ▸ hit hb
  · rintro A B a0 c0 z ⟨a,ha,rfl,rfl⟩ ⟨c,hc,rfl,rfl⟩ hd op na nc need
    have g:= List.all_eq_true.mp (List.all_eq_true.mp close a ha) c hc
    have dis:= zz157 (Nat.blt_eq.mp (List.all_eq_true.mp eb a ha)) hd
    simp only [posPair,dis,Nat.beq_refl,Bool.not_true,Bool.false_or,Bool.and_eq_true] at g
    have test (hh: posTry M (slab ws) (bands ws.length) f.group (a.m ||| c.m) ws.length f.pts f.terms a.x c.x z = true) :
        PListed ws.length f.terms (zz1 ws.length a.m ∪ zz1 ws.length c.m) z:= by
      have nz:= (Finset.mem_filter.mp op).2
      simp only [posTry,Bool.or_eq_true,Nat.beq_eq] at hh
      rcases hh with ((((h|h)|h)|h)|h)|h
      · exact False.elim (nz.1 h)
      · exact False.elim (nz.2 h)
      · exact False.elim (na h)
      · exact False.elim (nc h)
      · rw [←zz88]; exact hit h
      · obtain ⟨pq,hpq,hh⟩:= List.any_eq_true.mp h
        obtain ⟨deny,zero⟩:= Bool.and_eq_true_iff.mp hh
        rcases need pq hpq with d | ⟨i,hi,ho,dir⟩
        · rw [zz251.mpr d] at deny; contradiction
        · obtain ⟨v,hv,rfl⟩:= List.mem_map.mp hpq
          obtain ⟨p0,p1⟩:= Bool.and_eq_true_iff.mp (List.all_eq_true.mp dom v hv)
          obtain ⟨ir,mem⟩:= Finset.mem_filter.mp hi; have inn:= Finset.mem_range.mp ir
          have no: (a.m ||| c.m).testBit i = false:= by simpa [zz1,inn] using ho
          have md:= zz231.mpr ⟨mem,no⟩
          have v0:= congrArg (fun t: Nat => t.testBit (36*i)) (Nat.beq_eq.mp zero)
          have e: value ws i = ws[i]:= by simp [value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inn]
          rw [e] at dir
          simp [zz186 ws i _ _ inn (Nat.blt_eq.mp p0) (Nat.blt_eq.mp p1),zz126,inn,md,dir.1,dir.2] at v0
    rcases (by simpa [bopM] using (Finset.mem_filter.mp op).1: z = a.x &&& c.x ∨ z = a.x ||| c.x) with h|h
    · exact test (h ▸ g.1)
    · exact test (h ▸ g.2)

abbrev AllTerms (_: Nf) (_: Nat): Prop:= True

theorem zz120 (M: Nat) (ws: Ns): StemCover M [] (value ws) (slots ws) AllTerms:= ⟨by simp [AllTerms],by simp [AllTerms]⟩

def withAll (n: Nat):= 2^n-1

theorem posAll (n: Nat): zz1 n (withAll n) = Finset.range n:= by ext i; simp [zz1,withAll,Nat.testBit_two_pow_sub_one]

def zz128 (M T: Nat) (ws: Ns) (f: zz44):= Nat.beq f.group (withAll ws.length) && zz142 M ws f &&
  f.tests.all (fun e => zz69 M T e.a e.b) && f.terms.all (fun z => !Nat.beq z.x T)

theorem zz304 {M T: Nat} {ws: Ns} {f: zz44} (h: zz128 M T ws f = true): ¬Weave M T 0 (ws: Multiset Nat):= by
  obtain ⟨⟨⟨all,tab⟩,obs⟩,no⟩:= by simpa only [zz128,Bool.and_eq_true,Nat.beq_eq] using h
  have eq: zz1 ws.length f.group = slots ws:= all ▸ posAll _
  rw [←zz75 ws]; apply zz139 (ps:=[]) (by simp [Admissible])
  refine ⟨zz120 M ws,?_,by omega,by omega⟩
  intro A ha src _
  have oo:= src.posCover (zz246 tab) (eq ▸ ha) (by
    intro d hd; obtain ⟨j,hj,rfl⟩:= List.mem_map.mp hd
    exact Or.inl (zz47 (List.all_eq_true.mp obs j hj)).2.2.2.2)
  obtain ⟨e,he,_,eqT⟩:= oo
  have hn:= List.all_eq_true.mp no e he; rw [eqT,Nat.beq_refl] at hn; contradiction

def zz114 (ws: Ns) (A p q: Nat):= Nat.beq (delta (slab ws) (bands ws.length) p q &&& zz61 (bands ws.length) (scatter A ws.length)) 0

theorem zz180 {ws: Ns} {A p q v: Nat} (hp: p < 36) (hq: q < 36)
    (ok: zz114 ws A p q = true) (hv: v ∈ RawStock (value ws) (slots ws) (zz1 ws.length A)): ¬DownBit v p q:= by
  obtain ⟨i,hi,rfl⟩:= Multiset.mem_map.mp hv; obtain ⟨hin,hout⟩:= Finset.mem_sdiff.mp (show i ∈ slots ws \ zz1 ws.length A from hi)
  have il:= Finset.mem_range.mp hin
  have hm: A.testBit i = false:= by simpa [zz1,il] using hout
  have off: (zz61 (bands ws.length) (scatter A ws.length)).testBit (36*i) = true:= zz231.mpr ⟨bandBit _ _ il,by simp [zz126,il,hm]⟩
  intro d
  have bad:= congrArg (fun x: Nat => x.testBit (36*i)) (Nat.beq_eq.mp ok)
  have val: value ws i = ws[i]:= by simp [value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem il]
  rw [val] at d
  simp [zz186 ws i _ _ il hp hq,d.1,d.2,off] at bad

def zz169 (M T: Nat) (ws: Ns) (g: Nat) (e: LinkObs):=
  zz69 M T e.c e.a && zz69 M T e.b e.d && zz114 ws g e.c e.a && zz114 ws g e.b e.d

theorem zz234 {M T g h z: Nat} {ws: Ns} {e: LinkObs} (ok: zz169 M T ws g e = true)
    (inv: z ∈ uopM M h) (tail: Weave M T 0 (z ::ₘ RawStock (value ws) (slots ws) (zz1 ws.length g))): DownBit h e.a e.b:= by
  obtain ⟨⟨⟨u,v⟩,a⟩,b⟩:= by simpa only [zz169,Bool.and_eq_true] using ok
  have flip (p q: Nat) (d: zz57 M T (p,q)) (o: zz114 ws g p q = true): DownBit h q p:= by
    obtain ⟨x,hx,hh⟩:= tail.mono rfl d.2.2.2.2
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact zz113 inv d.2.2.1 d.2.2.2.1 hh
    · exact False.elim (zz180 d.1 d.2.1 o hx hh)
  exact ⟨(flip _ _ (zz47 u) a).1,(flip _ _ (zz47 v) b).2⟩

def zz272 (M: Nat) (ws: Ns) (f: zz44) (call: Nat → Nat → Ns → Bool) (p: PT):=
  !Nat.beq p.m f.group || !f.tests.all (fun d => isDown p.x d.a d.b) ||
    call 0 p.link (putWord (M ^^^ p.x) (zz85 p.m ws 0))

def zz230 (M T: Nat) (ws: Ns) (f: zz44) (call: Nat → Nat → Ns → Bool):=
  zz142 M ws f && f.tests.all (zz169 M T ws f.group) && f.terms.all (zz272 M ws f call)

theorem zz290 {M T z: Nat} {ws: Ns} {f: zz44} {call: Nat → Nat → Ns → Bool} (cv: CValid M T call)
    (ok: zz230 M T ws f call = true) {x: Nat} (pure: zz13 M (value ws) (zz1 ws.length f.group) x) (inv: z ∈ uopM M x) :
    ¬Weave M T 0 (z ::ₘ RawStock (value ws) (slots ws) (zz1 ws.length f.group)):= by
  intro tail; obtain ⟨⟨tab,obs⟩,row⟩:= by simpa only [zz230,Bool.and_eq_true] using ok
  have pp (d: LinkObs) (hd: d ∈ f.tests): DownBit x d.a d.b:= zz234 (List.all_eq_true.mp obs d hd) inv tail
  obtain ⟨a,ha,groups,val⟩:= pure.posCover (zz246 tab) (Finset.Subset.refl _) (by intro d hd; obtain ⟨o,ho,rfl⟩:= List.mem_map.mp hd; exact Or.inl (pp _ ho))
  have hlim:= tab; simp only [zz142,Bool.and_eq_true] at hlim
  have mask:= zz98 (Nat.blt_eq.mp (List.all_eq_true.mp hlim.1.1.2 a ha)) (Nat.blt_eq.mp hlim.1.1.1.1) groups
  have allD: f.tests.all (fun d => isDown a.x d.a d.b) = true:= List.all_eq_true.mpr (fun d hd => zz251.mpr (val ▸ pp _ hd))
  have hr:= List.all_eq_true.mp row a ha
  simp only [zz272,mask,Nat.beq_refl,Bool.not_true,Bool.false_or,allD] at hr
  apply cv _ _ _ hr
  rw [putBag,skip_eq,show M ^^^ a.x = z from val ▸ (Finset.mem_singleton.mp (Finset.mem_filter.mp inv).1).symm]
  rw [←zz194] at tail; exact tail

def zz175 (M T: Nat) (ws gs: Ns) (fs: List zz44) (call: Nat → Nat → Ns → Bool):=
  gs.all (fun g => Nat.blt g (2^ws.length) && !Nat.beq g 0 && fs.any (fun f => Nat.beq f.group g)) && fs.all (fun f => zz230 M T ws f call)

theorem zz328 {M T: Nat} {ws gs: Ns} {fs: List zz44} {call: Nat → Nat → Ns → Bool} (cv: CValid M T call)
    (policy: Policy M T ws true gs) (ok: zz175 M T ws gs fs call = true): ¬Weave M T 1 (ws: Multiset Nat):= by
  obtain ⟨gk,fk⟩:= Bool.and_eq_true_iff.mp ok
  have nog (h: MonoOn M T ws): False:= by
    obtain ⟨e,ek,en⟩:= zz165 h; obtain ⟨g,hg,eh⟩:= policy e (fun _ => en)
    have v:= List.all_eq_true.mp gk g hg; simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at v
    exact zz198 v.1.1 (fun e => by rw [e,Nat.beq_refl] at v; simp at v) (eh.symm.trans ek)
  rw [←zz75 ws]; apply zz139 (ps:=[]) (by simp [Admissible]); refine ⟨zz120 M ws,?_,?_,?_⟩
  · intro A sub pure _; exact nog (zz228 sub pure)
  · intro _ A x sub pure _ z inv tail; obtain ⟨e,ek,en⟩:= zz274 sub pure inv tail
    obtain ⟨g,hg,h0⟩:= policy e (fun _ => en); obtain ⟨_,many⟩:= Bool.and_eq_true_iff.mp (List.all_eq_true.mp gk g hg)
    obtain ⟨f,hf,fe⟩:= List.any_eq_true.mp many
    have ge:= Nat.beq_eq.mp fe
    have eq: A = zz1 ws.length f.group:= ge ▸ ek.symm.trans h0
    rw [eq] at pure tail; exact zz290 cv (List.all_eq_true.mp fk f hf) pure inv tail
  · intro _ A x sub pure _ tail; exact nog (zz173 sub pure tail)

def blend (d: Packet) (fs: List zz44) (M T s: Nat) (bk: Nat → ProofTag) (ps: List Point) (call: Nat → Nat → Ns → Bool):=
  if s = 0 then fs.any (zz128 M T d.ws)
  else if s = 1 then zz76 M T bk ps d.ws d.groups true d.cert && zz175 M T d.ws d.groups fs call
  else rapid d M T s bk ps call

theorem blendNo (d: Packet) (fs: List zz44) (M T s: Nat) (bk: Nat → ProofTag) (ps: List Point) (call: Nat → Nat → Ns → Bool)
    (ok: ∀ a ∈ ps,zz57 M T a) (cv: CValid M T call) (hc: blend d fs M T s bk ps call = true): ¬Weave M T s (d.ws: Multiset Nat):= by
  unfold blend at hc; split at hc
  · rename_i h; subst s; obtain ⟨f,_,yes⟩:= List.any_eq_true.mp hc; exact zz304 yes
  · split at hc
    · rename_i h; subst s; obtain ⟨pol,inv⟩:= Bool.and_eq_true_iff.mp hc; exact zz328 cv (zz166 ok pol) inv
    · exact rapidNo _ _ _ _ _ _ _ ok cv hc

def kTag (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 32 then (if Nat.ble j 15 then (if Nat.ble j 7 then (if Nat.ble j 3 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x325030bb16f00104303002e09d02c02a02802602402202001e01c01a01801601401201000e00c00a008006004002000 else 0xcf1810cd0cb0c950d17f17d17b1791770c71750c51730c30c147917104700b09f00704550b0bf5090bd507477034505) else (if Nat.ble j 2 then 0xd919504f0d728b19300500306f19104d24918f3a537d47b18d3a33a118b06d0d50d31892470d104b049245187185183 else 0x7307105305101f00d0a91a71a50a71a30e50e30e11a119f0a50a319d19b0a11991970df0dd0db47d50f25124f24d24b)) else (if Nat.ble j 5 then (if Nat.ble j 4 then 0x3f303a0790ef03851b51947f3a75175154b35135110ed0eb1b31b11af1ad0550310360e91ab2a71a90e70772d7253075 else 0x3f73a93f507b1b90f905904a0480ad0f70f55210f348751f4850460440421b71b50400ab03e05700f4830f148151d03c) else (if Nat.ble j 6 then 0x1bf46752348925b0113ad30f30d30b2a94652592574633093ab0500ff0fd25508104e3f91bd1bb0fb05b04c0af07f07d else 0x5c1094c31c725f1071c505a0214911c30581c13ff0560540521051034c125d03346948f1012ab3fd48d5253fb00948b))) else (if Nat.ble j 11 then (if Nat.ble j 9 then (if Nat.ble j 8 then 0x8408208007e07c07a3831cf46b3811cd3af07807607407237f07031106e49306c06a4011cb0680660640620601c905e else 0x10d1d710b0ae2611d51d30350ac0aa0a80a60a40a20a008340309e1d109c09a09809609409202309008e08c08a088086) else (if Nat.ble j 10 then 0xd40d211305f0d00ce11140f0cc40d40b0ca0c80c63b10c40c20c00be10f0bc0ba05d0b80b640946d0b40b24074050b0 else 0xe60850e42630e21db41d31d0e01d941b4190de41731b4150dc4133b93853b73193173153130da3b54110d83b31150d6)) else (if Nat.ble j 13 then (if Nat.ble j 12 then 0x11211032510e32310c1dd10a1081061041021001190fe0fc0fa0f80f60f40f211732131f41f0f00ee2f90ec2ad0ea0e8 else 0x1443292d914214013e13c13a13832713613442113213012e12c12a06112812612412212011e38726511c11a118116114) else (if Nat.ble j 14 then 0x17817603903717417217016e16c01316a16816616416216015e11b15c15a15815615415215014e14c32b1df14a148146 else 0x1ac11d1aa1a81a61a41a21a019e19c19a19819602519419219018e18c18a2af18818618408718218017e17c1e12ff17a)))) else (if Nat.ble j 23 then (if Nat.ble j 19 then (if Nat.ble j 17 then (if Nat.ble j 16 then 0x11f1e21e01de1dc1da1d81d61d41d21d03011ce1cc1ca1c80891c61c41c21c032d1be1bc3bb1ba1b81b61b41b21b01ae else 0x1721020e20c20a08d08b1212082062042022001fe1fc1fa1f833155d1f61f432f1f21f01ee1ec1ea1e803b1e61e4015) else (if Nat.ble j 18 then 0x2301e522e33522c42522a3c31273c12282263bf1252244231e34952222203bd21e33302712321c21a218216214019212 else 0x2523c925024e24c24a24824633952b24424224023e23c23a23833723628f1292343c728d38946f2b15292323c5527427)) else (if Nat.ble j 21 then (if Nat.ble j 20 then 0x12d49927627427249727026e34106326c26a26833f03d26626426226025e25c25a33d25833b12b2563cb2911e7429254 else 0x2a029e29c29a2982962941e927734729239129034506528e28c28a28838f38d28638b28428228027e27c27a34303f278) else (if Nat.ble j 22 then 0x2932ca49b2c82c62674c52c42c22792c02be12f2bc2ba2b801b2b62b42b22b02ae42b1ef1ed1eb2ac2aa2a82a62a42a2 else 0x2f22f02ee2ec4cb1312ea2e82e62e44c92e200008f42f2e02de2dc2da2d82d63932d43cd2d242d4c72d01f12ce2db2cc))) else (if Nat.ble j 27 then (if Nat.ble j 25 then (if Nat.ble j 24 then 0x2b71fb1f913b2693123103cf13930e4cd30c13730a1353083063042b51333023002fe2fc2b32fa2f81f71f52f61f32f4 else 0x33e33c47109133a33833633434933233032e32c27b0671ff32a26b32813f32613d3241fd32232031e31c31a318316314) else (if Nat.ble j 26 then 0x36a3683663643624b536035e35c35a2010b13583563d33d152d35435235034b34e28734c28534a26d348346344342340 else 0x3a039e39c14339a39839643139439239038e14138c38a38838638438238037e37c49f37a37837637437237049d36e36c)) else (if Nat.ble j 29 then (if Nat.ble j 28 then 0x3d03953ce3cc2093ca2073c82053c63c43c23c02033be3bc3ba3b83b63b43b23b04333ae3ac3aa1473a83a63a43a2145 else 0x4024003fe3fc3fa3f83f63f43f23f03ee34f34d0694cf3ec3ea3973e83e60b33e43e220b3e03de3dc3da3d83d63d43d2) else (if Nat.ble j 30 then 0x43643443243042e14b42c42a42842642442242043541e41c41a41820d41641441241040e4b740c3d540a408406404149 else (if Nat.ble j 31 then 0x46246045e45c4d745a45845645420f4524374504d544e4d344c44a44844644444244043e43c43a4d14383db3d914d3d7 else 0x49249048e56548c4d948a27148848648448248047e47c47a47847647447235147046e46c26f43946a53146852f466464)))))) else (if Nat.ble j 48 then (if Nat.ble j 40 then (if Nat.ble j 36 then (if Nat.ble j 34 then (if Nat.ble j 33 then 0x4c602b4c42110294c24c04be4bc4ba4b84b64b44b22bb4b04ae3dd4ac4aa4a84a64a44a22b94a049e49c49a498496494 else 0x2d4fa4f84f64f44f22134f04ee4ec2df2bd4ea4e84e64e44e24e04de2dd4dc4da4d84d64d44d24d04ce3df4cc4ca4c8) else (if Nat.ble j 35 then 0x9335343b21752e52c52a52852652452252051e51c51a51851651451251050e50c50a5085065045025004fe4fc21502f else 0x56456256055e55c55a5585565545525504a354e54c54a5484a154621954454254053e53c53a53853604153453253006b)) else (if Nat.ble j 38 then (if Nat.ble j 37 then 0x59859659453359259058e58c21b58a5885865844dd58258057e57c14f57a57857657457257056e56c43d56a4db568566 else 0xb55c821f5c65c45c25c05be5bc5ba5b85b65b42735b221d3e15b02955ae5ac4a55aa5a85a65a45a25355a059e59c59a) else (if Nat.ble j 39 then 0x5f44df5f25f05ee5ec5ea5e85e65e42e15e25e05de5dc5da4435d85d63574415374a743f5d45d25d05ce3555cc1515ca else 0x62a6284456264e36244e162262061e61c61a61861661461261060e60c60a6086066046026003595fe5fc5fa5f81535f6))) else (if Nat.ble j 44 then (if Nat.ble j 42 then (if Nat.ble j 41 then 0x66065e65c53965a65865665465265064e39964c64a64864664464264063e63c63a63863663422163263062e62c4b9447 else 0x4a968e4eb68c68a4e96886866846826804e767e67c67a2972e367867667467267066e35b4e566c66a668666223664662) else (if Nat.ble j 43 then 0x6c06be6bc6ba6b86b60956b45416b253f6b06ae6ac6aa6a86a66a46a21556a053d69e69c69a22569869669469253b690 else 0x3e36ec6ea35d5476e86e66e44ed6e26e06de6dc6da6d86d65452754731572896d45436d26d06ce6cc6ca6c86c66c46c2)) else (if Nat.ble j 46 then (if Nat.ble j 45 then 0x72a72872672472272071e71c71a71871671471271070e70c70a7087067047027006fe6fc6fa6f86f66f46f26f06ee3e5 else 0x9744927f75a75875675475275027d74e74c74a74874674474274073e2bf73c22773a15973873673473273072e2e572c) else (if Nat.ble j 47 then 0x15d7887862c129978478278077e4ef15b77c77a77877677444d77277076e76c76a44b4ab76876676476254976075e75c else 0x7c47c27c015f7be7bc7ba7b87b67b44f17b27b07ae7ac7aa7a87a67a47a27a079e79c79a79879679479279078e78c78a)))) else (if Nat.ble j 56 then (if Nat.ble j 52 then (if Nat.ble j 50 then (if Nat.ble j 49 then 0x7fa7f87f67f47f27f07ee2817ec2297ea7e87e654b7e47e27e07de7dc7da7d87d67d47d24ad7d07ce7cc7ca7c84f37c6 else 0x3e782c82a82854f82682482282081e81c81a81881681481281045144f54d80e80c80a80880616180480222b8007fe7fc) else (if Nat.ble j 51 then 0x86486286085e85c85a85885685485235f85084e84c84a2838484f584684484284083e83c83a83883683483283045382e else 0x89a8984bb8962e78948924af89088e88c88a88855188688488288087e87c3e987a87887687487287086e86c86a868866)) else (if Nat.ble j 54 then (if Nat.ble j 53 then 0x8d48d28d08ce8cc8ca8c88c68c48c28c08be5538bc8ba8b88b63038b48b28b08ae8ac8aa8a88a68a48a28a089e2c389c else 0x90a9089065559049029008fe8fc8fa8f88f68f48f28f04b18ee4bd8ec39b2e98ea8e88e68e48e28e08de8dc8da8d88d6) else (if Nat.ble j 55 then 0x93c93a9389369349323653632c593092e36192c92a92892692422f92292091e22d91c91a91891691491291090e90c163 else 0x96e96c96a9689663eb96496296095e36995c95a95895695495245536795094e94c94a94894623394416523194294093e))) else (if Nat.ble j 60 then (if Nat.ble j 58 then (if Nat.ble j 57 then 0x9969949923ef99098e98c98a98898636d98498298097e97c0b745997a09b9780992fd2fb4572353ed97697497297036b else 0x9cc9ca2379c82eb9c69c42c79c29c09be9bc9ba9b89b69b49b29b09ae9ac9aa9a89a69a49a229b9a099e56199c99a998) else (if Nat.ble j 59 then 0x39d2ed305a009fe9fc9fa9f89f69f49f29f09ee9ec9ea9e89e69e49e29e045d45b9de9dc9da9d89d69d49d29d09ce239 else 0x557a22a20a1ea1ca1a36fa18169a163f12cda141672cb4f945fa124f7a10a0ea0ca0aa08a06a04a0229d2ef3072c923b)) else (if Nat.ble j 62 then (if Nat.ble j 61 then 0xa54a52a50a4ea4ca4a559a48a46a44a42a40a3e2f3a3ca3aa382d34fba362d1a342cfa322f1a30a2ea2ca2aa28a26a24 else 0xa8aa88a86a84a82a80a7ea7ca7a4bfa78a76a74a72567a70563a6e55ba6ca6aa68a66a64a62a60a5ea5c55fa5aa58a56) else (if Nat.ble j 63 then 0x16b4fdabeabcabaab8ab6ab4ab2ab0461aaeaacaaaaa8aa6aa4aa2aa0a9ea9ca9aa98a96a94a92a90a8e4752f72f5a8c else (if Nat.ble j 64 then 0xaec2d5aeaae8ae6ae4ae2ae0adeadcadaad8ad616dad4ad2ad02a3aceaccacaac82a1ac629fac4ac2ac039f0b93714ff else 0x37b24324137923f37701d50137523daf6af4af2af0aee3732a5)))))))) >>> (12*(i &&& 31))) &&& 0xfff
def zz325 (i: Nat): Nat:= let j:= i >>> 4; ((0xd5c8c3280c0d70d02488000da110018b9406934082000357280c2170d023880000112a200092840e3884) >>> (84*(i &&& 15))) &&& 0xfffffffffffffffffffff
def zz326 (i: Nat): Nat:= let j:= i >>> 4; (((if Nat.ble j 0 then 0x50a13b37028900014aa504d9192600052a943370649800109a64c50209800052b14337064980014a650044192400050241265228900014ac500c4192600052b14011064900019b464f62193000066e193d8464c00019b864f6219300005299419406490001421349948a2400052b14194064900014ac506d01926 else (if Nat.ble j 1 then 0x52914094064600014213ca948a18000506d930522860001421347548a18000506d934522810001409049948a060005084c3052281000192130c198a0400052994094064680014213ca948a1a000564ca2a5882a00018bd88c1a209c0005084c24522868001421349948a1800052b14316464980014ac50cdb1926 else 0x3285c30340d2a18002958a21418a6610001921309198a1a0005291409406468001ab98900220800006424024662868001419649548a0400060cdc4284824800142170c148a24000502402452281800140900c148a0400042e59314082600012ad50d12208000062e623c48820000129524a922080))) >>> (62*(i &&& 15))) &&& 0x3fffffffffffffff
def zz327 (i: Nat): Nat:= let j:= i >>> 4; (((if Nat.ble j 9 then (if Nat.ble j 4 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x30861109e00034cda090e0001c6da10b2000184c1108400018d401084000184c010840001c4a18988000184a189880001866210bc00018c1989880001c6c410820001c6dc10b2000184da1090000184ca8988000186441080000186421080 else 0x3860e89840002464e090c00030744108000030a44108000030859109a00030cc4108000030c59090000034cc4108000030fe1090000034cc4108200030f61090000034fe1090200038d6210c0000284a1898800038650898800034a441082) else (if Nat.ble j 2 then 0x4061089880004ccd0109a00060cd0109800060cc4108000060ce1109200060de1093200060cd0109a00064fa1898800078650090c0007864e090c0003085a109c00034a441080000349d4090e000246ce090e00030842109c0003d0c71092 else (if Nat.ble j 3 then 0x408cd8098000242699898800242694898800240690898800284fe28988002386d0898800088f22898800084f21898800084f62898800048a49108e00042614898800050c59091a0007c6ce090e00060cc9108c00048a49108c0004864e090c else 0x52af8418820052af0418800051af04188000564c4318800051ef0418800051af84188200564c4418800072af0318800052260318800052a60418800052260418800053a604188000564c4218800060ca5309820060ccd809800060ca520980))) else (if Nat.ble j 6 then (if Nat.ble j 5 then 0x552b04188000552904188000588f84188200588f04188000540684188200584f04188000528482188000589002188000728484188000528484188000522484188000540604188000522f84188200522f04188000522f03188000586f031880 else 0x40840989800041e20418800041a20418800042220418800040874c89800052248218820058901618a80072a484188000522482188000540603188000538602188000522b0218800058700418800072848418820072a48418820058501618a8) else (if Nat.ble j 7 then 0xd2709018980092af04188000964c44188000922604188000922f04188000940604188000964c0418800060ccd889800060ca52898000520482188000408cd88980005646441880005201041880005406021880005381041880004084098982 else (if Nat.ble j 8 then 0x1d6ac8e189801d5aa10189801942e02188001942b04188001942b02188000d328081884009284868a06009186841880009506441880009406841882009506c4188200d70c8a189200988f04188000d62c8a189200d4aa0a189200d3270a1892 else 0x1940603188001328484188001d70c90189a01d58a10189a01d5aa10189a01d70c90189801d58a10189801940602188001d5ac90189801d6ac90189801b40682188201d6aa10189801320482188001940604188001224cda099001d3c7101898)))) else (if Nat.ble j 14 then (if Nat.ble j 11 then (if Nat.ble j 10 then 0x1940618188c01b66c0c18a80194060d188201b04684188001b40684188201b64c0c188001834cd889800194268c18800181208c898001918604188001b1c684188201158a0a18920115aa0a189201d3f0a118c001260cdc8994013284821880 else 0x252af1618a803f88f9618a803370c90189a02954a06189803370c9018980293ca10189802934a10189802842694899803f84f9518a803d84f1b18b203d84f1518a802958a1018980131c482188001d58a0e188401d34701188401d307001884) else (if Nat.ble j 12 then 0x3d88f1618a802958a10189a02170c90189802588f1618a80251af1618a803d88f04188003d88f1c18b203d88f1b18b20251af1518a803d88f1518a803d88f03188003d88f1318b203d88f02188003f88f9c18b203186f1b18b202586f1518a8 else (if Nat.ble j 13 then 0x2752b02188203164c1318a802764c12188003d8af9e188003f88f84188202518902188003984fc4188202552b0218800317271020880288506289ac03166e04188002958a0e188402958a08188403368c88188403370c8a189202588f1c18b2 else 0x418500218800433d09018980418501b18b204185003188002130c198a0402518982188203166f92188002566f92188002958a0618980213f090189803188f1c18b202850c59899a03d88f1f188203d84f04188003334c9018980215ac901898))) else (if Nat.ble j 16 then (if Nat.ble j 15 then 0x2a95410420802a95810420822935010320802a95810320802c18410420802a95810420802c18810320802c18410420822c18810420822c1881042080109284878a061892839920be11b64c0c20800432509018980422af218992042226218992 else 0x2995010420822a958103208239328184208229384104208229524182208229384104208039f40184208029524182208039328184208029124184208229124184208028264c43208028264c44208028264c4220802a75010420802a5501042082) else (if Nat.ble j 17 then 0xea958710209ac3c60cdf8a2099424cdc190ee9a64c502098e9a64c4e209848250c44208049b509442080499509c420824ad5094420804ad509c420804ad509c4208248264c44208029b50104208039f40184208229b64104208029b64d022080 else (if Nat.ble j 18 then 0x91222a560a0cc1d830a1209299424044190cca1706122080ca13ca8c2080c1a22a560a0cd9c344e11910990240c4190eda13ca8d2082ec1847102098d1a22a560a0e91222a560a0ed1d830a12092994240c4190ec181a4e10a00ea9587102098 else 0xfa158a83208099558a822080fa158a9b20b2d2158a138a1c98e24f62190cd1a22a560a0cca170c1220a8c9c304e1191099024044190cc2c4ccdc8a20994250621910c1822a560a0c)))))) >>> (48*(i &&& 15))) &&& 0xffffffffffff
def kPath0 (i: Nat): Nat:= let j:= i >>> 4; (((if Nat.ble j 9 then (if Nat.ble j 4 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x10088400080892000a088600080884000e0884000a0888000a089200080898000e0898000a0884000e08880006088800070888000108860001088400010888 else 0x2208bc002108bc002208880021088800210886002208840021088400220886001908b0001908a40010089a0019089a00100888001408840010088600100898) else (if Nat.ble j 2 then 0xa108880094088400880884008e089a0086088800a2088600900884008a088400a10886009908a6008008860080088400a208880090088800800888002108c0 else (if Nat.ble j 3 then 0x10c0880011f0882010d0882011608a8011c089c011c089001160890011a0890011a089c0116089c00a108c0008a08880099089a00a208be0090089a008e0884 else 0x32208bc02040880018d0882018c0880010208820120089c010208800104088201040880011308820112088001180880011208a8011508a8011308a8011e0880))) else (if Nat.ble j 6 then (if Nat.ble j 5 then 0x72208c0069c08a0061c08a002481084024e1084030e08980390089a02040882020d0882020c08800310089803a208a60213088202180880032208a402120880 else 0x604088c061c088c0616088c04210892069a089c06840882060c0880061808a0049c0894061b08a0061a08a0069808a0068408a0061508a0061308a0069208a0) else (if Nat.ble j 7 then 0x40108840400088407000884070108840706089807190898060408a0049a0890060f08a0049b089404950894070a08b4061c089c069c088e0696088e0693088e else (if Nat.ble j 8 then 0x60208800612088c069a088e061a089c0618088c0684088e070608b00609088c069b08b20496089406820882061608a0069a08b2068908b206160890069a08a8 else 0x42108c0072108c004080884061e088006120880061808800700089807100898070e0884078908c2049a089404840894069608a0069c08b20604088006030880)))) else (if Nat.ble j 14 then (if Nat.ble j 11 then (if Nat.ble j 10 then 0x60d089004820894069f08b2069808b2042208c00710089a04e109040602089c060c0890068f08a00484088004840882079608a8061608a8069608a8049608a8 else 0xca208b40a2108aa099b08b2099808b2090308800a0a08ac0d1508a8099c08b20f2008c4068208b204490904060208a0049c08b20719089a068408b20682089c) else (if Nat.ble j 12 then 0xca208b00a0a08a40a2208a4091c088c0c16088c0f2008c20c9008980f1608c40c0208800fa008c40a2108ac0f1e08800ca108b60d1208a80ca208b80d1608a8 else (if Nat.ble j 13 then 0x90c088c0f89088e0f9c088e0f09088c099a08b2090208800c8808920c8608920a0708920a0608920c0308800a0808ac0a0a08a60a2208a60f96088e0c8a08b0 else 0xf8908b20f9a08b20f9c08b20f0208800f8308820f0908c20c040880090408800f0c088c0f0308800c90089a0a2208ac0f9b08b20c8e089a0c8a08920a0a0892))) else (if Nat.ble j 17 then (if Nat.ble j 15 then 0x912088c0a2108c00c99089a0a1408840a1008ac091208800c1808800c8a08b80f1c08c40f0408c40f8408c4095010980f6209300c5010980a2208c00f040880 else (if Nat.ble j 16 then 0x90208a8091608a80ca108c00f8908c20a5609040c1308b20c0d08b20cdc09180a10089a0c1c08b20f8308c2098408820c9008b80f840882081008980b1608a8 else 0xa0008860c8008840c8e08980a1908b00a19089a0f9608c40d0d08b20a0108840a0008840d0c089c098208a8099608a80c8008b00a1008980f0308c20810089a)) else (if Nat.ble j 18 then 0x101508a8110808c0100908a81009089010160890111408c0101c0890108e089e108808921087089210860892100408c4101f08c4101e08c40c8008860a010886 else (if Nat.ble j 19 then 0x4a5609044c59091a414c108046dc10b249dc10b2101c08c410610904100f08c210a1089e100908c2100308c210a1088610a10892108808c0101608a8101808c4 else 0x846210c0845610a8875610a844e1090450610904)))))) >>> (32*(i &&& 15))) &&& 0xffffffff
def kPath (i: Nat): Nat:= (if Nat.blt i 325 then kPath0 (i-0) else (if Nat.blt i 641 then zz327 (i-325) else (if Nat.blt i 688 then zz326 (i-641) else (if Nat.blt i 692 then zz325 (i-688) else 0))))
def kFork (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 21 then (if Nat.ble j 10 then (if Nat.ble j 4 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x2ae09409402a6094094027509a09a2263261023325b09a09a382b82a2410255020020325901e01e36cd00054f0052000252278f0005dd270d0006f706f90006f706f80006f700c400054f05de0005dd338900054f037800054f055000054f036700054f03e000054e14e800047c247e00047c247d00047c338900047b037800047003e00003df13d20003d143c50003c41389000388037800037703670003660 else 0x2a509309302a40f60f602a30f60f602a00f60f6018226424811e101e02811e1261028129e00029d82950f60f6010810709a1179000027a10810709a209f000020226000001e22550fd0fd32540fd0fd3251098098524d0fd0fd424c0fd0fd224a0f60f6083082f39702812fb17c12812fb17c282882704a070f027000a01d020000154a000546a3b60003b0a35300034ea2cb09409402ca027027a2b50940940) else (if Nat.ble j 2 then 0x72602e000909c0a900091870921e2018764c1e205dc5bf000518202024824eb09339704eb4ea397046500044a52e300009931820b209601e1034095027509a000124a09609602ad09509501e1034093003300009822cb09412d02c50f60f602a309209202b309309302b00f60f6018226424821e126102822af09a000127509a0002182264248324a09209201e101e02831e126102832ad09309302a40920920 else (if Nat.ble j 3 then 0xfe09a00012cf00010b0184022223a1842c709202142c6093009c2a800091e101e028209c11c00092810a417c1114094247026602729f809c10e000724e00029b829a000299828109817c41790a117a409c104000982d82c3970056022000880200009408007ff000010f0b2247077f783000178178023f277f77e000118256624827450fd0fd1220000094022000009203b2000093072703a0d590560220009 else 0x1870941e2064d0941e2054a00070c93b60006f6911409400006ae6bf02826ae6ad02824cf0930000182000092064e092000064d0921e2064b000649911409200005a0092000059f000020159e59a0000592578000009c12200091e100009304ef09300001424e917c24e70004e593e309300003e200001e13e111f00092f100009402810a417c201d26424822d90002d8817909917a41820b2092009c0f80009))) else (if Nat.ble j 7 then (if Nat.ble j 5 then 0x21402e02ca2c10f60f602ac0000f8924e00010e724e00010e824e00029482810a417c309f0000fd325f17800000ff0f60f6018782e1e20743000094080300009408010000f607fe09a00017e37e2000118402222391823f6248259f00002004eb4ea000018205a24824eb095000014177c252221402e02c93e200001e009c0f800041140f709a172d092092072b093093028109817c218709400006cb0000940 else (if Nat.ble j 6 then 0x24e0000ff882909a000111482624701827e124821147e000007d17d000002a20b21e207a100072781e178202821e177d028276e7640000744000094072e0000fd21140f600002df6e300016cb6df24826cb0b26ca011463524701840006250184000617060a5fa00003e14ee00084cf4ce04a02140004b602140004a50141492252341d40500003f40003f322e30002e432df2de000009c0f8000812f0000fd2 else 0x68b7f000007ad0007ac27840b20f603f4000752272800009403f400065a23f40004ff22f009a00012e10002e202e10002e002c40000fd11870f61e2029010d000027d09a000322000025d02df7f400007c47ba00003f400078e27460b20f60729000094014100069c166e66d65b23f400055e252000051f40330002d021820000f602ab0000f890a82aa0001269000104909c280000827426402532200000f60)) else (if Nat.ble j 8 then 0x272026265a2712660002270000267926f26d26a026e26c269126c26b26812692682471262024252424c25e25e225c000104925a01d2525258257256424b0fe097425301d252625024f101b24b0fe097524b0fe09732490f72482725000724071a000719011468300000c4000679024100050a018400009401147e9000014100075c168b68a00002ce0000f6082081f0001184000810021400080a07fd7f50001 else (if Nat.ble j 9 then 0x10f0f7248329729602832490f724832a22a1223b2490f7248429c094094010f0f724812950920920298093093029729602812490f724812930f60f602922911dd928f25e000228e0fe000328d282282928c266000128b000267828a2882856289287284728728628372842830a3727f10b10b027e0f70fd227c0fe000427b276276a27a2660002279000267927826d26a027726c269125a01d252427301d0004 else 0xb22d42d32252107094a2472472d1201d094139a2ab00010e92cd00022012cc00009d42bc00002d52b42a1223a2c92c802d42a22a1223a24e0002c372c20f60f602922911dd82c02b609d42bf2b702d52be0002bd926e25c22012bc2bc22012bb2ba2b9224911418231140f72b831822b824832b42a1223b2b22b102cb2a22a1223925a01d252310f0f7248229729602822a90002a892a70f60f602922911dda)))) else (if Nat.ble j 15 then (if Nat.ble j 12 then (if Nat.ble j 11 then 0x309308306704a30704a83072f32f3804a2f32f38304303302303e301300417c0482ffb2fe2da2fe12fd2fc2f950982fb09862fb2fa2f860982f82f262f72f62f470b12f50b182f52f32f380b12f32f382ef0fe00022ee2e5027a2ed26600002ec00026792eb2e92e732ea2e82e642e803f2df42e62df25242ac00010e919209400092c809400092dd0002dc713a2db2da825225203a92d72d52d202d60f72482 else 0x33533f33e729629633d833233d33c833a33933850f70f733760f70f733663373362f26335334333729629633282962f32f383322f32f3832e32d31bb32c32b31c132a3292d3232832731d33262fe31e42fd32532452fb2fa32360983232f26322321320710710731f81072f32f3831f2f32f383190493052318317316b3152da3141033313312303e311310430f30e30b524730d247630d30c30a624730a2f26) else (if Nat.ble j 13 then 0x36b000354736a00036883690002f392f300035591eb0002201247000365212d00036431390003634362000361b1e2000360c35f00035f135e00035d509400035c635c000017635b000359735a0003588358000354835700035690980002f3a2f3000355a35234f34f135113f350334d32f31a034c34a09d334b32804cb349348330134734604b23453442dab34333b331433a34234150f70f734063373402f26 else (if Nat.ble j 14 then 0x9a39238d639038d017638f38e38a80980a235a90a22f32f3938c38b38a80b105035a90502f32f3935a2f32f3912d00038721390003863385000384a1e2000383b382000382138100037f438000037e537e000017537d00037b637c00037a737a000354737900036882470002f39247000376112d00037521390003743373000372a1e2000371b37000036f409400036e536e000017536d00036c635a00036b7 else 0x3bd0003bc40940003bb53bb00001753ba0003b9635a0003b873b800035473b700036880980002f393b53b13b103b43b33b213af3ad39d03ae29602820343ac2d323ab3aa31c11073a910743a83a731bb3a639531d33a53a43a3509409a3a2609a3923a263a23a201763a13a039f832832839e93282f32f3939e2f32f3904a04939c239b30339a33993013984397048396b3952da3951394393391509409a3906))) else (if Nat.ble j 18 then (if Nat.ble j 16 then 0x983e82f253e73e63e460b13e50b173e52f32f370b12f32f372480003de012d0003dd21390003dc33cd0003db43da0003d991e20003d8a3d70003d653c70003d563d500001763d40003d370980002f382f300035582520003d022480003cf012d0003ce33cd0003cc53620003cba1e20003cab3c90003c913c80003c663c70003b873b800001772480003c3012d0003c221390003c133c00003bfa1e20003beb else (if Nat.ble j 17 then 0x40b4122f25409411410629629633d732833d33c740e40d40c40f70f740b50f70f740a540b40a2f254094083f5629629632872962f32f374044032d32402000401932e40031ba32c3ff00013fe3fe00033fd3fc3fa40a23fb0a253fb2fa3f950a23f92f253f83f73f563f63f632873f62f32f373282f32f373f20003f113f00003ef917c0003eea09d2d33ed003e3013ec33eb3ea3e940982fb09852fb2fa3e85 else 0x32c43831c132a4372d3232843631d343542131e4434433432610710743171072f32f374312f32f3742f049425242e31142d431831742ca3152da42b103331342a3429428426624742724774272f32f372472f32f37304303424303e301423417c048422a4212da421142041f41e60982f509872f52f32f370982f32f3741c41b406241a0004199418417407a32c416000141540f000340e41441340f70f74125)) else (if Nat.ble j 19 then 0x46345e458044746209d346146045f432e45d31ba32c45c31c132a45b2d3232845a31d345944f31e445704945324563114544318317455a304303452303e301451417c048450a44f2da44f144e44d44b63cd44c3cd744c2f32f373cd2f32f37353000449944843a430044744609d334b32804ca349445330134744404b244344243b43454412daa44043f43d643e43e43c743e2f32f3743c2f32f3732e43931ba else (if Nat.ble j 20 then 0x9a09a487509a392483548748347f5486485334729648429684842f32f38482481334729648029684802f32f3812d00047a213900047933cd000478438500047791e2000476a4750004751474000473537c000472647200001764710003d372470002f3824700046f112d00046e213900046d33cd00046c437300046b91e200046aa46900046853c7000467646700001764660003d373690002f383530004649 else 0x4af4ae4ac409403a4ab503a4ad4a854ab4a801754aa4a94a6724724737c82472f32f384a73064a6704a04a37c837c2f32f384a40004a334a20004a193970004a0a04a04949f139b30349e249d49c49b409409a49a509a392497549a4970175499498493736936935a83692f32f38496495493749449435a84942f32f3835a2f32f382df4910000024490000148f00048e948d48c2daa48b48b000248a4894884))))) else (if Nat.ble j 32 then (if Nat.ble j 26 then (if Nat.ble j 23 then (if Nat.ble j 22 then 0xaa0aa4d830530534d741761764d6a4d52da4d514d44d34d174d04d24d084d22f32f384d02f32f384cd4cc00010344cb00024ca0004c993a84c831ba4c74bf00034c64c54c340944c44c254c43924c254c24c201754c14c0321710732810783282f32f384be4bd4bb40944bc4ba54bc3924ba54ba4ba01754b94b832171074b710784b72f32f384a40004b533b10004b493970004b3a4b22da4b1139b3034b02 else 0x5060005058176000504950350250064d05014d075012f32f374d02f32f374fe0004fd103e0004fc33f00004fb817c0004fa909d2d34f904f80004f344f74f64f453cd4f53cd64f52f32f363cd2f32f364f24f14f050983e509863e52f32f360982f32f364ed09309304ec29624824e63b13b103b43b324114e44e24da04e30a523f24e14e023f24df4de24114dd4dc1f231074db10743a84d531ba21f21f4d92) else (if Nat.ble j 24 then 0x12d12d52c313913952b41e21e252ab5292da5291528527525609452409475245265247094524354752338e52280980a252195212f32f3951e513000051d51c000351b51a05725190005188418517407932c516000151551450b543e43e328643e2f32f364045122d32402000511832e51031b932c50f000150e50e000350d50c50b53f63f632863f62f32f363282f32f3621f00050910aa00050820530005073 else (if Nat.ble j 25 then 0x5542da55250985522f2555141f3e460b12f50b1724800054d012d00054c213900054b33da0003bfa549547547027754822012ae54552e00b25442d320a854331c154254131bb54053331d353f53b31e453153e53d610752653c731f53c354753a53953860945370947537526537709453735475363a0535832832853495342f32f3953252931e453153052f610710731f7107526524731f524354724724752d2 else 0xf70f732850f70f757c532857c2f2557b40857a629629633273322f32f375775762d32575000574932e57331ba32c572000157156931e356857056f45662fa56e532856e2f2553156d56b610756c56a731f56a33c7568567565456656632855662fa56453285642f25563562560655f56155f75612f32f3755f2f32f3755d00055c103e00055b355a000559917c000558a09d2d3557055655555340985540985))) else (if Nat.ble j 29 then (if Nat.ble j 27 then 0x5a95a8426624730d247730d2f32f373043035a6303e3015a5417c0485a4a5a32da5a315a25a141e60982fb09872fb2f32f3759d59b09d359c24f101a05459931ba58c5980001597000596932a5952d3232859431d33eb59355342fb2fa552559158a000159058c58ba58f58e58d358900058893455872daa32a5865792585580331357f58458340f70f758253285822f2557b411581633233d33c757f57e57d4 else (if Nat.ble j 28 then 0x5a2f32f375cc2f32f375ca3015c945c80495c723043035c6317c0485c5a5c42da5c415c35c25c0654f5c154f75c12f32f3754f2f32f373530005be95bd5b45af04475bc09d33495bb33013475ba04b24435b943b43455b82daa5b75b65b560f70f733770f72f32f373372f32f3732e5b331ba32c5b231c132a5b12d323285b031d34355a331e45ae0495a7242e3115ad43183175aca3152da5ab10333135aa3 else 0x5f75f400015f601d5f535f35ee00025f25e731e35f15eb5f051071075ef65ef5e85df65ed5e731e35ec5eb5ea51071075e961075265e865e95e85df65e65e55e4509a5e25e365e25265e265e35e25df65e14855e070f74840f780f72f32f383530005db95da5d55cb04475d909d33495d833013475d704b25b95d6331432e5d431ba32c5d331c132a5d22d323285d131d35d05c431e45cf5ce5cd605a05a5cc7)) else (if Nat.ble j 30 then 0x61a61c61a609461a35466194a9618724724738083802f32f38139000616361500061491e2000613a247247612112d12d611261060f60e509460d094660d52660d609460d354660c49860b736936952185212f32f386090a800016080fe00025f601d60736065f55fba60500026796046035fd525260225266025265fc66016005fe728928728482875ff05b828405b21f82525fc5df62dd0005f9913a5f82daa else (if Nat.ble j 31 then 0xf96410f9454263b31ba24724763f212d12d63e313913963d41e21e263ca63b2da63b163a639637763663863686382f32f386362f32f3826863400010b26330002632631000329e000630954262f31ba62e62d62a509462c094662c526629662b62632171070a21078094629354662862660b76270a252180a22f32f38139000624354700062391e2000622a6212da620112d12d61f261e61d61b509461a0946 else 0x6696630000668667000366644300045d6666000466566450b50f70f732860f72f32f36662660000365e661000465f65e000465d65c50b556656632865662f32f3655d000659103e000658355a000657817c000656909d2d3655065465100046534f6652554f4f554f654f2f32f3665064f4f0509855409865542f32f3664a54754702775480c41648647640010f0f71ad26466451ad20a86440c416436421493)))) else (if Nat.ble j 37 then (if Nat.ble j 34 then (if Nat.ble j 33 then 0x68d68c49370b105035a80502f32f3801d68900012dd000688713a6870008686686000268568466450f74840f764842f32f3626868200010b2681000229e000680854267f000967e67c000367d3f54336107328107767b67a43361074b710774b72f32f37247000678112d0006772139000676367500067481e2000673967267166f663667063676702f32f376362f32f3757500066c841866b407932c66a0001 else 0x3283286b3839e6b364386b16b06af405a05a107505a39268e510768e01752966ac00003ab6ab00014ca0006aa91076a910733a86a831ba6a76a66a5409409a6a4509a3926a056a46a001756a34c06a273283286a186a12f32f3869f68c69e755f05069d869d2f32f3869b00069a23990006993698000697917a000696a0282d36950694693691409469269056922da68e569068e017568f62649370980a235a8) else (if Nat.ble j 35 then 0x6d86d76d350946d609466d65266d266d56266d473f60a23f683f62f32f380946d235466d16266cf76d00a26ce86ce2f32f386cc00024812470006c9112d0006c823620006c791e20006c6a1391396c536c46c36c250946c109466c12da6c160946c135466c062660b70980a252182966be00003ab6bd00014ca0006bc93a86bb31ba6ba6b231d36b16b96b8405a3926b751076b701756b66b56b4732832839e8 else (if Nat.ble j 36 then 0x12d12d70031391396ff41e21e26fea6fd2da6fd16fc6fb6fa733c56c33c856c2f32f3833c2f32f386f56f36ed06f40c102820cc6f20cc10c56f10c526ee6f06ee31076ef10743a86e731ba04a0c16ec239b2396eb36ea20f6e943970ca6e8a6e72da6e716e66e56e472f22fa2f282fa2f32f382f22f32f3829e0006e272d66e124702526e009480f76de00000a86dd00016dc6db000329e0006da95426d931ba else 0x9d25209d725223f72f709d72f02b724972c248229772a0282247000723112d0007222139000721372000071f81e200071e971d71c71b633c56c33c756c2f32f3733c2f32f3704a000718139b00071726ea00071637150007148397000713971271171062f22fa2f272fa2f32f372f22f32f3770e2c817a370b70a702010f0bc24820cd7090cd10ba7080ba2703707703370670570445426fd31ba2472477012))) else (if Nat.ble j 40 then (if Nat.ble j 38 then 0x23f23f755075475350064d04d24d074d22f32f3755d000751103e000750355a00074f817c00074e909d2d374d074c000749474b74a4f453cd44c3cd644c2f32f367487474f050982f509862f52f32f3624b0fe097274374222015480007418740000734373f73b738273e73673d673573573c773c72f02b773a736739604b73504b704b72f02b7737736730609d73509d773523f72f702d05573327327317306 else (if Nat.ble j 39 then 0x2df77b000002477a000148f000779848d7782da9777776775309a09a774409a392771477477147f4773772408629648429674842f32f3777076f408629648029674802f32f3776d769000176c58c58b976b58e76a358900076883457672da932a766579244376543b346000051645777632d32575000762866176175d376000075f432e75e31b932c50e000175b00075a23990007593758000757817a0007569 else 0x65e7b100047b27b100047b050c7af53f63f67ae67ae2f32f367ab0007aa17a90007a887a70007a691ad1ad7a501391397a437a37a266f663663863676382f32f377a0000790979f01d79e279d79c793479279b792579b061791579a79879667992877957287797794779579421f77927915df578d00078c155a00078b817c00078a909d2d3789003e30178837876510004786785652554f5c154f65c12f32f36)) else (if Nat.ble j 41 then 0x7d95267d557d87d33f763f60a23f677d67d535457d47d37d266d00a26ce70a22f32f376ce2f32f377cf7ce00017cd7cc00022dd0007cb813a7ca2da97c97c87c7409a7c65e357c65267c655e37c65df57c57725b660f74840f777c37c240625190007c184187c0407932c7bf00016687be00035d67bd00047bc6647bb50f70f740b640b2f32f367b97b82d324020007b7832e7b631b932c7b500017b47b30003 else (if Nat.ble j 42 then 0x39b23971327fc0fe00027fb10d00057fa28228297f926600007f8000267828a7f77f6628703f2df72842df25277f310d00052d90007f262522527f1701d25e000101d7ef00012dd0007ee613a7ed00077ec7eb7ea40f74840f754842f32f350f72f32f352687e800010b27e7000229e0007e675427e500087e450b50c53f63283f662687df00010b27de000229e0007dd85427dc31b97db7da7d747d67d97d65 else 0x26882500010b2824000229e0008237822094094882105e812681e81d000229e00081c60f781b247054281a31b9819815000381881781674dd4dd05e84dd0f9094805e0943288814813811781281205e88120f9094805e0944b7813900080f380e00080d81e200080c924724780b112d12d71e280900080838070008068397000805904a0c18041))))))) >>> (40*(i &&& 31))) &&& 0xffffffffff
def little (n w x: Nat):= (List.range n).map fun i => (x >>> (w*i)) &&& (2^w-1)
def zz64 (i: Nat): ProofTag:=
  let t:= kTag i
  if t == 0 then .clash 0 0 [] [] else if t.testBit 0 then
    let z:= kPath (t >>> 1); let a:= z &&& 127; let l:= (z >>> 7) &&& 15; let r:= (z >>> 11) &&& 15
    .clash a (a ^^^ 1) (little l 7 (z >>> 15)) (little r 7 (z >>> (15+7*l)))
  else let z:= kFork ((t >>> 1)-1); .branch (z &&& 15) ((z >>> 4) &&& 4095) ((z >>> 16) &&& 4095) ((z >>> 28) &&& 4095)
def boardM: Nat:= 33814345695
def boardT: Nat:= 8009855516
def zz275 (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 8 then (if Nat.ble j 3 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0xd00b009007005003002001000000000000000000000000000000000000000000000000000000000000000000000000 else 0x4d04b04904704504304103f03d03b03903703503303102f02d02b02902702502302101f01d01b01901701501301100f) else (if Nat.ble j 2 then 0x8d08b08908708508308107f07d07b07907707507307106f06d06b06906706506306105f05d05b05905705505305104f else 0xcd0cb0c90c70c50c30c10bf0bd0bb0b90b70b50b30b10af0ad0ab0a90a70a50a30a109f09d09b09909709509309108f)) else (if Nat.ble j 5 then (if Nat.ble j 4 then 0x11a11711411110e10b1081051020ff0fc0f90f60f30f10ef0ed0eb0e90e70e50e30e10df0dd0db0d90d70d50d30d10cf else 0x17a17717417116e16b16816516215f15c15915615315014d14a14714414113e13b13813513212f12c12912612312011d) else (if Nat.ble j 6 then 0x1da1d71d41d11ce1cb1c81c51c21bf1bc1b91b61b31b01ad1aa1a71a41a119e19b19819519218f18c18918618318017d else (if Nat.ble j 7 then 0x24323f23b23723322f22b22722321f21c21921621321020d20a2072042011fe1fb1f81f51f21ef1ec1e91e61e31e01dd else 0x2c32bf2bb2b72b32af2ab2a72a329f29b29729328f28b28728327f27b27727326f26b26726325f25b25725324f24b247)))) else (if Nat.ble j 13 then (if Nat.ble j 10 then (if Nat.ble j 9 then 0x34333f33b33733332f32b32732331f31b31731330f30b3073032ff2fb2f72f32ef2eb2e72e32df2db2d72d32cf2cb2c7 else 0x3c33bf3bb3b73b33af3ab3a73a339f39b39739338f38b38738337f37b37737336f36b36736335f35b35735334f34b347) else (if Nat.ble j 11 then 0x44c44744243d43843342e42942441f41b41741340f40b4074033ff3fb3f73f33ef3eb3e73e33df3db3d73d33cf3cb3c7 else (if Nat.ble j 12 then 0x4ec4e74e24dd4d84d34ce4c94c44bf4ba4b54b04ab4a64a149c49749248d48848347e47947446f46a46546045b456451 else 0x58c58758257d57857356e56956455f55a55555054b54654153c53753252d52852351e51951450f50a5055004fb4f64f1))) else (if Nat.ble j 15 then (if Nat.ble j 14 then 0x63362d62762161b61560f6096045ff5fa5f55f05eb5e65e15dc5d75d25cd5c85c35be5b95b45af5aa5a55a059b596591 else 0x6f36ed6e76e16db6d56cf6c96c36bd6b76b16ab6a569f69969368d68768167b67566f66966365d65765164b64563f639) else (if Nat.ble j 16 then 0x7c77c07b97b27ab7a479d79678f78878177a77376c76575e75775074974273b73572f72972371d71771170b7056ff6f9 else (if Nat.ble j 17 then 0x8ce8c58bc8b38aa8a189888f88787f87786f86785f85784f84783f83782f82781f81780f8077ff7f77ef7e77df7d77cf else 0x93692991e91490a9008f68ec8e28d8)))))) >>> (12*(i &&& 31))) &&& 0xfff
def zz218 (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 36 then (if Nat.ble j 17 then (if Nat.ble j 8 then (if Nat.ble j 3 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x30cb188052d718b145d7b1bf80d718d718d7b1d7b145188018cbbfcbbf8d1ebf else 0xd4cb98cb98bf08b130d7b05318d7694118b135cb80cb98b443bf3d2e18bf79cb) else (if Nat.ble j 2 then 0x1db1804518cbbfcbbf8018cbc9d769cbc9b32fd76945184518b145cb18cbc9d7 else 0xbfd784d4189808c180d6bf691e8179cb80b180b0ae201ed7d4d761cb1f7f082e)) else (if Nat.ble j 5 then (if Nat.ble j 4 then 0x1fbfafbf7fbf80cb18d6d3d6d1cac5beb9d7d08018cbc1b145bf1ecb45cbbfcb else 0xb1d7d4cb05cb83cbafcb7fcb7fcb1acbc9bf07d42ed71ad7d4bf05bf98bf69bf) else (if Nat.ble j 6 then 0x3fbf74cbaed7b0d718d7842e18d7b3d784d761d784cb80cb80bf80bf80d42ed7 else (if Nat.ble j 7 then 0x18d7cbb1cbbf18d7cbb1d7bf18b32f832fd6cbcbbed7cad7becbc1c1bfd6bf80 else 0xcbb118d77f18d7cbb1d76154986918cbb118cbb118d7cbb1d7bf80d77f18d7bf)))) else (if Nat.ble j 12 then (if Nat.ble j 10 then (if Nat.ble j 9 then 0xcbb0d7bf20cbbf18d72f18cbbf18cba878801807d7bf80d7b32fbf804fd7cbb1 else 0x7d7b1afd7b1afd7cbb1844518d7cb80d7cbb1d7bf80cbbf18cb2018cbbf18d7) else (if Nat.ble j 11 then 0xcb8023cbb226cbae00d78226cb801fbf4f2ecb803db18007cbb14fd7804fbf80 else 0x804fbf8023d7af18d7a582cb4f2ecbad2ebf8030cb8078bf4f18cb8007bf801f)) else (if Nat.ble j 14 then (if Nat.ble j 13 then 0x78ae1e18cbb274d74f2ed77d2ebf7422cba85cd64f18cb2218cbbf80cbbf8082 else 0xd7cb80afae98d24f18d7cbb1d7bf80d7827d801d18d6cbacd7ca79cbbea8d7be) else (if Nat.ble j 15 then 0x8022c1bf4fbfb284cbbf18d7cbafd7cbafd77f18d7bf80d7cbb1d7b17fbfa878 else (if Nat.ble j 16 then 0x18cb7d69cbbeb2d7ad98d77f18d72e24d72218cbae5ccbad80d77d18cbb118b2 else 0x18d7cbb118cbcab24fd7d6824fd7cbafaeb1af9780cbbf8018d77f1808cbbf80))))) else (if Nat.ble j 26 then (if Nat.ble j 21 then (if Nat.ble j 19 then (if Nat.ble j 18 then 0x18d7b15935d7cbb118d7cbb118d7bf8018d7d4b3b0d7cbb118d7cbb118985345 else 0x18cbbf8418cbb19518cbbf8018d3cb9718cbb19518cba71e18d7b1b0afd76541) else (if Nat.ble j 20 then 0x18bfbe4f22bfae1817d7bf7918d7cbb1a8d7cbb178cbbf4f18afae8579cbbf80 else 0x18d7cbb180cbbf8018cbbf8018cbbf8018bfae1d18b2802e22c34f1e18bf2e1d)) else (if Nat.ble j 23 then (if Nat.ble j 22 then 0x3dcbb11806cbb11e18d7bf7918d7bf8018d7cbb1a8d7cbb178d7cbb180d7bf80 else 0x18bfb11d08cbbf8018d7bf8018d7cbb180cbbf8018d7bf7918d7cbb178bf8445) else (if Nat.ble j 24 then 0x35cbb11e18d7bf8018d7cbb180d7cbb132d7bf807dd7cb7954d7807d24cbbfb0 else (if Nat.ble j 25 then 0x22d7cb681ed7cbb1adc9c58018d1804f18c9bf231dc9c1bf84d7bf4118d7cbb1 else 0x26d04f2e18d7cbb2b1d7cbb182d7b2b159cbb1891ed78d804fb398832fcbca4f)))) else (if Nat.ble j 31 then (if Nat.ble j 28 then (if Nat.ble j 27 then 0x5ccbbf4f18cb964f1ed7bfb218d7bf8218cbbf8078d78d804fd7bf6118d77d2e else 0x18d7824f18cbbf1d18d7bf1d18d7cbb11dd6bfac1ccb4f1e18bf836818cbb183) else (if Nat.ble j 29 then 0xd7cb4118cba8784fd7be7a78d7bf7818af987f69cbb18982d7cbb118cbb24f else (if Nat.ble j 30 then 0x5d7cbb17fd7bf8318d6bf201cd7cbaf18cbaf841fbfae4118cbbeaaa8cba85c else 0x18d7cbae18cbbf8418d7cbae18bf801d18bf801d18bf801d18bf801807cbbf18))) else (if Nat.ble j 33 then (if Nat.ble j 32 then 0x22cbb24f18d7827d18d7cbbe82d7824f18bf4f2218bf4f2218bf836918d7cb83 else 0x837d22d7cbb18218cbb3ad8222cb97952218cbbf848018d7cbb14f18bf804f23) else (if Nat.ble j 34 then 0xd7bf795318cbbf804f18d7bf804f18d7cbb1804fd7a861544fd7bfb28018d7b2 else (if Nat.ble j 35 then 0x1d18cbb1802e1dbfb2180705d7bf802218d2cbbf9618d1bf794f18cb4f1e1c18 else 0xc5bf4f18d7cbb9b14fcbbf804f18d7cbb18454cbbf804f18bfb3afae80bf802e)))))) else (if Nat.ble j 54 then (if Nat.ble j 45 then (if Nat.ble j 40 then (if Nat.ble j 38 then (if Nat.ble j 37 then 0x18d7bf453f18cbbf804f18cbb1201e18d753454118cbbf801d18bf80794f18d7 else 0xad1805cbbf848018d7bf802218cbb3b2804fd7bf817918cbbfb14f18d7cbb122) else (if Nat.ble j 39 then 0xd7cbb18022cbb15c4f00d7cbb13730d7cbb13018d7cbb1804fbf802e1d18cbbf else 0x804fd7807a784fd7bf804f18bfb22e1d18b2804f2e22d7cbb15317d7cbbfb4b1)) else (if Nat.ble j 42 then (if Nat.ble j 41 then 0xbfb24f18bf99684f18cba880683dd7bfaf8418d7bf433d18d7bf3d1918d7aaa8 else 0x18cbb1aaa84fcbb17a784fd7b27d2e18d7cbaf8d84d7bf531817d7cbc1bf18d7) else (if Nat.ble j 43 then 0x531817cbbfb28218cbbf824f18bf99684f18cbb15c4f00cbbf7f6118bf802e1d else (if Nat.ble j 44 then 0xd7cabf8018d7cbbeb180d7bf801816cbbf836118cbb1802e1db2822e2218cbbf else 0x4f1ecbb180784fd7cbb1351dcbbf804f18cbbfb11805bf804f2218cbb2ad9580)))) else (if Nat.ble j 49 then (if Nat.ble j 47 then (if Nat.ble j 46 then 0xbfb17918cbafae8068d7bf411d18d7cbb1a882d7cbbfa818d7cbb2b178cbb17a else 0x61cbbf2f1817cbbf3f1806cbbf801805cbb1201e18d7ca7b7918bf80794f18d7) else (if Nat.ble j 48 then 0xbfb2802218d7cbb1775318d7cbbf848018d7cbbfb18018d7cabf8218bfad847d else 0x53d7cbbf804f18d7cbbf804f18d7cbbf804f18c1bfbeb4794fbfb4b3848361d7)) else (if Nat.ble j 51 then (if Nat.ble j 50 then 0x7d3f24cbb1a880784fd7cbbf804f18cbbfad804f18bfb2822e231dd7cbb1a878 else 0xa87b7a7978cbbfad804f18cbbf4f1e1c18cbcabf804f18d7cbbf786118d7cbb1) else (if Nat.ble j 52 then 0x4fd3cbb1974f07d1cbb1954f05cbb14f201e1cd781807b794fd7c580654f41aa else (if Nat.ble j 53 then 0x4f1807d1bf954f1805bf4f201e1c18d7cbbeb1804fd7cbbf806154cbb1b0aeac else 0xbf7f746118cbbf96944f18bf817b794f18c5bf654f4118bfb0aeac4f18d3bf97))))) else (if Nat.ble j 63 then (if Nat.ble j 58 then (if Nat.ble j 56 then (if Nat.ble j 55 then 0x4fd7cbbeb1784fd78d807a784fbfafae987f69cbbf974f1807d7cbb17d3f18cb else 0x794f18bfaeac794f18bf817b4f1e18c5bf82804118c5bf4f411e18d7cbbeb1a8) else (if Nat.ble j 57 then 0xbfb1804f18d7bf804f2218cbbfb1b0ae18cbbfaeac4f18d7d6bf4f1e18d7cabf else 0x1d18bf80231d170807d7cbbfb1804f18d7bf81807b4f18cbbf802f1d1817d7cb)) else (if Nat.ble j 60 then (if Nat.ble j 59 then 0xd1cbb1a8784fd7cbbf80521816d7cbbf807d4f18d7cbbf804f3f18d7cbbfb14f else 0x594f35d78d807a78694fd7b98980594f35d78d81807b794fd7cbbf807d4f18d3) else (if Nat.ble j 61 then 0xd78d81807b794fd7c58d80654f41cbbfb9804f3518d3d1cbbf180705cbb9b189 else (if Nat.ble j 62 then 0x18d7cbbfb1804f1d18bfa784787761533dd7bfae805c4f1f1ecbbf969490844f else 0x18cbbfa68076522e18cbbfb0aeac844f18d4c9c1b484615437cbbfb1b0aeac4f)))) else (if Nat.ble j 68 then (if Nat.ble j 65 then (if Nat.ble j 64 then 0x18cbbfb14f201e1c18d3cbbfb1974f1807d1cbbfb1954f1805d7cbbfb1804f3f else 0x1dd7c9c5a88069654fd7c38d8980634f3fd7c58d8680654f41d7bfb282802e1d) else (if Nat.ble j 66 then 0x18cbc5bfb1804f4118d7b98d8980594f35d3d1cbbf4f180705d7cbb2b182802e else (if Nat.ble j 67 then 0x5d1cbb1955c4f0500cbbf98969490844fcbbfb3afad99904fc5bf9968654f41 else 0xbf807d231d170805d2bfafae807f4f0806cbbfb1b0aeac4f18d1bf9995684f18))) else (if Nat.ble j 70 then (if Nat.ble j 69 then 0x594f3500cbbfb3afad9998904fd7cbbfa780772f1817d7cb807d231d170805d7 else 0xd0cbbf4f18080604d7bf84807f615c543d30cbbfb3afad99844f18cbb9b1895c) else (if Nat.ble j 71 then 0xd1bf999568634f3f1805d1cbb1955c564f320500d7d6bf84807d78613f3dd4d2 else (if Nat.ble j 72 then 0x1f08d0bf999468654f411804d0cbb1945c594f350400cbbfb3afad9998844f18 else 0xc1bfbbb4846561595452453d30bfafaea79795807f23)))))))) >>> (8*(i &&& 31))) &&& 0xff
def zz297 (i: Nat): Point:= let e:= (zz218 i) % 216; ((0x81f79c6da61655348f34c2440c2 >>> (6*(e/12))) &&& 63,(0x8a165440e2881c6040 >>> (6*(e%12))) &&& 63)
def zz31 (j: Nat): List Point:= let a:= zz275 (j%585); (List.range' a (zz275 ((j%585)+1)-a)).map zz297
def zz271 (e: Nat): Point:= ((0x81f79c6da61655348f34c2440c2 >>> (6*(e/12))) &&& 63,(0x8a165440e2881c6040 >>> (6*(e%12))) &&& 63)
theorem zz286: (List.range 216).all (fun i => zz69 boardM boardT (zz271 i).1 (zz271 i).2) = true:= by decide +kernel
theorem shelfOK (j: Nat): ∀ a ∈ zz31 j,zz57 boardM boardT a:= by
  intro a ha; obtain ⟨i,_,rfl⟩:= List.mem_map.mp ha
  exact zz47 (List.all_eq_true.mp zz286 ((zz218 i)%216) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
def wordOf (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 6 then (if Nat.ble j 2 then (if Nat.ble j 0 then 0x3ef8000007c8000000f88000001f01f00003e01000007c000000043e000000821f00001040000002007c000040000000047c0000008000000008000000008000000007df000000f90000001f08000003e08000007c000000043e0000008000000008000000009f00000010000000017c0000002000000001f00000001000000001000000001000000001 else (if Nat.ble j 1 then 0x1000000001000007c020000000020007c000400003e00800000000be000000101f000002000000001f7c000003e41000007c8000000f88000001f08000003e08000007c07c0000f80400001f00400003e000f8007c0008000f8000000087c000001003e000020001f00040000000047c000000803e000010000000013e0000002000000002f800000040000 else 0x80082f821001041042000f80004000000003efbefbe07df000000faebaeb81f20820803e40000007c1000000f80f80001f00820003e01000007c0040000f8003e001f00020003e00010007c00007c0f80000401f00000403e00000407c0000000bbebaeb8175d75df02ebaebae021f20820043e000000820821f01041041002007c000040003e000800001f)) else (if Nat.ble j 4 then (if Nat.ble j 3 then 0x86082082105f7c10420be48208417c5041082f86082105f05f0420be08208417c10010824820821045041042086082084105f041082092082104114104208218208410417df082082f92104105f0c20820be08410412410820822821041043042082082f84104104908208208a10410410c20820820841041001082002f82104004104203e08208407c0000 else 0x10410c10420820c208410413ef8820827ca104104f86208209f084104114108208218210410418420820827c41041045082082086104104106208208208410410010820027c2104004104201f000004000f8000800000000bef8208217c9041042f82f82085f0490410be082f8217c1041042f82080085f0010410be000000125f0410424820820845041041) else (if Nat.ble j 5 then 0x20000003e4000000006f861be18df0c30c3186f8618630c30df0c6186186f8c30c30c3184f8410430830df0c610618618c2082082182f820823041041044f8413e109f082082114104f8422820820843041041083082082104fbe104209f28208413e30410827c3082104f84f84209f08208413e10010822820821043041042083082084104f84108208a082 else 0x20823e008410431f108208608210410610420820a208410411f7c820823e21041047c0208208608410410610820820a210410411f2082082184104104188208208290410410420820820041041007c820820021041007c420820023e4104004108008f88210011f000200208f8840041047c800820821001007c020020003e4004000008000410f900008200))) else (if Nat.ble j 10 then (if Nat.ble j 8 then (if Nat.ble j 7 then 0x23e23e20847c411f108f88208f91f10410c23e20820c47c4104108f88208011f10400423e20020847c4000008f80410011f00000021820823e4304104108308208f90610410420a208208411f7c410823e23e21047c410420863e208410c11f108218208210419f10420830820841057c410820a208210411f7c420823e60841047c47c8208f88210411f100 else 0x410010410801f208210010410fa0020820840000000071c77c71ce38e3be39c71c71c733e30cf8c67c618618c33e33e31867c618630c33e30c618619f7cc30c33e318618619f30c30c30c610410410c104104115f15f1452be28a28a57c410410af8208209457c57c528af8a28a51457c514a28a2bef9451457c528a28a2be514514514a2082082141041041) else (if Nat.ble j 9 then 0x412410410821f7c821043e61042087ca208410f92410821f21f21043e41842087c821f410f90410821f208010418410420828820841049041082087c87d0410f90420820c208410414410820824821041043efa082087c8410410610820820a7d0410414420820825f41041049082082087d0410410620820820a4104104128208208210410410020800821f else 0x514514f94a28a28a7d4514514528820820850410410497df249252f924be4a5f249249492f92f92925f2492524924be4a4924925f49249249292082082120820820a1f7c820843e49041087c87c8210f90490421f2087c843e41051087c82087d0f90410621f20820a43e41041087c8208010f80410420c20821f41841041082882087d051041042097c8208)) else (if Nat.ble j 12 then (if Nat.ble j 11 then 0xc30c30c318618600630c30030c5df5d75d7bbebaeb8177c05d75eebbebaebdd77d75c0baebaebbf75d75d75eebaebae05d70175dfbae02ebaf701f5d75ee02ebaefdc05d75d763e63e618c7cc31f318f98618fb1f30c30c618f98618c30c7cc7d8618f98630c30c7df618618f98c30c30c7d86186186308208208608208208a7ca28a29453e53e528a7ca28a else 0xf3c03cf3de01f79e7bc03cf3ef78079e79eebafbaebbd75f74077aebaebeef5d75d75debaeba03bd74075f77ae80ebaeedf6db6dbdbedb6d81b7db6c06f6fb6036dedb6df6dbdb6dbed81b6db7c06f6db6dbededb6db7c0db6db6dbfb6db6db6f6db6db606db6db01fdb6db6037b6db01f6f6db6036fedb6c06dbd80dbedb7b01b6df6f6036db6fec06db6db) else (if Nat.ble j 13 then 0xf90410401f20020823e208208ffc4104104f88000001f09f0820be10410417c17c1041f82082083f04000003e03efbeffc07c0000f80baebaff00820823e00400007c0040000f8003e001f00008003e00008007c00007c0f8000003ff00000013e000000079f79e79ef3ef3c03de7c079e7bcf3ef3cf79e7de01ef3cf3cfbde79e79e7bcf3cf00f79e01e7de else 0x7df7df7c0fbefbe03ff7df01f7fef9861867df249249fbe410411f7c410413ef820820fdf01f7dffbe000001f61861863ec30c00c7d8600618faebaebaff5d75d703eb80baebfcc30c31ff98618619f29f28a2be51451457c97c9249f92492493f21f20823e410410ffc8208208))))) >>> (35*(i &&& 31))) &&& 0x7ffffffff
def zstock (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 25 then (if Nat.ble j 12 then (if Nat.ble j 5 then (if Nat.ble j 2 then (if Nat.ble j 0 then 0x275f532268248ca4a1586809a9913412465250ac340c02013b1a9913412465250ac340c else (if Nat.ble j 1 then 0x26a644d049194942b0d0681804eb6a644d049194942b06013532268248ca4a15868180c else 0x60136ba9913412465158681804d4c89a09232928562b0d03009d0d4c89a09232928340c)) else (if Nat.ble j 3 then 0x6013537f913412465250ac340c026a7452268248942b0d03009a991341246525128561a else (if Nat.ble j 4 then 0xbf489b29232928561a026a644d46a249246532928561a066a644d068249246532928561a else 0x70a49246532928560c026a6fb2270a48ca4a1583009a991365b29249194ca4a1586809a9))) else (if Nat.ble j 8 then (if Nat.ble j 6 then 0x32928561a026a644d049248ca65250ac340c026a644fa7d2492465328ac340c026a644e1 else (if Nat.ble j 7 then 0xd03009a991341a0a653194ca4a0d03009a991341a09a4d194ca4a1586809a9bf489a09a else 0xd013537e913417465250ac3404d4c89a0d05c2e0ca4a158681804d4dfe44d05c194942b)) else (if Nat.ble j 10 then (if Nat.ble j 9 then 0xd4c89a0d049194ca4a158681804d4c89a0d05daecca4a0d03009a991341a0ba5d194942b else 0x913e9f4a653194ca1a0601353226a3514ca632994941a066a644d04d268ca65250ac3404) else (if Nat.ble j 11 then 0xbf489b2b832928561a026a644d46a2e17065250ac340cd4c89a0a653194ca4a0d03009a9 else 0x91385c2b85c194942b06013537d913857065250ac1804d4c89b2d95c2e0ca4a1586809a9)))) else (if Nat.ble j 18 then (if Nat.ble j 15 then (if Nat.ble j 13 then 0x9141208b85c128561a026a64502812e1704a158681804d4c89f4fa5c2e0ca2b0d03009a9 else (if Nat.ble j 14 then 0x91351a89232994942b0d03353226a35176bb32928340cd4c89a0b85c194942b0d03009a9 else 0x913e9f4bb5d994340c026a644e170a48ca65250ac1804d4c89b2d949194ca4a1586809a9)) else (if Nat.ble j 16 then 0x9140a049232928561a0601353228140974ba250ac3404d4c89f4fa49194ca2b0d03009a9 else (if Nat.ble j 17 then 0x26a644d05daecca4a0d03009a991412089232928561a026a644d05d2e8ca4a1586809a9 else 0xd013537e91341246d250ac3404d4e6244d032928561a06013532268248ca65250ac340c))) else (if Nat.ble j 21 then (if Nat.ble j 19 then 0x68341249243218561a0601353226834124923c9e4941a060135322683412492369b4942b else (if Nat.ble j 20 then 0x5daed244a0d03009a991341a0ba5d248942b0d01353226834170b849128561a060135322 else 0x3c9e4941a066a644d049248da6d250ac3404d4c89a0d049248ca4a158681804d4c89a0d0)) else (if Nat.ble j 23 then (if Nat.ble j 22 then 0x250ac340cd4c89a092492190c2b0d03009a99134124923c9e4941a0601353226a3512492 else 0xd03009a991385c2b85c248942b0601353226cb6570b849128561a026a644d46a2e17092) else (if Nat.ble j 24 then 0xd03009a99144622b85c128561a026a6450f87ae1704a158681804d4c89f4fa5c2e1242b else 0x5da48941a066a644d05c2e1244a158681804d4c89e2f15c2e0561a066a644f0782e1702b))))) else (if Nat.ble j 38 then (if Nat.ble j 31 then (if Nat.ble j 28 then (if Nat.ble j 26 then 0x32928560c026a644d96ca492465250ac3404d4c89a8d449248ca4a1586819a991351a8bb else (if Nat.ble j 27 then 0x250ac340c026a6450f87ae9744a1586809a9913e9f49249194561a06013532270b852492 else 0x913c5e2bb5d86819a9913c1e0bb5d8681804d4c89a0ba5d248942b0d013532287c3d2465)) else (if Nat.ble j 29 then 0x66a644f078248ca2b0d03009a991446229232928561a026a644d05daed244a0d03009a9 else (if Nat.ble j 30 then 0x1586809a9c54892465250ac340c026a644d049248ca4a158681804d4c89e2f149194561a else 0xd03009a991341a092369b4942b0d01353226834174ba36928561a026a6fd22682e8da4a))) else (if Nat.ble j 34 then (if Nat.ble j 32 then 0xd0135322683412486430ac340c026a644d068248f279250681804d4c89a0d05daecf24a else (if Nat.ble j 33 then 0x26a644d0682ed76a6250681804d4c89a0d04d268ca4a1586809a991341a0ba5d268942b else 0x26a6451188c0a044a1586809a99143e1f0281128561a060135322683414ca632928340c)) else (if Nat.ble j 36 then (if Nat.ble j 35 then 0x26a6450f87b40ca4a158681804d4c8a1f0f82410942b0d013532281409a092250ac340c else 0x60135322683412465250ac340c026a6451188b40ca4a1586809a99141208d049128561a) else (if Nat.ble j 37 then 0xd030092268248ca5b250ac340c026a6452268248ca4a158681804d4dd9a09232928561a else 0x36928561a026a64504822e9744a1586809a9d0c89a092250ac3404d4ea644d049194942b)))) else (if Nat.ble j 45 then (if Nat.ble j 41 then (if Nat.ble j 39 then 0x91341244a0d03009a991341246d36928561a026a6450482248da4a1586809a99134174ba else (if Nat.ble j 40 then 0xd4c89a8d4491e4f24a0d0335322682ed7679250681804d4c89a8d45daecf24a0d033539f else 0x1586809a9913412486430ac340c026a7392268248561a06013532268248f279250681804)) else (if Nat.ble j 43 then (if Nat.ble j 42 then 0x4d194942b0d0135322682e9749a250ac3404d4c8a23115d2e8942b0d013539791340ca4a else 0x91351a8bb5da98941a066a72b2268194941a060135322682693465250ac3404d4c8a2311) else (if Nat.ble j 44 then 0x26a644d46a2994c652506819a99134176bb53128340c026a644fa7d2ed76a60d03009a9 else 0x53194941a06013532278bc54c650d0335322783c14c650d03009a9913e9f4a653194340c))) else (if Nat.ble j 48 then (if Nat.ble j 46 then 0xd4e1e449232928561a026a644d46a248ca4a1586819a9c4c892465250ac340cd4c89a0a6 else (if Nat.ble j 47 then 0xd013532288c45b265250ac3404d4c8a09046ca48942b0d013532288c460904250ac3404 else 0x328ac340c026a644e170a48ca4a1583009a9c24892465250ac1804d4c89b2d949194942b)) else (if Nat.ble j 50 then (if Nat.ble j 49 then 0x93499a09232928561a066a6ead049194942b0d03353227d3e92465158681804d4e024492 else 0xd03009a9b83412465158681804d4cde6ed049194941a06013537368248ca4a0d03009a9) else (if Nat.ble j 51 then 0x32928561a0601381c068248ca4a15868180468248ca4a238ac340c026a68f4768248ca2b else 0xd4c89a092))))))) >>> (9*(i &&& 31))) &&& 0x1ff
def zgroup (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 3 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x320580a83ffa8550291520985302514a0684d0191320584b01512a0ffefffffbffffefffffbffffefffffbff else 0x340640b01507fe84102202402801512a0524a41312604a4940d11a0324640b11602a4541ffaa0520981281a0) else (if Nat.ble j 2 then 0x7fe42080900200320610c015028850088104200a0120180281ffa8250090920182300508a07ff540a4130250 else 0xc0140200600a0100320600a8140220402444808810420440480142280488900c2180288503ff280480600a0)) else (if Nat.ble j 5 then (if Nat.ble j 4 then 0xd018830030050088102a0520981281a0320580a83ff7ffffc440811000c0480800c4180340600b014024040 else 0xc0140180100a00c0080500600402a0500680c00a0102624c09112022041081101200400809002002a0510a0) else (if Nat.ble j 6 then 0xa00c008050060040200600a010030050080500900c0140ffdfffff0380601c0300602644c08110024040062 else (if Nat.ble j 7 then 0x1007fdff830120200ffbff3feffc18028040204401ff7fe0c0480803ffffdfffff7ffffc180300c418031060 else 0x7feffcffbff3feffcffbff3feffcffbff3feffc180303feffcffbff018060140180100a00c00813226044081))))) >>> (11*(i &&& 31))) &&& 0x7ff
def zpoint (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 24 then (if Nat.ble j 11 then (if Nat.ble j 5 then (if Nat.ble j 2 then (if Nat.ble j 0 then 0x8a065c40c51628941684984f89f65864d1cd04485b8551d300419838d51a2091891c938c40d89e40f8a065c40c289516 else (if Nat.ble j 1 then 0x8a065c00440f51650284320238289f01804265851285f00340d3a084941619220985b64d18c89651a19889e04400440f else 0x65389604440c65c51628900440f8a041684f88485b50285540464d04201889f51a40c65840d00304338f28900204489e)) else (if Nat.ble j 3 then 0x220940f89e0448a065c00428951618c2021981923a089f04289e2098841c941665850200284f18940d38285b39a018 else (if Nat.ble j 4 then 0x51a89e0181d384919820240d40c8a040f65c0042895161df04350284385585b65800320240d19801840c65304219289f else 0x1865800389f04200220951689e04440c40f65c0048a028938264d18c89f19e04265800204489c8848962091895021c9))) else (if Nat.ble j 8 then (if Nat.ble j 6 then 0x2026585120430033a019885b64d8430181cd22004489e28965c5160048a040f84f1df38218c20264d85b88404319840d else (if Nat.ble j 7 then 0x20201218c65885504200340c19220904304400289e40f8a040d00451628985501284f84965319289f40d40c515513382 else 0x4340d3a08494160022090034048438961921cd50220289e04440c51628965c0048a040f84f89f4166521df65c382843)) else (if Nat.ble j 9 then 0x85b18c85504350220264d04201819265319820989e89f40d65c0048a040f04440c51628985b64d89f653198018042658 else (if Nat.ble j 10 then 0x4400251851a65850238264d01829c2841cd6585160185136581d319204464d28418c19838201851619e84f416884382 else 0x40d38c65819e41685b65320200c84f64d19285520904301e18c85e01889f0421988a001240c28965c40f51689e018513)))) else (if Nat.ble j 17 then (if Nat.ble j 14 then (if Nat.ble j 12 then 0x85540d65350219828401819289e00220900365c40c8a040f00489f5162890043a051a1cd04d1d384950284329c04439a else (if Nat.ble j 13 then 0x5351801204200465850201821a18c64d28438265851601251a6582961986531d300484f41604484988438218c85b64d else 0x4166583a001864d1df20205385521a05f1cd65300220904d0031d38a065f40c89f28900451640f65c50251a513018653)) else (if Nat.ble j 15 then 0x65819801800340c19265389f04400440f51665c89e8a028984f40d04418c50288489c19839a38251a19284989e38d043 else (if Nat.ble j 16 then 0x21a00340c0445208a028965c00440f51600404204400200400404404441684984f84318c85520250285b64d38204340d else 0x1cd1df64d84f19840465319201228485589f89e38d4165155123a018c84301850239a40d22085b1d338220204351a658))) else (if Nat.ble j 20 then (if Nat.ble j 18 then 0x40c51628941684f84985520284350218c85b04264d40400219201889f65365819889e40d04440c8a028965c00440f516 else (if Nat.ble j 19 then 0x1df8841981d389640d20904318984f41639a84305320201838219285b51a38d21a8496580028551cd8a004400440f65c else 0x38220204265829c89f50289e00265319201804340d0032098a040c04440f65c00451628918c65301250489f89e3a089c)) else (if Nat.ble j 22 then (if Nat.ble j 21 then 0x85501265365865b00351351564d40441651218c20219801840d1d340c50251a89f89e8a065c28900451640f41664d18c else 0x51638201884364d41601284f04289f65c1d220985520c85b40d65321840c0438a000400940f04451689e18985b044843) else (if Nat.ble j 23 then 0x21205301864d1921cc04441620c65384f04201e1d81898550121de85b00c2181d218c21e00465c00919851620240f002 else 0x64d01884389f19340d89e20920265c04251219889c50c04384951801540f04440c8a028900465804320919e8a0382843))))) else (if Nat.ble j 37 then (if Nat.ble j 30 then (if Nat.ble j 27 then (if Nat.ble j 25 then 0x84300319240d01851520251304364d18c3a089f8a019801301585b00c19e40f51865c01e51289e2890420123a038218c else (if Nat.ble j 26 then 0x4319e85501a19204419a01b89e65251689f40c28940d8a040f0043821cd65351e84921a84f40c19501250c193658220 else 0x65818c04401a20919e41665201e40f19a85501b84f19289f8a000c64c51619840c28904238284f50218c843202416209)) else (if Nat.ble j 28 then 0x65c40d20d1938a004489e04940f64989f0041d35162840430422965028498438986531cd3a001840400219b00365e012 else (if Nat.ble j 29 then 0x5f01819389e40f64d0498a004d65300465f1c965c51604251638240c00384385b41601265384f20985501800264d1cd else 0x40d40f0048a028965c5131c40031df50265885b21f51a21339a38201e4161cd38d19f84f2091d305364985518d00220d))) else (if Nat.ble j 33 then (if Nat.ble j 31 then 0x89f0020040040028a00520186585123a040c65238204418c0031d264d89f84385b01819865584905589e20200220950d else (if Nat.ble j 32 then 0x4041d584385b65389e1df01864d51205520240f40c1d21cd00321a6558a004d84f6528601d322050d05f00465f289513 else 0x4341684f84900365385b64d18c19865840d01a19250340f40c89f8a089e65c28951641305265839a19e18c1c951f053)) else (if Nat.ble j 35 then (if Nat.ble j 34 then 0x20319841620919218c02039a50340f06038265800321a04385b3a01d351a40d01a40c65c2203835202028a0502289855 else 0x40d50240c65385b65838264d84319a01841689f20904489e5090048a065c40f5160181cd04264d00285565305a84f849) else (if Nat.ble j 36 then 0x20240d1890181c939a85b40c1a06581e051a8434163a050240f38219a04452020965c00451650904200285500304384f else 0x365384304420285b01804319850f20f89e8a065c0042895161922203891c21da85551365318201218c64d21a84f404)))) else (if Nat.ble j 43 then (if Nat.ble j 40 then (if Nat.ble j 38 then 0x50f20c01838d38c84321a1d31891c952028939a50285b22065c20200451a38f51650d89665819250c50289f20d20c849 else (if Nat.ble j 39 then 0x84318c20289e40d65851b40f04400451628989f8a018c8551df3a020f65301250c50d20d19884928438204489e89f658 else 0x1c91d300321889e64251a3a084339840d50222020239b0045208a065a28900321841684940c50251885504384f192382)) else (if Nat.ble j 41 then 0x65385589e18c0020428a040d40c40f51628965800239a40420921b85528484f19e01241601821a66051b1cd51838240f else (if Nat.ble j 42 then 0x1b84f1d365339a01585b21a04f84918c40f0430035162898a065805504901500901b05b84f41684919264d85b19889f else 0x284904440c2898a065c00440f89c05b3a089684384251a19e65805589f00f00950201804920900285504289e65c416))) else (if Nat.ble j 46 then (if Nat.ble j 44 then 0x40d65885b39a20200418c84951519865c28989e50f64d89e50320204251b18c84f38285585301884340d50965819885b else (if Nat.ble j 45 then 0x8a004440f00451628900204289c85588419e3a01cd65350241585204318985350f51b84340c8a004450384f018509382 else 0x20219285564f38284921a65b00451628940c8a084904265884f89f41684350265500219218c38285820240d64985540c)) else (if Nat.ble j 48 then (if Nat.ble j 47 then 0x40c40f65c51600428986065804220985b01288419e5203a000385a39a01885865551a89f84364941684f50200218c643 else 0x50200240d65839a20265c1d300438d40c19822085551628984941664d38218c50220204265819851a0181d300204440d) else (if Nat.ble j 49 then 0x65319838f89f40d89e04440c8a028965c00451640f85e1cd85f51a86005301221a19241684f04484301838218c65385b else 0x41684984f84389650218c04265b20264d89c404002189018192658))))))) >>> (12*(i &&& 31))) &&& 0xfff
def zterm (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 44 then (if Nat.ble j 21 then (if Nat.ble j 10 then (if Nat.ble j 4 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x60004020002020001df8380a302889b02847c82487002426c0241908280678240e00180a380889b80847d00487080426c80415300244d00214300183c8014368011ec0200d481009100806800404900203280102500081580040d0002060001 else 0xd58402d58401a382209b82109302029302017d01207081086c81046a01026a01015300904d00844300603c80503680442700222700211680121680110e000a0e0009080006080005d484009102006801004900803280402500201580100d0008) else (if Nat.ble j 2 then 0xa380889b80849300817d00487080426a00415300244300183c8014eb8200d481009100806800404900203280102500081580040d0002020001e08602e08601a502227e8122a502217e81219c02129c021171010a7101096d01066d0105e00600 else (if Nat.ble j 3 then 0x3c80503680443680422880242880221800141800120f800c0f800a080005080003d484009102006801004900803280402500201580100d00080600040600020200017c02486f82426702415282244282183c0214668240488220320210e00180 else 0x2a022a1a821a0c020b7f01244380647f01224380625380943d00545380923d00520b820c72010c0b820a72010a6d01056d0103e00600d60404d60402a382209b82109302017d01207081086c81046c81026a01015300904d00844d0082430060))) else (if Nat.ble j 7 then (if Nat.ble j 5 then 0xd00040600020200017b8248660242658241650240e00180a380889b80849300817d00486c80426a00415300244d00224300183c8014368012eb0200d481009100806800404900203280102500081580040600020200012a022c1a821c0c020d else (if Nat.ble j 6 then 0xe00600d78408d78404a382209b82109302017d01207081087081046c81026a01015300904d00824300603c80503680422a80282a80241b00181b00140f800a0e00090f80060e0005d484009102006801004900803280402500201580100d0008 else 0x9300817d00487080446c80426a00414d0022430018368012e80200d481009100806800404900203280102500080d00040600020200012a022a1a821a0c020b2a02261a82160c02077f81287f81240b820a72010a7101090b8206720106710105)) else (if Nat.ble j 8 then 0x3c80483680422d00302d00281b00141800121680111b000c18000a168009d484009102006801004900803280402500201580101580080d0004060002020001df0380a282889002814802224202183182128f8280478220310210e00180a38088 else (if Nat.ble j 9 then 0x7b0528618509610510610508e10610e10608a80230458070a802284580685380923d00529c021153808a3d004a9c0209e00600da0410da0408a382209b82109b82089302017d01207081046c81026a01015300905300884d00824300603c8050 else 0x8f02888e82816482446382426302413082182f82128e02806282402f0210e001809b80889300817080446c80426a00415300284d00223c8018368012da8200d481009100806800404900203280101580080d00040600020200017b0530618511)))) else (if Nat.ble j 15 then (if Nat.ble j 12 then (if Nat.ble j 11 then 0x7d01107081046c81026a01015300884d00824300604300503c80483680422d00282a80242880222700212d00182a8014288012270011d484009102006801004900803280402500202500101580080d00040600020200015b02325a8230d90380 else 0x9100806800404900202500101580080d0004060002020001e98620e98610a802284580687f81247f0122438062a502217e8121a802184580587f81147f0112438052a502117e8111e00600e78420e78410a38220a382109b82089302017d0120) else (if Nat.ble j 13 then 0x1000283680220280224900803280403280201580080600027d02107082046c82026a02016802002500100d0004060002020001e00280d40110d28108d18102a380909b80889300817d00507080446c80426a00415300284d0022d48200d10100 else (if Nat.ble j 14 then 0x6c81026a01013680226801003280202500100d00040600020200017d01086a01016801002500080200016801005d80c85100c85d00c24b80c25d80a85100a85d00a24b80a25c00c05c00a05300884d00823c80481000483680420280423c8028 else 0x5300483c80283c80184900403280203280101580085c00605c00504900403280203280105c00605c00504900403280203280105d80645d80545c00605c00505300443c80243c80144900403280203280101580048201228101207d0110708104))) else (if Nat.ble j 18 then (if Nat.ble j 16 then 0x9102006801004900803280403280202500101580080d00040600020200017d00886a00816800802500080200015c00304900203280108100906800803280105d00625c00604d00423680224900403280200600025d80685d80585c00605c0050 else (if Nat.ble j 17 then 0x9302018101408101207d01107081046c81026a01015c00c05c00a05300884d00824300501b80503c80481000483a00440880443680420280423480410000414300301b80303c80281000283a0024088024368022028022348021000021d48400 else 0x5100a82b003810802c830124d684249702246d81244f00a429003418802c8201225d00a29382226a81224b80a2030023aa02218181211b80319182216881214980a1068023e00600db84402e0440db84202e0420a98240a98220a382109b8208)) else (if Nat.ble j 19 then 0x9702446d81444f00c429005418804c8201425d00c29382426a81424b80c2030043aa02418181411b80519182416881414980c1068043ac0230858130000031db04309f82307781305600b01c80381c0034ab02285d80a8d80428998228728128 else (if Nat.ble j 20 then 0xa68234a002589d824ca002389d822c94024394022373014c73012c5400cc5400ac4d80c34d80a3ac0250858150000051db04509f82507781505600d01c80581c0054ab02485d80c8d804489982487281485100c82b005810804c830144d68444 else 0x4300784300743c806ca00239db04319f82317781315600b11c80391c00353680638505505b84c8a906408085405a04c04184503004482e84448505305b84a8a906208085205a04a04184303004282e8424e18640e18620a78258a68254a78238))))) else (if Nat.ble j 32 then (if Nat.ble j 26 then (if Nat.ble j 23 then (if Nat.ble j 22 then 0x3c8028368022d48200cc01009100806800403280202500101580080d00040600020200014304703c84684d80d39182516881514980d1068053a00259db04519f82517781515600d11c80591c00554d80b39182316881314980b10680333c8078 else 0x5d00a25d00625c00a05300881100884d00820380825c00605300481100484d00420380424300303c8028368022490080490040328020250010158008060002e00280cd8108cc8102a380909b80889300817d00507080446c80426a0041430030) else (if Nat.ble j 24 then 0x3280101580047881317801301d80318881228801218781207d01107081046c81026a01011d00304d00224b00216801004900202500100d00040600020200016801006a01016801000200016801003a80a83500a23a80683500625d80a85d8068 else (if Nat.ble j 25 then 0x4900105d00625c00604d00423680224900403280200600025c00505c00304900404900203280105c00505c00304900404900203280105c00505c00304900404900203280105d80545d80345c00505300445c00305300243c8014490040490020 else 0x1580080d00040600020200015d801c5c00185300143c800c4900103280081580045d80385c00305300283c80184900203280101580085c00304900203280107880997800981d80196a00811d0018680080490010250008020001878090680080))) else (if Nat.ble j 29 then (if Nat.ble j 27 then 0x5c00a05800901d00905300881100885080840900844d00820380824b00810080815c00605800501d00505300481100485080440900444d00420380424b00410080414300303c8028368022d48400910200680100490080490040328020250010 else (if Nat.ble j 28 then 0x278052040043af02418801413700639202416901413300612580510700435e00b05e00705d80a85d80685d00a25d0062e00600dc8480460480dc8440460440ae8280ae8240a382109b82089302018781808781407d01107081046c81026a0101 else 0xaf02818801813700a39202816901813300a1258091070083b102508b0150a082507801503f80701e00521d8051b00248d884489a02487381483a806811804c8981443d806cd704449782446e014438806419004c8881429482426b0142350062)) else (if Nat.ble j 30 then 0x7d81917d815174018c74014c788191788151b102908b0190a082907801903f80b01e00921d8091b00288d884889a02887381883a80a811808c8981843d80acd704849782846e01843880a419008c8881829482826b01823500a2278092040083 else (if Nat.ble j 31 then 0x1580080d00040600020200015304c84d00d25300cc4d00c35984a8ae06808705805904a0470488468484598468ae0640870540590460470448468444e28680e28640a58292a40291a58252a402519e028c9e024ca10291950283a10251950243 else 0x4d00203280104900405d80605d80504900403c80203c80105d00605d0050490040368020368010e00280ca0110c80104c68102c58101a380909b80889300815300484d00424300303c8028368022d48200c50100910080490040328020250010)))) else (if Nat.ble j 38 then (if Nat.ble j 35 then (if Nat.ble j 33 then 0x1580080d00040600020200018100306800203280108780306800204900108200628100606c80423680226800403280200600028880628780606c80424d00226800404900200600025d80505d80305300405300203280105d00505d00304d0040 else (if Nat.ble j 34 then 0x7601081201087081040981046c81020481026a01010101018780c08100a07d00901e80907600881200887080840980846c80820480826a00810100815300484d00424300303c8028368022d48400910200680100680080490040328020250010 else 0x17008a0e8086b30281d504819282814a00c13380a12600918a01488a00c88881428880c28581308580b08381288380a88201228200a2e00600de05005f0500de04805f0480b28300b28280a382109b82089302018781408101207d01101e8110)) else (if Nat.ble j 36 then 0x4c014235812217010a0e8106b30301d505019283014a0141338121260111b60290dd8490a182905680d04000b01f0091b582889a82885180c83b00a813008c12808a5480cc3e00ac9802844f80c43900a419808c0a00869582824c00c23580a2 else (if Nat.ble j 37 then 0x7a04905f8481e38700e38680a48311a482919e830c9c830a9e828c9c828aa20311a20291b60310dd8510a183105681504001301f0111b583089a83085181483b012813010c12810a54814c3e012c9803044f814439012419810c0a0106958302 else 0x4d00424300303c8028368022d48200bb01006800804900403280202500101580080d00040600020200017d05906a05816a019170818c6c818a6c81867081867d0191848530b207008685408005207a05105f85018484b0b206808684c08004a0))) else (if Nat.ble j 41 then (if Nat.ble j 39 then 0x501029301010181017d00907080846c80826a00815300484d00424300303c8028368022d484009102009101006800804900403280202500101580080d0004060002020001e58300be0110bc8108bb81017d00907080846c80826a0081530048 else (if Nat.ble j 40 then 0xac0130ab0228ab0128aa8222aa8122e006008d8600e005008d8500b28280ae8240a98220a382101f82109b82081382089882040a8204960202050202930201018201b28180ae8140a98120a381101f81109b81081381089881040a8104960102 else 0xb01057181866b81824c814236012228011217810a0f01060581037e01914e01433781236981814a81413401212681111601090d8105078103b60290b60190b48284b48184b38282b38182b30281b30181b00248b00148af8242af8142ac0230)) else (if Nat.ble j 42 then 0xd820507820379819157815241013879019057015040813022811821011420811220011175818c75018a4501387481885201483b81282b811815010c14810a1401096f018655014c4401343e812c6e81845001443981242981141a010c0c8106 else (if Nat.ble j 43 then 0x3b82282b821815020c14820a1402096f028655024c4402343e822c6e82845002443982242982141a020c0c82060b02057182866b82824c824236022228021217820a0f02060582037e02914e02433782236982814a8241340221268211160209 else 0x930311a38318930309a383149b830c930305a383129b830a930303a383119b8309b18680ad8640a88620b18580ad8540a8852079829157825241023879029057025040823022821821021420821220021175828c75028a450238748288520248)))))) else (if Nat.ble j 67 then (if Nat.ble j 55 then (if Nat.ble j 49 then (if Nat.ble j 46 then (if Nat.ble j 45 then 0x2500101580080d00040600020200012c0230230228220221218220a382109b82089302017d01107081046c81026a01015300884d00824300503c80483680429102006801004900803280402d80202500101580080d00040600020200019b8318 else 0xe08501e08301e00500e78410da0408d78404d60402d58401e00300e78210da0208d78204d60202d58201a381109b81089301017d00907080846c80826a00815300484d00424300303c8028368022d48400d48200910100680080490040328020) else (if Nat.ble j 47 then 0x200015d0030490020368010820090680080368010e00140d38088d20084a380489b80446a0021d48100d080809100406800204900102500081580040d000202000164048c62048a64028c62028a610488610288e98510e98310e10508e10308 else (if Nat.ble j 48 then 0x1b8019688091498051e003002e02202e0210a381089b81048200a08200906a00815d00605d00501b80281000240880223800210000211b8018100014088012380011000011d482009101006800804900403680203680102500081580040d0002 else 0x9d8126a0011c9d8116db02289f81281c802c1c002ad802249981242b002c108026d6822297012229002a1880268280a11b80296880a1498061db02189f81181c801c1c001ad802149981142b001c108016d6821297011229001a188016828091))) else (if Nat.ble j 52 then (if Nat.ble j 50 then 0xd48100cf80809100406800204900102500080d0004060002020001a0012ddb02299f81291c802d1c002ba0011ddb02199f81191c801d1c001ba903204182283002242e8222a903104182183002142e8212a7812ca6812aa7811ca6811aa0012c else (if Nat.ble j 51 then 0x280220000214580181b80183f0014088014028012000011d482009101006800804900403c80203c80102500080d00040600020200015d80305d80284900203c80103c80086a0081680080020001e00140d30088d00082a380486c80226a0021 else 0x6880a1068023ad0118000019db02189f81185600581c001cd682149701144f005429001c6a8092030013688091068013e00300dc02202e0220dc02102e0210ab0120ab0110a381086c80826a00815d80605d80504580281b80283f0024088024)) else (if Nat.ble j 53 then 0x6182a16182916880a906802b68809906801b6102a0a903205a02604182282e8224610290a903105a02504182182e8214e20320e20310a6812ca6811cad0128000029db02289f81285600681c002cd682249701244f006429002c6a80a2030023 else (if Nat.ble j 54 then 0x21458018100018448014088014028012000011d482009101006800804900404300204300101580080d0004060002020001e00140cf0088ce80829b80487080244d0012d48100ce00809100406800204900101580080d0004060002020001 else 0x68023ad0118d8021899811872809810801c860094d682149701146d809418801c4b8052030013498051068013e00300e882202e0220e882102e0210ac0120ac01109b81088580a08580907080844d0042458028100028448024088024028022)))) else (if Nat.ble j 61 then (if Nat.ble j 58 then (if Nat.ble j 56 then 0x1580040d0002020001a903208082a03002282e8224a903108082903002182e8214ea0320ea03109d812c9d811c7300ac73009c4d80634d8053ad0128d802289981287280a810802c8600a4d682249701246d80a418802c4b8062030023498061 else (if Nat.ble j 57 then 0x900224e8021008021430018d482009101006800804d00404d00203280102500081580040d00020200015d00304d00203280108880906800804d0010e00140cd00849b80447d00286a0021430018d48100cb8080910040680020328010250008 else 0x1d8029d882249a0124118026d702229781221900268900a16900a13300312580295e80585e8038e003004602404602209b81048880c08880a07d00886a00815d00505880481d00481100440900424e80410080415d00305880281d0028110024)) else (if Nat.ble j 59 then 0xd0004060002020001ae0340470244468242ae03204702244682229e01469e01267d80c97d80a97880c97880a98b80c87800c83f80581d8049d882449a0144118046d702429781421900468900c16900c13300512580498b80a87800a83f8038 else (if Nat.ble j 60 then 0x3280085d80285d80185300205300103280085d80285d80185300205300103280087880997800981d80197d00886a00811d0018680080530010250008020001e00140cb00827d00286c80226a0021d48100ca8080910040680020328010250008 else 0xb00140b001207d00886c80826a00815d80501d00485580440900440380420080415d80301d0028558024090024038022008021d482009101006800805300405300203280102500080d00040600020200015d800c5300083280045d8018530010))) else (if Nat.ble j 64 then (if Nat.ble j 62 then 0x7d80a97880c97880a97800c81e004a1d8049d702449781443880546b00c227804a0400436900c12580490700437800a81e002a1d8029d702249781243880346b00a227802a0400236900a1258029070023e00300dd0240460240dd0220460220 else (if Nat.ble j 63 then 0xc98088c78082c60081a380485300244d00213c8014368011d48100c480809100404900203280102500081580040d00020600017b02c86182c17b02a86182a16102c0ae03405902504682446102a0ae0320590230468224e30340e303207d80c9 else 0xde82805f0280de82405f0240b30180b30140a381087e80881e80881200840980820480817e80481e80481200440980420480415300244d00213c8014368011d482009101006a00806a00404900203280102500081580040d0002060001e00140)) else (if Nat.ble j 65 then 0x5180a43b00941300861280855480a63e00964f80a23900921980860a00834c00a13580911700850e8083b68148dd8248a181485180643b00541300461280455480663e00564f80623900521980460a00434c00613580511700450e8043e00300 else (if Nat.ble j 66 then 0x8200306c80203280108880306c8020490010e00140c90088c70082c40081a380489300415300243c8014d48100c380809100404900203280102500081580040d0002020001b203807a0288b203407a0248e40380e40340b68188dd8288a18188 else 0x5f02805f0240a381089301018880a08200901e80887680841200847200820980820100818880608200501e80487680441200447200420980420100415300243c8014d482009101006c80806c80404900203280102500081580040d0002020001))))) else (if Nat.ble j 78 then (if Nat.ble j 72 then (if Nat.ble j 69 then (if Nat.ble j 68 then 0x5180a43b00941300860b81825480a63e00964f80a2390092198086d50281928181260089dd8248a181481f00495180643b00541300460b81425480663e00564f8062390052198046d502419281412600498a80a48a8064840094840054e00300 else 0xd48100c200809100404900203280102500081580040600020200017a838a6083837a834a6083432a018a0c01832a014a0c0143600382600342b203807a02885f8281b203407a02485f8241a48189a48149a20189a20149dd8288a181881f0089) else (if Nat.ble j 70 then 0xa381089301011e80887700841200847200820480820100811e8048770044120044720042048042010041430018d48200910100708080708040490020328010250008158004060002020001e00140c88088c30082c28081a38048930041430018 else (if Nat.ble j 71 then 0xa48149a20189a20149dd8288a181885680a84000981f00891280860b8182170086d502819281814a00a1338091260089dd8248a181485680684000581f00491280460b8142170046d502419281414a0061338051260049e003005f02805f0240 else 0xc18084c10082c080819300415300284d0022d48100c000809100404900203280101580080d00040600020200012a018a0c01832a014a0c0143848298b203808682a08002907a02885f8281848258b203408682608002507a02485f8241a48189))) else (if Nat.ble j 75 then (if Nat.ble j 73 then 0xe902805f0280e902405f0240b60180b601409301018580901200880980840480827e80810100818580501200480980440480427e80410100415300284d0022d482009101007d00807d00404900203280101580080d0004060002020001e00140 else (if Nat.ble j 74 then 0x5f8241ea8380ea83405180a813008c12808a5480ac4f80a419808c0a00864c00a217008a0e8086b68181d5028192818133809151806813004c12804a54806c4f806419804c0a00464c006217004a0e8046b68141d50241928141338051e00300 else 0x7080426c8041d482009301009300806800404900203280102500081580040d0002060001e50180bd8088bc00847d00487080426c8041d48100ba80806800404900203280102500081580040d0002060001b203808002905f8281b20340800250)) else (if Nat.ble j 76 then 0x7180c36b80c12800891780850f0083b68148b680c8b50142b500c2b40141b400c18d83008d8280b30140a501081f81089c01041381049901020a8102968101050101b300c0a500881f80889c00841380849900820a80829680810500817d0048 else (if Nat.ble j 77 then 0x2081097581467501457481442b810c1501061481056f01436e814229810a1a01060c81037181436b81412801091781050f01037900c822808c21008a2080897580c67500c57480c42b808c1500861480856f00c36e80c229808a1a00860c8083 else 0xd482009b81009b80806800404900203280102500080d0004060002020001e48180bd0088ba00814d0022430018368012d48100b980806800404900203280102500080d0004060002020001ad8320a88310ad82a0a8829079014822810c21010a)))) else (if Nat.ble j 84 then (if Nat.ble j 81 then (if Nat.ble j 79 then 0x78083b08122b080a2ad0118ad0098ab8112ab80928d83008d8280b00120ab0110a801081f81089f01040a81049d01020501029c0101018101b000a0ab0090a800881f80889f00840a80849d00820500829c00810180814d0022430018368012 else (if Nat.ble j 80 then 0xf01060581034e01233781134a81213401112681090d81050781035780aa5700a840809821008c20808a20008944009c5000a439809429808c0c80860b00854c80a236009228008a0f00860580834e00a33780934a80a13400912680890d8085 else 0xb880817080446c80426a00413c8018368012d48100b800806800404900203280101580080d0004060002020001b18340b182c057812a57012840811821010c20810a20010944011c50012439811429810c0c81060b01054c812236011228010a)) else (if Nat.ble j 82 then 0xa8104a60102050102a50101018101b600c0ac0090a80088138088a700840a8084a60082050082a500810180817080446c80426a00413c8018368012d48200a38100a380806800404900203280101580080d0004060002020001d98180b90088 else (if Nat.ble j 83 then 0x1a008c0c80860b00857180c66b80c236009217808a0f00860580833780936980c13400911600890d8085078083b78144b780c4b70142b700c2b68141b680c1ad0118ad0098ac8112ac80928d83008d8280b60140ac0110a80108138108a70104 else 0x14810a1401096f01463e811c6e81443981141a010c0c81060b01057181466b814236011217810a0f01060581033781136981413401111601090d81050781037580cc7500ca7480c83b809815008c14808a1400896f00c63e809c6e80c4398094))) else (if Nat.ble j 87 then (if Nat.ble j 85 then 0x1580080d00040600020200017d01207081046c81026a01015300884d00824300603c80483680422c80302480182400116801004900803280402500202380101580080d0004060002020001ad8320ad82a075814c75014a7481483b811815010c else (if Nat.ble j 86 then 0x6981814a81413401212681111601090d81050781031f82101382080a82040502020182011f81101381080a81040501020181017d00907080846c80826a00815300484d00424300303c8028368022e00200e00100680080490040328020250010 else 0x75818c75018a4501387481885201483b81282b811815010c14810a1401096f018655014c4401343e812c6e81845001443981242981141a010c0c81060b01057181866b81824c814236012228011217810a0f01060581037e01914e0143378123)) else (if Nat.ble j 88 then 0x2982141a020c0c82060b02057182866b82824c824236022228021217820a0f02060582037e02914e02433782236982814a82413402212682111602090d8205078203798191578152410138790190570150408130228118210114208112200111 else (if Nat.ble j 89 then 0x2500101580080d000406000202000179829157825241023879029057025040823022821821021420821220021175828c75028a4502387482885202483b82282b821815020c14820a1402096f028655024c4402343e822c6e8284500244398224 else 0xe00300a381109b81089301017d00907080846c80826a00815300484d00424300303c8028368022d48200910100680080490040328020)))))))) >>> (24*(i &&& 31))) &&& 0xffffff
def zunary (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 44 then (if Nat.ble j 21 then (if Nat.ble j 10 then (if Nat.ble j 4 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x82d7617618e18e18e187d5d987d8e187d3d93f13ed3e93e507106d06d0690690693e13d93d907106d0692493d93d93d9 else 0x88d88d3f13ed8398393e93e507107107106d06d0690690692652652752759219218318310895dd07106d0692652613f5) else (if Nat.ble j 2 then 0x3f13ed4553e929587d06d0690693e108960507106d0692652613f53d97717713f13e93f13e95f95f98fd8fd071071289 else (if Nat.ble j 3 then 0x690690692652652612613f53f53d93d908962d07106d0692652613f53e13e13d962946187d8e983d8e507106d069289 else 0x4994998e13e90693e906906d06906d06949929549929587d87d2890a90a93f13ed4553e929507107187d06d06d06d069))) else (if Nat.ble j 7 then (if Nat.ble j 5 then 0x4a57793d90ad90587d0ad2893f13ed4552ad0712a906d06d0690690693e10893f507106d0690812613f53d94994998e1 else (if Nat.ble j 6 then 0x2890990993f13ed4552ad0710710712a906d06d06906906907507525d25d89991d89991d08963507106d0692652614a5 else 0x4553e929507187d06d0690693e126126107106d0692612612613d92c12bd42d2c12bd42d64964964507187d64507187d)) else (if Nat.ble j 8 then 0x690690b50b527d4c54b527d4c54b508965107106d0692653e13e13f577d3d97712718e106d83d0695f906d0692613f1 else (if Nat.ble j 9 then 0x4e12a94e14e10e10e10dd0690dd06906d0690d506d0690d52894054053f17a17a14553e929507187d06d06d06d069069 else 0x2718e18fd90587d0690690f50f10692893ed45529507187d06d06d0690693e108926507106d0692610812652494e12a9)))) else (if Nat.ble j 15 then (if Nat.ble j 12 then (if Nat.ble j 11 then 0x7129507187d06d06d0690690690690f941d4f15e10f941d4f15e108965107106d0694894892613f577d3d92d52d1771 else 0x6906910d0690690690690691091090c506929507106945587d0c506929507106945587d2891011017a17a13ed455071) else (if Nat.ble j 13 then 0x6911979d6750690694f90692d90694f579d10d0693e1 else 0x0)) else (if Nat.ble j 18 then (if Nat.ble j 16 then 0x67913d11d47d47d2652c50795fd24d000000000000000000000000000000000000000000000000000000000000000000 else (if Nat.ble j 17 then 0x4f913d13d3e92e513d4f511d11d4c111d2650752c52750799214c98a924d1292650752c52750799214c98a924d1290b9 else 0x8e91553dd8fd9219218fd2f192192113d11d2ed69506d78945587d91d8e187d2e91291410b988d0b988d7cd7cd3f13ed)) else (if Nat.ble j 19 then 0x9218fd2f192192113d11d2ed69506d78945587d91d8e187d2e91293f13e912907507564906d3f941d5f94c188d2757c9 else (if Nat.ble j 20 then 0x9212719212719214554558fd8fd2f12f12e92e93f13e912907507564906d3f941d5f94c188d2757c98e91553dd8fd921 else 0x8e53053058e191d91d87d91d91d4b512988d8e977588d30188d88d92188d8e977588d30188d88d921771771271921271))))) else (if Nat.ble j 32 then (if Nat.ble j 26 then (if Nat.ble j 23 then (if Nat.ble j 22 then 0x79d10d06d3e106d06d10d06d06d06d06d06d83d8e52e98e187d2e91298e191d91d87d91d91d4b52e98e187d2e9129069 else 0x6d4c162506d06d45506d30906d87d10d) else (if Nat.ble j 24 then 0x0 else (if Nat.ble j 25 then 0x0 else 0x261081601249000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) else (if Nat.ble j 29 then (if Nat.ble j 27 then 0x10d6556b12612750819216558a924991d10d6556b12612750819216558a924991d10d79d10d08969d07148948910d489 else (if Nat.ble j 28 then 0x31978945587d31591d87d31591d91d4ed4ed79d79d10d10d28908988d08988d7a17a16bd3ed45507107107129507187d else 0x45587d31591d87d31591d91d3f16495313e90696b12495f988d2757c98e53dd8fd3059219218fd30592107131d695069)) else (if Nat.ble j 30 then 0x87d87d8fd8fd87d87d3f16495313e90696b12495f988d2757c98e53dd8fd3059219218fd30592107131d695069319789 else (if Nat.ble j 31 then 0x710710710718e906d2f191d8e577588d32988d9218e577588d32988d92117517531d91d31d91d9219218e14558e1455 else 0x1790f10ad8a987d66532d5d97c906d0695250690713e107106d069071)))) else (if Nat.ble j 38 then (if Nat.ble j 35 then (if Nat.ble j 33 then 0x2a5269441251000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else (if Nat.ble j 34 then 0x9016dd2699219016d925191d06d0697e90759016dd2699219016d925191d06d06d06906906909d5352a52a506d06965d else 0x3496f58e191d91d91d12991d8e98e906d06d0690698e58e50690690e909d88d09d88d33d33d3f16e945506d0697e9075)) else (if Nat.ble j 36 then 0x6d0693496f58e191d91d91d12991d53188d07506d0692c93ed5f906d0693f56dd2f13059212f130592192134d06d069 else (if Nat.ble j 37 then 0x88d4e517d17d91d91d92134d92134d8e18e153188d07506d0692c93ed5f906d0693f56dd2f13059212f130592192134d else 0x6d0690690692893e107106d0692652613f56053d988d87d87d8fd90590546187d83d77530132988d4e583d775301329))) else (if Nat.ble j 41 then (if Nat.ble j 39 then 0x8313d991d3e929507187d06d06d0690690690893e13e107106d0692652613f54393d97750f55f98e13e92954e987d06d else (if Nat.ble j 40 then 0x6906906906906908988d08988d07106d0692650752612753f59218958313d991d07106d0692650752612753f5921895 else 0x91d36907106d0692652613f53d987d91d12987d91d12991d91d4b591d3e93e929529518918987d87d06d06d06d06d069)) else (if Nat.ble j 42 then 0x4b591d87d06d06964906d0693f99210752c98fd9058e57c98e98e51553dd27591d9052f13053058fd2f1305921921921 else (if Nat.ble j 43 then 0x8e51553dd27591d9052f13053058fd2f130592192192191d36907106d0692652613f53d987d91d12987d91d12991d91d else 0x8e12718e19219218e170d36d45591d8e188d30132988d30132987d06d06964906d0693f99210752c98fd9058e57c98e9)))))) else (if Nat.ble j 67 then (if Nat.ble j 55 then (if Nat.ble j 49 then (if Nat.ble j 46 then (if Nat.ble j 45 then 0x2652613f57813d97757758e17755595557113e929507187d06d06d06906906928907106d0693e10892610890893d9271 else 0x4554557195e95f13795157897195e95f137951578937537142d3e929507187d06d06d0690690693e13e17a107106d069) else (if Nat.ble j 47 then 0x24d0000000000000000000696297f90690694f506986d06906910d0690690690698fd9058fd9057c97c93f13f13ed3ed else (if Nat.ble j 48 then 0x91d87d33514188d88d3f13ed13d13d4f511d11d19d19992124d12919d19992124d1290b94c913d11d4c94c92652c5079 else 0x92156592162919d7f937d88d1997f992192192192192187d91d87d33562919d7f937d88d1997f992192192192192187d))) else (if Nat.ble j 52 then (if Nat.ble j 50 then 0x6956906952579d0690690690698e191d91d91d4b58e191d91d91d4b577588d88d92177588d88d921565921565921565 else (if Nat.ble j 51 then 0x8811290b50753899218811290b949d13d11d7217212cd08d4452550000000000000000000000008e51193850691ad4f5 else 0x87d1290dd12988d07506d9219219212f19219054b587d1295711b188d1b188d8018013f13114f511d11d0b5075389921)) else (if Nat.ble j 53 then 0x2a92a987d12987d1294e177530188d9214e177530188d9217717719219210dd12988d07506d9219219212f19219054b5 else (if Nat.ble j 54 then 0x1290f92751699218811290b963113d11d6316312c507944924d83d79d3850692d957506972d06906910d069069069069 else 0x1295f988d2757c93dd8fd9219218fd92106d4e52e91295711c188d1c188d8058055f913d13d6b511d0f9275169921881)))) else (if Nat.ble j 61 then (if Nat.ble j 58 then (if Nat.ble j 56 then 0x6d06d06d77588d88d92177588d88d9217717719219218fd8fd2e92e95f988d2757c93dd8fd9219218fd92106d4e52e9 else (if Nat.ble j 57 then 0x92124991d4ed08965507165565510d65526108124900000000000000000006d1c906d06d87d57506d8c506d06d10d06d else 0x58588d1cd92192192192187d87d33191d4ed4ed28988d88d3ed07107164987d10d6551d11cd92124991d10d6551d11cd)) else (if Nat.ble j 59 then 0x6d06d06d77588d92177588d92192192187d87d87d87d73973906958588d1cd92192192192187d87d33191d739739069 else (if Nat.ble j 60 then 0x8e90a57c91d987d06d73d06d7c979d06d else 0x81981907190587d10d58939592188191d10d58939592188191d0894a107174174110d66109544d259000000000000000))) else (if Nat.ble j 64 then (if Nat.ble j 62 then 0x87d87d87d39d5893999219213059058814b587d91d91d39d5893999219213059058814b587d91d91d7751dd88d1dd88d else (if Nat.ble j 63 then 0xf18fd90587d87d87d4f54f587d81d87d87d4f587d87d2a987d4e12a94e12a94e17753299214e177532992117517587d else 0x4e14e14e14e181d81d53187907581d1ed1e987907581d1ed1e916116111111109d5414954951611117a564d26960d87d)) else (if Nat.ble j 65 then 0x8e98e53dd81d2f13052f13058fd1ed1611119059055314e10758e98e53dd81d2f13052f13058fd1ed161111905905355 else (if Nat.ble j 66 then 0x4e91f90ad87d70d5d91d91ad07174d4e906d0690710710710713a94e13a94e13a93a95314e1075 else 0x88d88d3f145506d0692019011fd26992191d06d0692019011fd26992191d1d91ad09d8bd90190106d06989d901269251))))) else (if Nat.ble j 78 then (if Nat.ble j 72 then (if Nat.ble j 69 then (if Nat.ble j 68 then 0x8e98e51fd4992f13052f130592191d91d91d88d20191d8e98e51fd4992f13052f130592191d91d91d8e98e98e58e50e9 else 0x29559d2953092d92952952953e54998e14998e14998e14998e149949977588d4e577588d4e591d91d8e18e188d20191d) else (if Nat.ble j 70 then 0x3f145520d90112d9015a591d20d90112d9015a591d1bd09d8bd90190106d0698a190190125129515d5a187d2955d92d9 else (if Nat.ble j 71 then 0x91d8e18e188d20d06d83d91d12d5a93b591d91d91d12991d88d20d06d83d91d12d5a93b591d91d91d12991d0e988d88d else 0xad21587d87d7c906d3e95ad3e906d0693e92ad3e93e93b98e13b98e183d77530132988d91d83d77530132988d91d91d))) else (if Nat.ble j 75 then (if Nat.ble j 73 then 0xe588d0e588d33d33d8e10695b59210cd5b191d0695b59210cd5b191d06d06d19161582182106d069615269615251649 else (if Nat.ble j 74 then 0x91d17d17d06d41d5b52f12f192192106d7f937d8e191d91d12906d41d5b52f12f192192106d7f937d8e191d91d129355 else 0x3e53ad1953c13c10711651152652913f56197710f55f987d5d95d97115c15d94554f945545545545577532991d775329)) else (if Nat.ble j 76 then 0x4616955e95f16f53e93e98fd8fd9059052292290712650752752754994993c58290712650752752754994993c58293e9 else (if Nat.ble j 77 then 0x7598fd9057c91553dd7599058fd4994994994616955e95f16f56493f94997598fd9057c91553dd7599058fd499499499 else 0x8989589507106d0692853f58953d97750f58e106d0690695555c932d06d0693ed3ed3ed3ed3013293013296493f9499)))) else (if Nat.ble j 84 then (if Nat.ble j 81 then (if Nat.ble j 79 then 0x91d06d06d06906906906988d88d06d0690b50753c99218958a94b591d06d0690b50753c99218958a94b591d06d069069 else (if Nat.ble j 80 then 0x6f578991d12991d12991d4b591d06d06d0699213cd2c93052f130592192191d06d0695e96f578991d12991d12991d4b5 else 0x8e129570d87d0690695595d566506d0693f13f13f13f188d88d06d06d0699213cd2c93052f130592192191d06d0695e9)) else (if Nat.ble j 82 then 0x92152d8a95e191d0710690f927541d92152d8a95e191d2953ad87d06906908952d52d07106d0692613f58953d97755f9 else (if Nat.ble j 83 then 0x92192191d4616950695f16f578912987d12991d4b591d29529523d23d87d87d06906906906988d88d0710690f927541d else 0x3d591d9053058fd30592192191d4616950695f16f578912987d12991d4b591d8fd9057c98e53dd3d591d9053058fd305))) else (if Nat.ble j 87 then (if Nat.ble j 85 then 0x2613f58313d96492954e987d8e906d83d8e50692452418e117906d06928984d2612892893d93013018fd9057c98e53dd else (if Nat.ble j 86 then 0x87d91d12991d91d4b591d0fd4fd92183191d0fd4fd92183191d6492954e987d8e906d83d8e506984d84d17906d069265 else 0x8fd9058e57c98e98e54fd92188191d9052f13053058fd2f130592192188191d3694e906d0692652613f53d987d91d129)) else (if Nat.ble j 88 then 0x92192188191d3694e906d0692652613f53d987d91d12987d91d12991d91d4b591d87d06d8e528d06d83d4fd92188191d else (if Nat.ble j 89 then 0x2001801000800087d06d8e528d06d83d4fd92188191d8fd9058e57c98e98e54fd92188191d9052f13053058fd2f1305 else 0xb00a80a0098090088080078070068060058050048040038030028)))))))) >>> (12*(i &&& 31))) &&& 0xfff
def ztwice (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 44 then (if Nat.ble j 21 then (if Nat.ble j 10 then (if Nat.ble j 4 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x4014014018e18e18e187d5d987d8e187d3d93d93d925125125125924924d25524d3d93d93d925124924d3d93d93d93d9 else 0x88d88d5f55ed3fd3fd88942942528128183541907d27941576576527527592192188588541141126d08507d41140d409) else (if Nat.ble j 2 then 0x89589561961590160d44d4494457817814394416015fd77d77d77982d77177176d89176d8915f95f98fd8fd431431769 else (if Nat.ble j 3 then 0x48147d47d78d78d84984984584584184147147129d47947547147146d46946940146545945d0a5299299459625621831 else 0x49949941d6156316156314a149d4a149d49990149990149549584d0a90a989589576d6159012a52a549148d489489485))) else (if Nat.ble j 7 then (if Nat.ble j 5 then 0x46d46d4090ad0ad3e50ad3f53f53f53f526926926909508107908d0793f53f53f52690810793f53f53f53f549949941d else (if Nat.ble j 6 then 0x8ed09909989589576d4b92b92b99012b564163d79579563907507525d25d4b191d4b191d79146d2b14ad4a946d46d46d else 0x29161590190164d2612c52c52612612612a52612c526126126126164564579964564579964964964590187d64590187d)) else (if Nat.ble j 8 then 0x4cd4c90b50b527d8554b527d8554b53e13e12a548947d3e13e13e146d47140d0c95f90c50c179d0bd5f94c179d261261 else (if Nat.ble j 9 then 0x4e10e54e14e10e10e10dd0d90dd0d94dd4d90d54dd4d90d584d4054058953e13e16596159019014d54d14d16556314cd else 0xf50f56650f10f10ed0ed0f50f10ed2652852658a189d7a56616552cd26526526526565d4892652652652652654e10e5)))) else (if Nat.ble j 15 then (if Nat.ble j 12 then (if Nat.ble j 11 then 0x2a59019018a54a165547d47d49d4c90f941d7a95e10f941d7a95e13e13e12a548947d3e13e13e146d4714114ed4ed0f5 else 0x6906910d0690690690690691091090c51053e56714c966d4350c51053e56714c966d43584d1011013e13e18956692a5) else (if Nat.ble j 13 then 0x1000c0080040000000000000000690ed79d62106906911506906906911110d10d06947d else (if Nat.ble j 14 then 0x3403000001c00000000000000002c02801800000001402405d02005d02405d02005d01c01c018014000000000000000 else 0x2c00000001000000000003803800c00000003403400800000004804803003002800000000400000000004404003c038))) else (if Nat.ble j 18 then (if Nat.ble j 16 then 0x47d00400047d47d47d47d4a947507d04c04802400000004400000005002000005004000000000000000004c04c03c03c else (if Nat.ble j 17 then 0x68902402402001c01801401001000c0086310756312756819214c98a967d1296310756312756819214c98a967d12947d else 0x2752752758fd92192192192192192102c0288a96998a951545587d91d12912915112969168d88d68d88d47d47d51150d)) else (if Nat.ble j 19 then 0x92192192192192102c0288a96998a951545587d91d1291291511292fd2f91290750750750750750b52f5030275275159 else (if Nat.ble j 20 then 0x9210759210759215195191591599219211511512fd2f91290750750750750750b52f50302752751592752752758fd921 else 0x2750a10a191d91d91d91d91d91d4b512988d88d88d88d88d88d88d88d88d88d88d88d88d88d88d88d771771275921275))))) else (if Nat.ble j 32 then (if Nat.ble j 26 then (if Nat.ble j 23 then (if Nat.ble j 22 then 0x11d11d06d48906d06d11d06d06d06d06d06d0b10b115112912915112991d91d91d91d91d91d4b5151129129151129091 else 0x6406406000000000000006000000000000005c05805400000000000000000006d4c162506d06d16506d06d06d16111d) else (if Nat.ble j 24 then 0x400008c08800008400008007c07807407000000000006000000000000000005c06c058000054125121125121068068 else (if Nat.ble j 25 then 0x9408000000000000000007c07c00000001007807800000000c07407400000000809009007000007000006c000000 else 0x4894ad47908509c08c00000000000000009808800000000000000008400000009c098000090000068000000000094064))) else (if Nat.ble j 29 then (if Nat.ble j 27 then 0x446556b151d2756ad9216558a96a991d0446556b151d2756ad9216558a96a991d04003c038489489034489489000489 else (if Nat.ble j 28 then 0x8a95154f94f50d191d91d0d191d91d8b58b506006005c05c6c56c188d6c188d48948952d52966905805805405004c048 else 0x4f94f50d191d91d0d191d91d3f11716b10686c96b13253212752751592752756b50a19219219210a19210648a96998b9)) else (if Nat.ble j 30 then 0x91d91d15915906c06c3f11716b10686c96b13253212752751592752756b50a19219219210a19210648a96998b98a9515 else (if Nat.ble j 31 then 0x7107107107188d07592191d0b188d88d0b188d88d0b188d88d0b188d88d1751758a991d8a991d9219213256cd3256cd else 0x1405c0a40a40580000000a00a00540000001790f10ad45987d07107107107107113d13d13d0712a507107113d071)))) else (if Nat.ble j 38 then (if Nat.ble j 35 then (if Nat.ble j 33 then 0x2a52b129d26d0b40000000b80000000b80b00000000000000000b40b00000000000000000ac0ac0000000180a80a8000 else (if Nat.ble j 34 then 0x9016dd9019219016d949591d0880846150759016dd9019219016d949591d08007c0780740702a52a52a52a50340042a5 else 0x6d96d934591d91d91d12991d8e98e90900903413418e58e508c08c6f161588d61588d2a52a56ed6ed339088084615075)) else (if Nat.ble j 36 then 0x6d96f96d96d934591d91d91d12991d3510750750750910753ed7ed53d5396fd6dd9210a19219210a19219216d96d96f9 else (if Nat.ble j 37 then 0x88d10117d17d91d91d9216d99216d90750753510750750750910753ed7ed53d5396fd6dd9210a19219210a19219216d9 else 0x65563149d4c97a13e153569d67965165163562d5dd88d10107515915992169991d0b188d88d0b188d1010b188d88d0b1))) else (if Nat.ble j 41 then (if Nat.ble j 39 then 0x83170191d6158698694954a165563149d4c93e13e13e12a548947d3e13e146d4714117750f55f98e16158bd8bd5414a1 else (if Nat.ble j 40 then 0x35d35935918118184d88d84d88d2a570970589507589527589592189583170191d2a5709705895075895275895921895 else 0x41d55155154d5498318318317f191d91d12991d91d12991d91d4b591d36536518d18d18918954554536136118518535d)) else (if Nat.ble j 42 then 0x4b591d0750750910750750910750b50750751591592751592752752752752750f99219210a10a19219210a1921921921 else (if Nat.ble j 43 then 0x2752752752750f99219210a10a19219210a192192192141d55155154d5498318318317f191d91d12991d91d12991d91d else 0x752750f992192141d8a98a96cd91d91d88d88d0b188d88d0b10750750910750750910750b5075075159159275159275)))))) else (if Nat.ble j 67 then (if Nat.ble j 55 then (if Nat.ble j 49 then (if Nat.ble j 46 then (if Nat.ble j 45 then 0x3e13e179147141177577513177508908919519109d09d09d0890890b90b90b908909d0890b9089089089089089089075 else 0x4554553e15e95f13795157893e15e95f13795157893e13e155d6157f57154954a165563149d4c93e13e13e12a548947d) else (if Nat.ble j 47 then 0x4150bc0000000bc0a00000690ed0bd0690691110694c906906910d0690690690691591591591591591593f13f13ed3ed else (if Nat.ble j 48 then 0x91d1291a169188d88d50956109809850509409419d19992171d12919d19992171d1294c94c90700384c94c94c94c9639 else 0x92119d92119d19d19d1a91991991991a592192192192187d91d1291a119d19d19d1a91991991991a592192192192187d))) else (if Nat.ble j 52 then (if Nat.ble j 50 then 0x6938106906979d06906906906991d91d91d91d4b591d91d91d91d4b588d88d88d88d88d88d88d88d19992119992119d else (if Nat.ble j 51 then 0x8811290b507538992188112949d49d07403c49d49d49d7954812790c00c006c0000000c00a40008e50ed2990691ad111 else 0x1291290dd1290750750750b59219219219218811b51291297851b188d1b188d56d56d7298510a009c09c0b5075389921)) else (if Nat.ble j 53 then 0x1b91b91291291291294e188d88d88d88d4e188d88d88d88d7717719219210dd1290750750750b59219219219218811b5 else (if Nat.ble j 54 then 0x1290f927516992188112963163107804063163163179548507d83d79d2990691bd4ed06938d06906910d069069069069 else 0x1290c52752751592758fd9219219219218811c51511297851c188d1c188d57d57d7315795798518b50f9275169921881)))) else (if Nat.ble j 61 then (if Nat.ble j 58 then (if Nat.ble j 56 then 0x6d06d06d88d88d88d88d88d88d88d88d7717719219211591591511510c52752751592758fd9219219219218811c5151 else (if Nat.ble j 57 then 0x92173591d8b565565507c65565500865565563d4190c40000000c40a800006d0c106d06d16111d06d65506d06d11d06d else 0x1d11cd1cd1d59219219214f591d58591d8b58b56c588d88d80d0a80a85818090a46551d11cd92173591d0a46551d11cd)) else (if Nat.ble j 59 then 0x6d06d06d88d88d88d88d88d88d92192191d91d1d11d17391d11d11d11cd1cd1d59219219214f591d58591d7391d11d1 else (if Nat.ble j 60 then 0xcc0cc00000002c0c80c800000002809c0980000cc0c80000ac0000000008e90a506d1d916106d39106d06d4c106d else 0x7457450b46110b00ac58939592188191d0ac58939592188191d4a14a10804a14a100c4a164148d83509c000000098000))) else (if Nat.ble j 64 then (if Nat.ble j 62 then 0x91d0bc0bc0b85895899219210a18818811e191d91d91d0b85895899219210a18818811e191d91d91d6091dd88d1dd88d else (if Nat.ble j 63 then 0xf13e516d87d87d87d4f54f587d3a187d87d4f587d87d2a987d4e11e54e11e54e188d0b188d4e188d0b188d17517591d else 0x4e14e14e14e158d58d7498d107581d1ed1e98d107581d1ed1e90b08090a05054954954954950480148a54d52b549187d)) else (if Nat.ble j 65 then 0x81d59559181d1ed1f51ed1f51ed1ed1e91f11e91e93a507507581d59559181d1ed1f51ed1f51ed1ed1e91f11e91e9421 else (if Nat.ble j 66 then 0xd00000000d00000004e90f10ad87d3ad3ad90531107159907107113d0710710710714e14e14e14e13a93a93a5075075 else 0x88d88d61d5e50c40c02019011fd75192191d0c40c02019011fd75192191d61185171586990190104c018901901901425))))) else (if Nat.ble j 78 then (if Nat.ble j 72 then (if Nat.ble j 69 then (if Nat.ble j 68 then 0x1fd1fd1fd4999210a19210a192191d91d91d2012012051fd1fd1fd4999210a19210a192191d91d91d8e98e98e58e56f1 else 0x2953b12952952e52952952953e549941d49941d4992a14992a149949988d88d10188d88d10191d91d205205201201205) else (if Nat.ble j 70 then 0x61d5e520d90112d9015a591d20d90112d9015a591d8517f586990190105001c9019019014292956652095d92953e56b5 else (if Nat.ble j 71 then 0x91d21121120d20d20d20d21112d5a95a591d91d91d12991d20d20d20d20d21112d5a95a591d91d91d12991d75588d88d else 0xad21987d3e90716493e98dd3e90713e93e92ad3e93e95a94bd5a94bd0b188d88d0b188d1010b188d88d0b188d10191d))) else (if Nat.ble j 75 then (if Nat.ble j 73 then 0xe588d0e588d6156158253bd5b59210cd5b191d3bd5b59210cd5b191d0b45816156156156150540206154b9615889649 else (if Nat.ble j 74 then 0x40517d17d5bd5b95b59219219219210cd2210cd21d91d91d1295bd5b95b59219219219210cd2210cd21d91d91d129451 else 0x5e55e555d66966933966968966965976d76d1310f50c58e145545542d42d4554554f945545545545588d0b140588d0b1)) else (if Nat.ble j 76 then 0x5c55c58298298295455458fd8fd905905229229225669075275275499499619829225669075275275499499619829825 else (if Nat.ble j 77 then 0x751591591592752752754994994994994995c55c58298298290750750b5075159159159275275275499499499499499 else 0x3e18958956ed52950d8958958955ed7750f58e13ed5f93ed3713716e93ed3ed3ed3ed3ed3ed22922d22922d0750750b5)))) else (if Nat.ble j 84 then (if Nat.ble j 81 then (if Nat.ble j 79 then 0x91d2352350d90d923123188d88d75d5cd0b50753c99218958a94b591d75d5cd0b50753c99218958a94b591d80d731561 else (if Nat.ble j 80 then 0x8a95d191d12991d12991d4b591d0750750910b50750750a19210a192192141d8a98b98a98a95d191d12991d12991d4b5 else 0x8e13f13f15313f13f13753753f16bd3f13f13f13f13f188d88d0750750910b50750750a19210a192192141d8a98b98a9)) else (if Nat.ble j 82 then 0x9218958a95e191d6ed3d10f927541d9218958a95e191d61d61d7497295093e18958956ed52d5118958958955f57755f9 else (if Nat.ble j 83 then 0x92192141d6996998b98a98a96cd12991d12991d4b591d3e53e523d23d14d14d10510523923988d88d6ed3d10f927541d else 0x2750f99210a19210a192192141d6996998b98a98a96cd12991d12991d4b591d1591591592752752750f99210a19210a1))) else (if Nat.ble j 87 then (if Nat.ble j 85 then 0x84d8ed84d7693550e90e93557752895715711410f50c98e10e928914128928928928928928988d88d159159159275275 else (if Nat.ble j 86 then 0x91d91d12991d91d4b591d0fd4fd92183191d0fd4fd92183191d4517556f14216096c578578569184d84d6f16c569184d else 0x4fd3f94fd4fd4fd4fd4fd4fd3f94fd9219210a10a19219210a19219219212a155155154d5498318318317f191d91d129)) else (if Nat.ble j 88 then 0x9219219212a155155154d5498318318317f191d91d12991d91d12991d91d4b591d0fd0750fd0fd0fd0fd0fd0fd0750fd else (if Nat.ble j 89 then 0x2401c01400c0040fd0750fd0fd0fd0fd0fd0fd0750fd4fd3f94fd4fd4fd4fd4fd4fd3f94fd9219210a10a19219210a1 else 0xb40ac0a409c09408c08407c07406c06405c05404c04403c03402c)))))))) >>> (12*(i &&& 31))) &&& 0xfff
def ostock (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 2 then (if Nat.ble j 0 then 0x2ac52ca01342524788a1081fa3c4728db19e30c5b8ad14225c4587e0e61a42f0540920fc1a02a03e05405000 else (if Nat.ble j 1 then 0x560a914ca8e5049d93525e4a89291fa354568850b20c4027dcf61e13ac730e09b7358684cb18c3025dcb6161 else 0x7fafc9f3bdd7a6f21dfbb5756e85ccb9070cdedb8b666b6d41a2b3b660c9d8eb13610bf5792e75b8b45632bb)) else (if Nat.ble j 3 then 0xa8d4f699d2aa4145a865029f33be72cdb9a33225ecb395127a49c898ff1d23545f8ab12a1fc3485307a09c08 else (if Nat.ble j 4 then 0xcf59c333e5dca992b20e37c5d8930de11c117fafa5eabc175ee6dc4b756cad4d9fb2b62ec0d77add592ad550 else 0x684)))) >>> (11*(i &&& 31))) &&& 0x7ff
def ogroup (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 2 then (if Nat.ble j 0 then 0x2e170b652291389a4522110783b1b0d84c250e870380c058281208038180a04018080200 else (if Nat.ble j 1 then 0x51a6532994ca6532914823d1c8b452210c8640200fa7a3a1d0da6d369b4ca643017cbe5c else 0x6b34d9ece66b3194c863b0d86c360afd7ebc5cad960b053a9d4ea753a9d4ea753a9948a4)) else (if Nat.ble j 3 then 0x7d3e5f0f77b3cde2f1783bddcec763add4e97439dcce572389c4e070381badd6d369b2d6 else (if Nat.ble j 4 then 0x8fc7a3b1c8dc6a33188bc5a2b1489c4a23108843e1d0d8642e1507823fdfeff7f3f5f8fa else 0x120)))) >>> (9*(i &&& 31))) &&& 0x1ff
def opoint (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 2 then (if Nat.ble j 0 then 0x2a0540a814c298530a614c298530a614c28a514a294528a514a294528a4a0840ec1962c0488760ac0ec0d800 else (if Nat.ble j 1 then 0x3606a4d49a93526a4d49a9352630b11602c0580af15e2b8570ae15c2b4568a91522a4548a91522a4548a9150 else 0x41c83506a0d3e0714e21c33866f4de9bd37a6ecdd9bb3766ecdc9b93626c4d89b13626c4d89b13626c4d81b0)) else (if Nat.ble j 3 then 0x75ee49b4b4e64ac9191b2360eb85702df5beb0d51a884ba9010aa1542a84d09a114228450821041e83d07a0e else (if Nat.ble j 4 then 0xc6583efcdd3b7564ebbd4fa69432794ca95f21a42c849091aa20c297feff9febfc7f6fd9fb3f67b2ec5d83af else 0x652)))) >>> (11*(i &&& 31))) &&& 0x7ff
def oterm (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 2 then (if Nat.ble j 0 then 0x1d21d21d11b81b81b81b81b81b81b81b81b81af1af1af1af1af1af1af1af1af19816314210b0ee0bd0a306a04d01d000 else (if Nat.ble j 1 then 0x3062eb2eb2eb2eb2eb2eb2eb2eb2d421621120e20b2042041f91f91f41ef1e41e41d71d71d71d71d71d71d71d71d71d2 else 0x4184134134133fc35c35534e34b34234234233f33833833332e32931e31e30b30b30b30b30b30b30b30b30b30a307307)) else (if Nat.ble j 3 then 0x72c71d6cf6c066e6696666666575ff5fc5f95f95ea5bb5a14e94d243c43943642f42f42842842842342341e41e41d418 else (if Nat.ble j 4 then 0xb3babcaa7a42a319d69c79749659219118c78b786085d85a85a8498017ef7a57a279f79a79578b78b78b77d73272f72c else 0xb52)))) >>> (12*(i &&& 31))) &&& 0xfff
def zcert (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 1 then (if Nat.ble j 0 then 0x43c527b0b81440600005001eb010002dc4e00c000080013401000000000000000000000000000000 else 0x85cc37ac0e035eb7ac0c000000021690a2b6840b7c50f7c1ef7b8525000a0244e0200001c00135ed) else (if Nat.ble j 2 then 0x7ae1901800000008f24490e181490f8b1ae039f77d9f57d0525204d43c120444e0400f135a96a018 else (if Nat.ble j 3 then 0x580000000001c97fc18000008f63002c00000000000000246915b9055b8050137e5eb7e0196d5b4 else 0x8da350500000000002338fa058121d43c52000008ca1c)))) >>> (10*(i &&& 31))) &&& 0x3ff
def indices (o: Nat → Nat) (i: Nat):= let a:= o i; List.range' a (o (i+1)-a)
def packet (i: Nat): Packet:= ⟨(indices ostock i).map (fun j => wordOf (zstock j)),(indices ogroup i).map zgroup,
  (indices opoint i).map (fun j => let v:= zpoint j; (v &&& 63,v >>> 6)),
  (indices oterm i).map (fun j => let v:= zterm j; ⟨v &&& 32767,wordOf (v >>> 15),zunary j,ztwice j⟩),zcert i⟩
def oPF (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 2 then (if Nat.ble j 0 then 0x850a14284f9eb568d162b56acd9a2444881000000000000000000000 else (if Nat.ble j 1 then 0xb366cd9b366cd1a142850a142850a142850a142850a142447870a142 else 0xbd7ad59b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9)) else (if Nat.ble j 3 then 0xbd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5e else (if Nat.ble j 4 then 0xbd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5e else 0x5e)))) >>> (7*(i &&& 31))) &&& 0x7f
def oPT (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 0 then 0x35cd3330c8304b12a8a32709523887200791b4691885e15c53130481043d0d8320ac270801c05400 else (if Nat.ble j 1 then 0x66d9862d88615825fd7c5e5765cd5e55d50525424ed344b526465154390a40cff3e0f43b4e9388de else 0x2428fe3c8e6368aa238721583a07801f97c9e5789df771d9759d3741cd6f1b96d9b36c1a46859e))) >>> (10*(i &&& 31))) &&& 0x3ff
def oPQ (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 0 then 0x2d968b2582b90882401f8f87a3c1d8e842201007c3e1e0f0743a1c0e06c361a0d0643200 else (if Nat.ble j 1 then 0x5b2d542a05027d3e9e4f2753a8642a11068240a00fe7e33998ca6431988c2602f978ba5c else 0x48e45219047e15098441e0d058240e04ec75ba9d2e873b99cae468b419ece66ae570b7))) >>> (9*(i &&& 31))) &&& 0x1ff
def gPF (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 0 then 0x320588b01522a0ffd502904c0940d01902c0541ffd42a8148a904c298128a50342680c89902c2580a89507ff else (if Nat.ble j 1 then 0x180281ffa8250090920182300508a07ff540a4130250340640b01507fea8950292520989302524a0688d0192 else 0xa0120180281ffaa0520981281a0320580a83ff28450091120184300510a07fe500900c0140ffca0120))) >>> (11*(i &&& 31))) &&& 0x7ff
def gPT (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 8 then (if Nat.ble j 3 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x6802004900803280200600028c02a08782808102205c00a0680200490080328020e70600e005007600887080846c80825800504d00424b0041368022348021d48400bf82009101006800804900403280202500101580080d0004060002020001 else 0x4901003280400600028c03408783008102405c01406802004901003280406802004901003280200600028c03208783008102205c01206802004901003280206802004900803280400600028c02c08782808102405c00c0680200490080328040) else (if Nat.ble j 2 then 0x3280200600028c05208785008104205c01206804004901003280206804004900803280400600028c04c08784808104405c00c06804004900803280406804004900803280200600028c04a08784808104205c00a0680400490080328020680200 else 0x8c81508881408201105c00506c8100490040328010e68300e00280d48200bf01009100806c80404900203280102500081580040d00020200016804004901003280400600028c05408785008104405c0140680400490100328040680400490100)) else (if Nat.ble j 5 then (if Nat.ble j 4 then 0x5c00606c82004900403280208c82508882408202105c00506c82004900403280108c81a08881808201205c00a06c81004900803280208c81908881808201105c00906c81004900803280108c81608881408201205c00606c8100490040328020 else 0xe002807700445800284b0021348011d48200be81009100807080404900203280102500081580040600020200018c82a08882808202205c00a06c82004900803280208c82908882808202105c00906c82004900803280108c8260888240820220) else (if Nat.ble j 6 then 0x3280100600028d01908981808301105c00907081004900803280107081004900403280200600028d01608981408301205c00607081004900403280207081004900403280100600028d01508981408301105c0050708100490040328010e60300 else (if Nat.ble j 7 then 0x600028d02608982408302205c00607082004900403280207082004900403280100600028d02508982408302105c00507082004900403280107081004900803280200600028d01a08981808301205c00a0708100490080328020708100490080 else 0x6800404d00203280102500081580040d00020200017082004900803280200600028d02a08982808302205c00a07082004900803280207082004900803280100600028d02908982808302105c0090708200490080328010708200490040328020)))) else (if Nat.ble j 13 then (if Nat.ble j 10 then (if Nat.ble j 9 then 0x8101205d00a06801004d00803280208c81908881808101105d00906801004d00803280108c81608881408101205d00606801004d00403280208c81508881408101105d00506801004d0040328010e68300e00280348011d48200bf0100910080 else 0x600020200018c82a08882808102205d00a06802004d00803280208c82908882808102105d00906802004d00803280108c82608882408102205d00606802004d00403280208c82508882408102105d00506802004d00403280108c81a0888180) else (if Nat.ble j 11 then 0x5c00406801005c00800600028c01806801005c00806801005c00400600028c01406801005c0040e70600e00500a981207600887080846c80825d00425c8041368022348021d48400bf82009101006800805c00403280202500101580080d0004 else (if Nat.ble j 12 then 0x6801005d00208c80c06800805d00408c80a06800805d0020e68300e00280348011d48200bf01009100806800405d00203280102500081580040d00020200016802005c00800600028c02806802005c00806802005c00400600028c0240680200 else 0x2500081580040600020200018c81406c81005c00408c81206c81005c00208c80c06c80805c00408c80a06c80805c0020e68300e00280d48200bf01009100806c80405c00203280102500081580040d00020200018c81406801005d00408c8120))) else (if Nat.ble j 15 then (if Nat.ble j 14 then 0x5c00407081005c00200600028d01207081005c00207080805c00400600028d00c07080805c00407080805c00200600028d00a07080805c0020e60300e00280a980907700445c8021368012348011d48200be81009100807080405c0020328010 else 0x8c81608781408201205d00606801004900403680208c81508781408201105d0050680100490040368010e68300e002804b0021d48200bf01009100806800404900203680102500081580040d00020200017081005c00400600028d0140708100) else (if Nat.ble j 16 then 0x5d00906802004900803680108c82608782408202205d00606802004900403680208c82508782408202105d00506802004900403680108c81a08781808201205d00a06801004900803680208c81908781808201105d0090680100490080368010 else (if Nat.ble j 17 then 0x5d00408c81206801005d00208c80c06800805d00408c80a06800805d0020e68300e00280d48200bf01009100806800405d00203680102500081580040d00020200018c82a08782808202205d00a06802004900803680208c8290878280820210 else 0x8c8140680100)))))) >>> (24*(i &&& 31))) &&& 0xffffff
def gPC (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 8 then (if Nat.ble j 3 then (if Nat.ble j 1 then 0x0 else (if Nat.ble j 2 then 0x0 else 0x100000000000000000000000000000000000000000000000)) else (if Nat.ble j 5 then (if Nat.ble j 4 then 0x100000000004000000000100000000004000000000 else 0x4000000000100000000004000) else (if Nat.ble j 6 then 0x200000000000000008000000000000000200000000000 else (if Nat.ble j 7 then 0x8000000000000000200000000000000008000000000000 else 0x8000000000000000200000000000000)))) else (if Nat.ble j 13 then (if Nat.ble j 10 then (if Nat.ble j 9 then 0xc00000000030000000000c000000000000000000 else 0x30000000000c00000000030000000000c000000000300) else (if Nat.ble j 11 then 0x400000000400000000000000000000000000000000 else (if Nat.ble j 12 then 0x500014000000000000000000000000000400000000400 else 0x600018000600018000000000000000000000500014))) else (if Nat.ble j 15 then (if Nat.ble j 14 then 0x700000000700000000700000000000000000000000 else 0x800000000020000000000000000000000000000000000700) else (if Nat.ble j 16 then 0x800000000020000000000800000000020000000000 else (if Nat.ble j 17 then 0x24000900024000000000000000000000800000000020000 else 0x900)))))) >>> (6*(i &&& 31))) &&& 0x3f
def gPQ (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 4 then (if Nat.ble j 1 then (if Nat.ble j 0 then 0x92243244864890c9121922432448648908051600ca60193400060040f0109200660020b00658010860004801c10085b010aa0213c014200860003a600734000c00002010bc00880042f8065a else 0xac22958452b08a56114ac2295845001c6801d30039a02178032c008430038400608020b0040f003b40194c0326800180002400e08042780004010b60215401c48038c010be02180000f49121) else (if Nat.ble j 2 then 0xac22924486b08a49121ac22924486b08a49121ac2280063001068084900ca60145801448020c000300083c00e980202010b60217800090021a010ac01960042f800420044002112b08a56114 else (if Nat.ble j 3 then 0x8820310404042d8021a0042600834032c004160081e00e3004218020200ca600e680009000180070402154032e0084f00c920218001c68085e000bf24486b08a49121ac22924486b08a49121 else 0x922432448648908065300c9a0140801c10001e0082c000100427800180109200808042d808550081e02180010d001920031801960042f80844004400000a2080c410188203104062080c4101))) else (if Nat.ble j 6 then (if Nat.ble j 5 then 0x109e0060800020085c010ac02180000fc410088201104022080000020042600834032980416000180103c01010039a000300004800048038d0109e02170042b00004010c000e08000fc9121 else 0x5120063004218021a0003000834042a80849010b800010032c001930040402180000fc4100882011040220800000200326006340421806530082c0103c00c48039a000240006002898000c) else (if Nat.ble j 7 then 0x41800808020b0040f000120196801c600653000300193400090084f000080215801c10085c010c001960042f8001e92243104024890c410092243104024890c41000041e0217c032980502 else (if Nat.ble j 8 then 0x882000000801098020d00ca601934000c004160000800e3400048085b000240213c01010000d0043402154032e0040f010c00007e2080441008820110402208044100882011040000ec00212 else 0x110402208044100))))) >>> (19*(i &&& 31))) &&& 0x7ffff
def zz229 (i: Nat): zz44:= ⟨gPF i,(indices oPQ i).map (fun j => let v:= gPQ j; ⟨v &&& 63,(v >>> 6) &&& 63,(v >>> 12) &&& 63,v >>> 18⟩),
  (indices oPT i).map (fun j => let v:= gPT j; ⟨v &&& 32767,wordOf (v >>> 15),gPC j⟩)⟩
def pfs (i: Nat):= (indices oPF i).map zz229

def grp0 (i: Nat): Nat:= let j:= i >>> 5; ((0x2e374888c97284070b) >>> (7*(i &&& 31))) &&& 0x7f
def base0: Nat → Option (Past boardM boardT):= fun _ => none
def run0 (k id: Nat):= zz101 boardM boardT zz64 (zz31 (id >>> 2)) base0 k id
theorem run0ok: CValid boardM boardT run0:= fun k id ws h => zz63 _ _ _ _ _ (shelfOK (id >>> 2)) k id ws h
def f0 (i: Nat):= blend (packet (grp0 i)) (pfs (grp0 i)) boardM boardT 0 zz64 (zz31 (packet (grp0 i)).cert) run0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b0: (((List.range 10).drop 0).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b1: (((List.range 10).drop 1).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b2: (((List.range 10).drop 2).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b3: (((List.range 10).drop 3).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b4: (((List.range 10).drop 4).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b5: (((List.range 10).drop 5).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b6: (((List.range 10).drop 6).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b7: (((List.range 10).drop 7).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b8: (((List.range 10).drop 8).take 1).all f0 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a0b9: ((List.range 10).drop 9).all f0 = true:= by decide +kernel
theorem all0: (List.range 10).all f0 = true:= (zz159 (List.range 10) f0 1 a0b0 (zz0 (List.range 10) f0 1 1 a0b1 (zz0 (List.range 10) f0 2 1 a0b2 (zz0 (List.range 10) f0 3 1 a0b3 (zz0 (List.range 10) f0 4 1 a0b4 (zz0 (List.range 10) f0 5 1 a0b5 (zz0 (List.range 10) f0 6 1 a0b6 (zz0 (List.range 10) f0 7 1 a0b7 (zz0 (List.range 10) f0 8 1 a0b8 a0b9)))))))))
theorem bandNo0 (i: Nat) (hi: i < 10): ¬Weave boardM boardT 0 ((packet (grp0 i)).ws: Multiset Nat):= blendNo _ _ _ _ _ _ _ _ (shelfOK _) run0ok (List.all_eq_true.mp all0 i (List.mem_range.mpr hi))

def grp1 (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 0 then 0x46454443403d3c3b3a3938302e2a2827262523211f1e1b1a18161512110f0d0c else 0x8f85847f787369676664625f5d5554514c4a494847)) >>> (8*(i &&& 31))) &&& 0xff
def base1: Nat → Option (Past boardM boardT):= fun i => if h: i < 10 then some ⟨0,(packet (grp0 i)).ws,bandNo0 i h⟩ else none
def run1 (k id: Nat):= zz101 boardM boardT zz64 (zz31 (id >>> 2)) base1 k id
theorem run1ok: CValid boardM boardT run1:= fun k id ws h => zz63 _ _ _ _ _ (shelfOK (id >>> 2)) k id ws h
def f1 (i: Nat):= blend (packet (grp1 i)) (pfs (grp1 i)) boardM boardT 1 zz64 (zz31 (packet (grp1 i)).cert) run1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b0: (((List.range 53).drop 0).take 1).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b1: (((List.range 53).drop 1).take 1).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b2: (((List.range 53).drop 2).take 1).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b3: (((List.range 53).drop 3).take 1).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b4: (((List.range 53).drop 4).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b10: (((List.range 53).drop 10).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b16: (((List.range 53).drop 16).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b22: (((List.range 53).drop 22).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b28: (((List.range 53).drop 28).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b34: (((List.range 53).drop 34).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b40: (((List.range 53).drop 40).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b46: (((List.range 53).drop 46).take 6).all f1 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a1b52: ((List.range 53).drop 52).all f1 = true:= by decide +kernel
theorem all1: (List.range 53).all f1 = true:= (zz159 (List.range 53) f1 1 a1b0 (zz0 (List.range 53) f1 1 1 a1b1 (zz0 (List.range 53) f1 2 1 a1b2 (zz0 (List.range 53) f1 3 1 a1b3 (zz0 (List.range 53) f1 4 6 a1b4 (zz0 (List.range 53) f1 10 6 a1b10 (zz0 (List.range 53) f1 16 6 a1b16 (zz0 (List.range 53) f1 22 6 a1b22 (zz0 (List.range 53) f1 28 6 a1b28 (zz0 (List.range 53) f1 34 6 a1b34 (zz0 (List.range 53) f1 40 6 a1b40 (zz0 (List.range 53) f1 46 6 a1b46 a1b52))))))))))))
theorem bandNo1 (i: Nat) (hi: i < 53): ¬Weave boardM boardT 1 ((packet (grp1 i)).ws: Multiset Nat):= blendNo _ _ _ _ _ _ _ _ (shelfOK _) run1ok (List.all_eq_true.mp all1 i (List.mem_range.mpr hi))

def grp2 (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 0 then 0x6361605e595857565352504f4e4d4b42413f3e343332312f2d2c2b29201d1c13 else 0x91908a8988878681807a7975746c6b6a6865)) >>> (8*(i &&& 31))) &&& 0xff
def base2: Nat → Option (Past boardM boardT):= fun i => if h: i < 53 then some ⟨1,(packet (grp1 i)).ws,bandNo1 i h⟩ else none
def run2 (k id: Nat):= zz101 boardM boardT zz64 (zz31 (id >>> 2)) base2 k id
theorem run2ok: CValid boardM boardT run2:= fun k id ws h => zz63 _ _ _ _ _ (shelfOK (id >>> 2)) k id ws h
def f2 (i: Nat):= blend (packet (grp2 i)) (pfs (grp2 i)) boardM boardT 2 zz64 (zz31 (packet (grp2 i)).cert) run2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b0: (((List.range 50).drop 0).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b4: (((List.range 50).drop 4).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b8: (((List.range 50).drop 8).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b12: (((List.range 50).drop 12).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b16: (((List.range 50).drop 16).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b20: (((List.range 50).drop 20).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b24: (((List.range 50).drop 24).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b28: (((List.range 50).drop 28).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b32: (((List.range 50).drop 32).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b36: (((List.range 50).drop 36).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b40: (((List.range 50).drop 40).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b44: (((List.range 50).drop 44).take 4).all f2 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a2b48: ((List.range 50).drop 48).all f2 = true:= by decide +kernel
theorem all2: (List.range 50).all f2 = true:= (zz159 (List.range 50) f2 4 a2b0 (zz0 (List.range 50) f2 4 4 a2b4 (zz0 (List.range 50) f2 8 4 a2b8 (zz0 (List.range 50) f2 12 4 a2b12 (zz0 (List.range 50) f2 16 4 a2b16 (zz0 (List.range 50) f2 20 4 a2b20 (zz0 (List.range 50) f2 24 4 a2b24 (zz0 (List.range 50) f2 28 4 a2b28 (zz0 (List.range 50) f2 32 4 a2b32 (zz0 (List.range 50) f2 36 4 a2b36 (zz0 (List.range 50) f2 40 4 a2b40 (zz0 (List.range 50) f2 44 4 a2b44 a2b48))))))))))))
theorem bandNo2 (i: Nat) (hi: i < 50): ¬Weave boardM boardT 2 ((packet (grp2 i)).ws: Multiset Nat):= blendNo _ _ _ _ _ _ _ _ (shelfOK _) run2ok (List.all_eq_true.mp all2 i (List.mem_range.mpr hi))

def grp3 (i: Nat): Nat:= let j:= i >>> 5; (((if Nat.ble j 0 then 0x8d8c8b83827e7d7c7b77767271706f6e6d5b5a36350a09080706050403020100 else 0x9e9d9c9b9a99989796959493928e)) >>> (8*(i &&& 31))) &&& 0xff
def base3: Nat → Option (Past boardM boardT):= fun i => if h: i < 50 then some ⟨2,(packet (grp2 i)).ws,bandNo2 i h⟩ else none
def run3 (k id: Nat):= zz101 boardM boardT zz64 (zz31 (id >>> 2)) base3 k id
theorem run3ok: CValid boardM boardT run3:= fun k id ws h => zz63 _ _ _ _ _ (shelfOK (id >>> 2)) k id ws h
def f3 (i: Nat):= blend (packet (grp3 i)) (pfs (grp3 i)) boardM boardT 3 zz64 (zz31 (packet (grp3 i)).cert) run3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b0: (((List.range 46).drop 0).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b1: (((List.range 46).drop 1).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b2: (((List.range 46).drop 2).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b3: (((List.range 46).drop 3).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b4: (((List.range 46).drop 4).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b5: (((List.range 46).drop 5).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b6: (((List.range 46).drop 6).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b7: (((List.range 46).drop 7).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b8: (((List.range 46).drop 8).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b9: (((List.range 46).drop 9).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b10: (((List.range 46).drop 10).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b11: (((List.range 46).drop 11).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b12: (((List.range 46).drop 12).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b13: (((List.range 46).drop 13).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b14: (((List.range 46).drop 14).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b15: (((List.range 46).drop 15).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b16: (((List.range 46).drop 16).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b17: (((List.range 46).drop 17).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b18: (((List.range 46).drop 18).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b19: (((List.range 46).drop 19).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b20: (((List.range 46).drop 20).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b21: (((List.range 46).drop 21).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b22: (((List.range 46).drop 22).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b23: (((List.range 46).drop 23).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b24: (((List.range 46).drop 24).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b25: (((List.range 46).drop 25).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b26: (((List.range 46).drop 26).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b27: (((List.range 46).drop 27).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b28: (((List.range 46).drop 28).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b29: (((List.range 46).drop 29).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b30: (((List.range 46).drop 30).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b31: (((List.range 46).drop 31).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b32: (((List.range 46).drop 32).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b33: (((List.range 46).drop 33).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b34: (((List.range 46).drop 34).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b35: (((List.range 46).drop 35).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b36: (((List.range 46).drop 36).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b37: (((List.range 46).drop 37).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b38: (((List.range 46).drop 38).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b39: (((List.range 46).drop 39).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b40: (((List.range 46).drop 40).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b41: (((List.range 46).drop 41).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b42: (((List.range 46).drop 42).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b43: (((List.range 46).drop 43).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b44: (((List.range 46).drop 44).take 1).all f3 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a3b45: ((List.range 46).drop 45).all f3 = true:= by decide +kernel
theorem all3: (List.range 46).all f3 = true:= (zz159 (List.range 46) f3 1 a3b0 (zz0 (List.range 46) f3 1 1 a3b1 (zz0 (List.range 46) f3 2 1 a3b2 (zz0 (List.range 46) f3 3 1 a3b3 (zz0 (List.range 46) f3 4 1 a3b4 (zz0 (List.range 46) f3 5 1 a3b5 (zz0 (List.range 46) f3 6 1 a3b6 (zz0 (List.range 46) f3 7 1 a3b7 (zz0 (List.range 46) f3 8 1 a3b8 (zz0 (List.range 46) f3 9 1 a3b9 (zz0 (List.range 46) f3 10 1 a3b10 (zz0 (List.range 46) f3 11 1 a3b11 (zz0 (List.range 46) f3 12 1 a3b12 (zz0 (List.range 46) f3 13 1 a3b13 (zz0 (List.range 46) f3 14 1 a3b14 (zz0 (List.range 46) f3 15 1 a3b15 (zz0 (List.range 46) f3 16 1 a3b16 (zz0 (List.range 46) f3 17 1 a3b17 (zz0 (List.range 46) f3 18 1 a3b18 (zz0 (List.range 46) f3 19 1 a3b19 (zz0 (List.range 46) f3 20 1 a3b20 (zz0 (List.range 46) f3 21 1 a3b21 (zz0 (List.range 46) f3 22 1 a3b22 (zz0 (List.range 46) f3 23 1 a3b23 (zz0 (List.range 46) f3 24 1 a3b24 (zz0 (List.range 46) f3 25 1 a3b25 (zz0 (List.range 46) f3 26 1 a3b26 (zz0 (List.range 46) f3 27 1 a3b27 (zz0 (List.range 46) f3 28 1 a3b28 (zz0 (List.range 46) f3 29 1 a3b29 (zz0 (List.range 46) f3 30 1 a3b30 (zz0 (List.range 46) f3 31 1 a3b31 (zz0 (List.range 46) f3 32 1 a3b32 (zz0 (List.range 46) f3 33 1 a3b33 (zz0 (List.range 46) f3 34 1 a3b34 (zz0 (List.range 46) f3 35 1 a3b35 (zz0 (List.range 46) f3 36 1 a3b36 (zz0 (List.range 46) f3 37 1 a3b37 (zz0 (List.range 46) f3 38 1 a3b38 (zz0 (List.range 46) f3 39 1 a3b39 (zz0 (List.range 46) f3 40 1 a3b40 (zz0 (List.range 46) f3 41 1 a3b41 (zz0 (List.range 46) f3 42 1 a3b42 (zz0 (List.range 46) f3 43 1 a3b43 (zz0 (List.range 46) f3 44 1 a3b44 a3b45)))))))))))))))))))))))))))))))))))))))))))))
theorem bandNo3 (i: Nat) (hi: i < 46): ¬Weave boardM boardT 3 ((packet (grp3 i)).ws: Multiset Nat):= blendNo _ _ _ _ _ _ _ _ (shelfOK _) run3ok (List.all_eq_true.mp all3 i (List.mem_range.mpr hi))

def grp4 (i: Nat): Nat:= let j:= i >>> 5; ((0x9f) >>> (8*(i &&& 31))) &&& 0xff
def base4: Nat → Option (Past boardM boardT):= fun i => if h: i < 46 then some ⟨3,(packet (grp3 i)).ws,bandNo3 i h⟩ else none
def run4 (k id: Nat):= zz101 boardM boardT zz64 (zz31 (id >>> 2)) base4 k id
theorem run4ok: CValid boardM boardT run4:= fun k id ws h => zz63 _ _ _ _ _ (shelfOK (id >>> 2)) k id ws h
def f4 (i: Nat):= blend (packet (grp4 i)) (pfs (grp4 i)) boardM boardT 4 zz64 (zz31 (packet (grp4 i)).cert) run4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a4b0: ((List.range 1).drop 0).all f4 = true:= by decide +kernel
theorem all4: (List.range 1).all f4 = true:= by simpa using a4b0
theorem bandNo4 (i: Nat) (hi: i < 1): ¬Weave boardM boardT 4 ((packet (grp4 i)).ws: Multiset Nat):= blendNo _ _ _ _ _ _ _ _ (shelfOK _) run4ok (List.all_eq_true.mp all4 i (List.mem_range.mpr hi))

abbrev hardP:= params 2047 1023 13 [(1531,11),(1781,10),(1535,12),(2037,11),(1529,10),(1963,9),(1972,8),(1239,8),(1903,10),(1245,8)] [(1529,497,10),(1779,723,10),(1529,504,10),(1535,509,12),(2045,1005,12),(2047,1019,13)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem zz292: hardP.states.all (fun s => canon (s.ws.map W.tt) == (packet (grp4 0)).ws) = true:= by decide +kernel

theorem zz293 (s: St) (hs: s ∈ hardP.states) (h: zz74 hardP 13 s): False:= by
  obtain ⟨zs,hl,hn,_,_,hp⟩:= h
  have eq:= beq_iff_eq.mp (List.all_eq_true.mp zz292 s hs)
  have len: (s.ws.map W.tt).length = 10:= by
    have e:= congrArg Multiset.card (show (((canon (s.ws.map W.tt)): Ns): Multiset Nat) = ((packet (grp4 0)).ws: Multiset Nat) from congrArg (fun l: Ns => (l: Multiset Nat)) eq); rw [zz280] at e; have wlen: (packet (grp4 0)).ws.length = 10:= by decide +kernel
    simpa [wlen] using e
  have cn:= List.toFinset_card_of_nodup hn
  have path:= toWeave (zz27 hp) (k:=4) (by omega)
  rw [List.toFinset_val,List.dedup_eq_self.mpr hn] at path
  have no:= bandNo4 0 (by decide)
  rw [←eq,zz280] at no
  exact no path

theorem zz311 (l a: Ns) (x: Nat): x ∈ zz65 l a ↔ x ∈ a ∨ x ∈ l:= by
  induction l generalizing a with
  | nil => simp [zz65]
  | cons y ys ih =>
    unfold zz65; split
    · rename_i h; rw [ih]; have hy:= List.contains_iff_mem.mp h
      simp only [List.mem_cons]; constructor <;> rintro (ha|hb)
      · exact Or.inl ha
      · exact Or.inr (Or.inr hb)
      · exact Or.inl ha
      · rcases hb with rfl|hb; exact Or.inl hy; exact Or.inr hb
    · rw [ih]; simp only [List.mem_cons]; tauto

theorem zz265 (l a: Ns) (ha: a.Nodup): (zz65 l a).Nodup:= by
  induction l generalizing a with
  | nil => simpa [zz65] using ha
  | cons y ys ih => 
    unfold zz65; split
    · exact ih _ ha
    · rename_i h; exact ih _ (List.nodup_cons.mpr ⟨fun hm => h (List.contains_iff_mem.mpr hm),ha⟩)

def zz242 (M tg0 ngoal m60 gd0 bi0 K: Nat) (lns: NPs): Bool:=
  let ps0:= mkPairs M tg0 (List.range NM)
  Nat.beq (Nat.land M zz3) M && Nat.beq tg0 (Nat.land zz2 M) && !Nat.beq tg0 0 && !Nat.beq tg0 M &&
  Nat.beq ngoal (Nat.xor M tg0) && Nat.beq m60 (2 ^ ps0.length - 1) && Nat.beq gd0 (zz8 lns.length) &&
  Nat.beq bi0 (zz26 K lns) && Nat.ble K 30 &&
  lns.all (fun p => Nat.beq (Nat.land p.1 M) p.1 && !Nat.beq (Nat.land zz2 p.1) 0 &&
    !Nat.beq (Nat.land zz2 p.1) p.1 && Nat.ble 1 p.2 && Nat.ble p.2 31)

theorem zz212 {M t q m g bi k: Nat} {ls: NPs} (sk0: Ns)
    (ok: zz242 M t q m g bi k ls = true): zz95 sk0 M t q m g bi k ls (mkInpw sk0 M t ls) = true:= by
  let ps0:= mkPairs M t (List.range NM)
  let raw:= (sk0.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  let ws:= zz65 raw []
  have hs (x: Nat): x ∈ ws ↔ x ∈ raw:= by simp [ws,zz311]
  have ids: ((ws.map (mkW ps0 ls)).map W.tt) = ws:= by simp [mkW,List.map_map,Function.comp_def]
  change (((zz242 M t q m g bi k ls && decide (((ws.map (mkW ps0 ls)).map W.tt).Nodup)) &&
      (ws.map (mkW ps0 ls)).all (checkW M ps0 ls)) && sk0.all _) && (ws.map (mkW ps0 ls)).all _ = true
  rw [ok,ids]; simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨trivial,zz265 _ _ (by simp)⟩,?_⟩,?_⟩,?_⟩
  · intro w hw; obtain ⟨x,hx,rfl⟩:= List.mem_map.mp hw
    obtain ⟨hm,hf⟩:= List.mem_filter.mp ((hs _).mp hx)
    obtain ⟨a,ha,rfl⟩:= List.mem_map.mp hm
    simpa [checkW,mkW,land_eq,Nat.and_assoc] using hf
  · intro x hx
    change (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M || ((ws.map (mkW ps0 ls)).map W.tt).contains (Nat.land x M)) = true
    rw [ids]; simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem]
    by_cases hz: Nat.land x M = 0
    · exact Or.inl (Or.inl hz)
    by_cases hm: Nat.land x M = M
    · exact Or.inl (Or.inr hm)
    apply Or.inr; apply (hs _).mpr; apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    have e0: Nat.beq (Nat.land x M) 0 = false:= Bool.eq_false_iff.mpr (fun e => hz (Nat.beq_eq.mp e))
    have e1: Nat.beq (Nat.land x M) M = false:= Bool.eq_false_iff.mpr (fun e => hm (Nat.beq_eq.mp e))
    simp only [e0,e1,Bool.not_false,Bool.true_and]

  · intro w hw; obtain ⟨x,hx,rfl⟩:= List.mem_map.mp hw
    exact List.contains_iff_mem.mpr (List.mem_filter.mp ((hs x).mp hx)).1

structure Brick where
  r: Nat
  s: Nat
  k: Nat
  valid: B r s k

def asLane (d: Brick):= (d.r,d.k+1)
def asCut (d: Brick):= (d.r,d.s,d.k)
def zz219 (s: Nat) (d: Brick):=
  (avList (zz22 s) (box d.r)).all (avList (zz22 d.s) (box d.r)).contains

theorem zz237 {s: Nat} {d: Brick} (h: zz219 s d = true): zz46 (zz22 s) (box d.r) d.k:= by
  intro hb; apply d.valid; refine zz87 hb ?_
  rw [←zz118,←zz118]; intro x hx
  exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp h x (List.mem_toFinset.mp hx)))

def zz222 (r s k: Nat) (ls cs: List Brick):=
  let p:= params r s k (ls.map asLane) (cs.map asCut)
  ls.all (zz219 s) && zz242 p.m p.t p.q p.sp p.g p.bi p.k p.ls &&
    p.roots.all (zz227 p.m p.t p.q p.sp p.g p.bi p.k p.cs)

theorem zz298 {r s k: Nat} {ls cs: List Brick} (h: zz222 r s k ls cs = true): B r s k:= by
  let p:= params r s k (ls.map asLane) (cs.map asCut)
  obtain ⟨⟨hs,hi⟩,hr⟩:= Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  apply zz303 (sk0:=zz22 s) (M:=p.m) (tg0:=p.t) (ngoal:=p.q) (m60:=p.sp) (gd0:=p.g) (bi0:=p.bi) (K:=k) (lns:=p.ls) (iw0:=p.inputs) (cuts:=p.cs)
    (zz212 (zz22 s) hi) _ _ hr
  · intro l hl
    change l ∈ (ls.map asLane).map laneOf at hl
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hl
    obtain ⟨d,hd,rfl⟩:= List.mem_map.mp hq
    exact zz237 (List.all_eq_true.mp hs d hd)
  · intro l hl
    change l ∈ (cs.map asCut).map cutOf at hl
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hl
    obtain ⟨d,hd,rfl⟩:= List.mem_map.mp hq
    exact d.valid

def nodeB (r s k: Nat) (l c: List Brick) (h: zz222 r s k l c = true): Brick:= ⟨r,s,k,zz298 h⟩

def moveB (r s: Nat) (c: Ns) (d: Brick)
    (ok: let f:= zz156 (c.flatMap zz243);
      f (box r) = box d.r ∧ f (zz2 &&& box r) = zz2 &&& box d.r ∧
      zz191 (avList ((zz22 s).map f) (box d.r)) (avList (zz22 d.s) (box d.r)) = true): Brick:=
  ⟨r,s,d.k,zz224 c d.valid ok⟩

def n0:= nodeB 1185 129 3 [] [] (by decide +kernel)

def n1:= moveB 1121 65 [37] n0 (by decide +kernel)

def n2:= moveB 1200 144 [22,16,10,4] n0 (by decide +kernel)

def n3:= nodeB 1265 209 7 [n0,n1,n2] [] (by decide +kernel)

def n4:= moveB 753 209 [58] n3 (by decide +kernel)

def n5:= nodeB 674 514 3 [] [] (by decide +kernel)

def n6:= moveB 673 513 [1] n5 (by decide +kernel)

def n7:= moveB 1185 1025 [58,1] n5 (by decide +kernel)

def n8:= nodeB 1699 1539 7 [n5,n6,n7] [] (by decide +kernel)

def n9:= moveB 1635 1539 [37] n8 (by decide +kernel)

def n10:= nodeB 610 578 3 [] [] (by decide +kernel)

def n11:= moveB 609 577 [1] n10 (by decide +kernel)

def n12:= moveB 1121 1089 [58,1] n10 (by decide +kernel)

def n13:= nodeB 1635 1603 6 [n10,n11,n12] [n9] (by decide +kernel)

def n14:= moveB 1714 1682 [37,22,16,4] n13 (by decide +kernel)

def n15:= nodeB 1264 1232 4 [] [n2] (by decide +kernel)

def n16:= moveB 1185 1153 [58,37,1] n10 (by decide +kernel)

def n17:= nodeB 1265 1233 6 [n15,n16,n12] [n3] (by decide +kernel)

def n18:= moveB 753 721 [58] n17 (by decide +kernel)

def n19:= moveB 1699 1667 [37] n13 (by decide +kernel)

def n20:= nodeB 1779 1747 9 [n13,n14,n17,n18,n19] [n3,n4,n8,n9] (by decide +kernel)

def n21:= moveB 2289 209 [65] n3 (by decide +kernel)

def n22:= moveB 2209 129 [65] n0 (by decide +kernel)

def n23:= nodeB 2723 643 6 [n22] [] (by decide +kernel)

def n24:= moveB 2738 658 [22,16,4] n23 (by decide +kernel)

def n25:= moveB 2659 579 [37] n23 (by decide +kernel)

def n26:= moveB 2224 144 [65,22,16,10,4] n0 (by decide +kernel)

set_option maxRecDepth 100000 in
def n27:= nodeB 2803 723 10 [n21,n23,n24,n25,n26] [] (by decide +kernel)

def n28:= nodeB 3827 3795 10 [] [n20,n27] (by decide +kernel)

def n29:= moveB 802 514 [44] n5 (by decide +kernel)

def n30:= nodeB 865 577 4 [] [] (by decide +kernel)

def n31:= nodeB 867 579 6 [n29,n30] [] (by decide +kernel)

def n32:= moveB 1377 1089 [58] n30 (by decide +kernel)

def n33:= nodeB 1891 1603 8 [n31,n32,n29,n30] [] (by decide +kernel)

set_option maxRecDepth 100000 in
def n34:= nodeB 4083 4051 11 [] [n28,n33] (by decide +kernel)

def n35:= moveB 1460 1316 [46,38,29,8,2] n3 (by decide +kernel)

def n36:= moveB 404 132 [51,44,29,8] n5 (by decide +kernel)

def n37:= moveB 944 672 [45,39,29,23,17,11,5] n30 (by decide +kernel)

def n38:= moveB 820 548 [65,58,52,47,41,29,22,15,9,3,72] n30 (by decide +kernel)

def n39:= nodeB 948 676 7 [n36,n37,n38] [] (by decide +kernel)

def n40:= moveB 948 420 [51,17] n39 (by decide +kernel)

def n41:= moveB 1716 1700 [51,46,39,29,17,11,5] n17 (by decide +kernel)

def n42:= moveB 1460 1444 [46,38,29,8,2] n17 (by decide +kernel)

def n43:= moveB 916 900 [58,51,44,39,29,23,15] n15 (by decide +kernel)

def n44:= moveB 1200 1184 [58,46,40,29,23,17,11] n10 (by decide +kernel)

def n45:= moveB 1172 1156 [58,46,40,29,8] n10 (by decide +kernel)

def n46:= nodeB 1972 1956 8 [n41,n42,n43,n44,n45] [n35,n39,n40] (by decide +kernel)

def n47:= moveB 468 452 [58,51,44,29,23,15] n15 (by decide +kernel)

def n48:= moveB 1236 1220 [46,29,23,15] n15 (by decide +kernel)

def n49:= moveB 1264 1248 [46,29] n15 (by decide +kernel)

def n50:= nodeB 1524 1508 7 [n47,n48,n49] [n42] (by decide +kernel)

def n51:= moveB 1780 1764 [51,17] n50 (by decide +kernel)

def n52:= moveB 752 736 [58,45,29] n15 (by decide +kernel)

def n53:= nodeB 1908 1892 5 [] [] (by decide +kernel)

def n54:= nodeB 2036 2020 9 [n50,n48,n47,n49,n51,n52,n53] [n46] (by decide +kernel)

def n55:= moveB 1237 209 [23,15] n3 (by decide +kernel)

def n56:= moveB 469 209 [58,51,23,15] n3 (by decide +kernel)

def n57:= moveB 469 465 [58,51,23,15] n17 (by decide +kernel)

def n58:= moveB 1237 1233 [23,15] n17 (by decide +kernel)

def n59:= moveB 1172 1168 [58,37,29,16,10] n10 (by decide +kernel)

def n60:= moveB 389 385 [51,37,29,22,15,1] n10 (by decide +kernel)

def n61:= moveB 1093 1089 [58,29,22,15,1] n10 (by decide +kernel)

def n62:= nodeB 1525 1521 9 [n57,n58,n59,n60,n61] [n55,n56] (by decide +kernel)

def n63:= moveB 869 353 [51,44,37,29,22,17,9,1] n39 (by decide +kernel)

def n64:= nodeB 2037 2033 10 [] [n62,n63] (by decide +kernel)

def n65:= moveB 1893 1892 [37,22,9,1] n46 (by decide +kernel)

def n66:= moveB 1445 1316 [46,38,29,22,15,2] n3 (by decide +kernel)

def n67:= nodeB 2037 2036 10 [] [n65,n66] (by decide +kernel)

def n68:= moveB 2557 509 [65,53,46,40,22,17,9,1,72] n64 (by decide +kernel)

def n69:= nodeB 2344 296 3 [] [] (by decide +kernel)

def n70:= nodeB 2147 97 3 [] [] (by decide +kernel)

def n71:= nodeB 2411 361 7 [n69,n70] [] (by decide +kernel)

def n72:= nodeB 2407 357 6 [] [] (by decide +kernel)

def n73:= moveB 2117 69 [44,37,29,16,9,1] n69 (by decide +kernel)

def n74:= nodeB 2414 364 6 [] [] (by decide +kernel)

def n75:= nodeB 2383 333 6 [] [] (by decide +kernel)

set_option maxRecDepth 100000 in
def n76:= nodeB 2415 365 9 [n71,n72,n73,n74,n75,n69,n70] [] (by decide +kernel)

set_option maxRecDepth 100000 in
def n77:= nodeB 2559 511 11 [] [n68,n76] (by decide +kernel)

def n78:= moveB 473 209 [58,51,23] n3 (by decide +kernel)

def n79:= moveB 937 801 [44,22,8,1] n39 (by decide +kernel)

def n80:= moveB 873 801 [44,37,22,8,1] n39 (by decide +kernel)

def n81:= moveB 873 353 [51,44,37,22,17,8,1] n39 (by decide +kernel)

def n82:= moveB 985 977 [58,51,44,39,29,23,8,1] n50 (by decide +kernel)

def n83:= moveB 473 465 [58,51,23] n17 (by decide +kernel)

def n84:= nodeB 505 497 7 [] [n83] (by decide +kernel)

def n85:= moveB 872 864 [58,51,45,29,22] n15 (by decide +kernel)

def n86:= moveB 329 321 [51,29,22,1] n10 (by decide +kernel)

def n87:= moveB 408 400 [51,37,29,22,16,10] n10 (by decide +kernel)

def n88:= nodeB 425 417 4 [] [] (by decide +kernel)

def n89:= nodeB 1017 1009 9 [n82,n84,n85,n86,n87,n88] [n78,n79,n80,n81] (by decide +kernel)

def n90:= moveB 1385 353 [58,52,44,37,22,17,8,1] n39 (by decide +kernel)

set_option maxRecDepth 100000 in
def n91:= nodeB 2043 2035 11 [] [n89,n90] (by decide +kernel)

def n92:= moveB 871 359 [65,51,47,39,29,23,16,10,1,72] n46 (by decide +kernel)

def n93:= moveB 1381 1316 [52,46,38,29,22,15,2] n3 (by decide +kernel)

def n94:= moveB 869 773 [51,45,37,29,22,15,9,1] n39 (by decide +kernel)

def n95:= moveB 869 801 [44,37,22,15,9,1] n39 (by decide +kernel)

def n96:= moveB 1121 1057 [65,52,44,37,23,15,8,1] n69 (by decide +kernel)

def n97:= moveB 613 549 [65,53,47,38,29,23,16,8,1,72] n15 (by decide +kernel)

def n98:= moveB 1093 1029 [65,52,44,37,29,22,16,9,1] n69 (by decide +kernel)

def n99:= nodeB 1637 1573 6 [n96,n97,n98] [] (by decide +kernel)

def n100:= moveB 1381 1317 [51,17] n99 (by decide +kernel)

def n101:= moveB 837 773 [44,37,29,22,16,2,72] n88 (by decide +kernel)

def n102:= moveB 865 801 [65,59,53,47,37,29,16,3,72] n88 (by decide +kernel)

def n103:= nodeB 1893 1829 8 [n99,n100,n101,n98,n102,n96] [n93,n94,n95] (by decide +kernel)

def n104:= moveB 609 545 [65,58,51,44,37,23,15,8,1] n69 (by decide +kernel)

def n105:= moveB 610 546 [65,58,51,44,37,23,15,8] n69 (by decide +kernel)

def n106:= nodeB 1635 1571 6 [n96,n104,n105] [n9] (by decide +kernel)

def n107:= nodeB 1095 1031 3 [] [] (by decide +kernel)

def n108:= moveB 327 263 [58,51] n107 (by decide +kernel)

def n109:= nodeB 1383 1319 7 [n107,n96,n108] [n100] (by decide +kernel)

def n110:= nodeB 867 803 5 [] [n102,n105] (by decide +kernel)

def n111:= moveB 325 261 [65,58,45,37,29,22,16,9,1] n69 (by decide +kernel)

def n112:= moveB 614 550 [65,47,38,29,23,16,8,1,72] n15 (by decide +kernel)

def n113:= nodeB 1895 1831 9 [n106,n109,n110,n111,n112] [n103] (by decide +kernel)

def n114:= moveB 1959 1831 [37] n113 (by decide +kernel)

def n115:= moveB 1834 1546 [44,15,3] n8 (by decide +kernel)

def n116:= moveB 873 616 [37,22,15,8,1] n39 (by decide +kernel)

def n117:= nodeB 1322 1058 4 [] [] (by decide +kernel)

def n118:= moveB 808 544 [58,51,45,23,17,11,5] n0 (by decide +kernel)

def n119:= nodeB 1834 1570 6 [n117,n118] [] (by decide +kernel)

def n120:= moveB 1320 1056 [52,46,23,17,11,5] n0 (by decide +kernel)

def n121:= nodeB 1898 1634 8 [n119,n120,n118] [] (by decide +kernel)

def n122:= moveB 1834 1578 [44,38,15,3] n106 (by decide +kernel)

def n123:= moveB 329 73 [65,58,51,45,37,29,22,16,8,1] n69 (by decide +kernel)

def n124:= moveB 802 546 [65,58,51,23,15,8] n69 (by decide +kernel)

def n125:= moveB 329 65 [58,51,37,29,22] n0 (by decide +kernel)

def n126:= moveB 329 264 [58,51,44,37,29,22,3] n0 (by decide +kernel)

def n127:= nodeB 1320 1320 2 [] [] (by decide +kernel)

def n128:= moveB 329 329 [58,51,45,37,29,22,16,8,1] n127 (by decide +kernel)

def n129:= moveB 1121 1121 [44,37,15,8,1] n127 (by decide +kernel)

def n130:= nodeB 1385 1385 5 [n127,n128,n129] [n12,n32,n86,n90,n123,n1,n125,n126] (by decide +kernel)

def n131:= nodeB 1387 1131 6 [] [n130] (by decide +kernel)

def n132:= moveB 1320 1064 [65,52,23] n69 (by decide +kernel)

set_option maxRecDepth 100000 in
def n133:= nodeB 1899 1643 9 [n122,n123,n124,n131,n132] [n115,n116,n121] (by decide +kernel)

def n134:= nodeB 1235 209 4 [] [] (by decide +kernel)

def n135:= moveB 1093 69 [65,44,37,29,16,9,1] n69 (by decide +kernel)

def n136:= moveB 1174 148 [65,37,29,16,4] n70 (by decide +kernel)

def n137:= moveB 1159 133 [65,37,29,22,15] n70 (by decide +kernel)

def n138:= nodeB 1239 213 7 [n134,n135,n136,n137] [] (by decide +kernel)

def n139:= moveB 1438 412 [65,37,4] n75 (by decide +kernel)

def n140:= moveB 1423 397 [65,37] n75 (by decide +kernel)

def n141:= nodeB 1434 408 4 [] [] (by decide +kernel)

def n142:= moveB 1355 329 [44,37,22,16,2] n141 (by decide +kernel)

def n143:= nodeB 1499 473 7 [n141,n134,n142] [] (by decide +kernel)

def n144:= moveB 1359 333 [65] n75 (by decide +kernel)

set_option maxRecDepth 100000 in
def n145:= nodeB 1503 477 10 [n138,n139,n140,n143,n144] [] (by decide +kernel)

def n146:= moveB 1470 444 [65,37,4] n76 (by decide +kernel)

def n147:= moveB 1391 365 [65] n76 (by decide +kernel)

def n148:= moveB 1267 241 [23,17] n138 (by decide +kernel)

def n149:= moveB 1462 436 [65,37,22,4] n72 (by decide +kernel)

def n150:= moveB 1447 421 [65,37] n72 (by decide +kernel)

def n151:= moveB 1383 357 [65] n72 (by decide +kernel)

set_option maxRecDepth 100000 in
def n152:= nodeB 1527 501 10 [n148,n138,n149,n150,n151] [] (by decide +kernel)

def n153:= moveB 1387 361 [65] n71 (by decide +kernel)

def n154:= moveB 1466 440 [65,44,38,22,15,3] n71 (by decide +kernel)

def n155:= nodeB 1531 505 10 [n153,n154,n148] [] (by decide +kernel)

def n156:= nodeB 1535 509 12 [n145,n146,n147,n152,n148,n155] [] (by decide +kernel)

def n157:= moveB 1449 417 [58,52,44,22,17,8,1] n39 (by decide +kernel)

def n158:= nodeB 1401 369 8 [] [n90] (by decide +kernel)

def n159:= moveB 1401 376 [38,3] n158 (by decide +kernel)

def n160:= moveB 1528 496 [65,59,52,47,41,17,9,4,72] n159 (by decide +kernel)

def n161:= nodeB 1369 337 5 [] [] (by decide +kernel)

def n162:= moveB 1432 400 [58,52,37,29,22,16,10,4] n30 (by decide +kernel)

def n163:= moveB 1417 385 [58,52,37,29,22] n30 (by decide +kernel)

def n164:= nodeB 1497 465 7 [n161,n162,n163] [] (by decide +kernel)

def n165:= moveB 1273 241 [58,53,46,40,22,15,8,1,72] n164 (by decide +kernel)

def n166:= moveB 1353 321 [58,52,29,22] n30 (by decide +kernel)

def n167:= moveB 1129 97 [65,59,51,47,37,23,15,8,1,72] n37 (by decide +kernel)

def n168:= nodeB 1529 497 10 [n157,n90,n160,n164,n165,n166,n162,n167] [] (by decide +kernel)

def n169:= nodeB 3577 497 10 [] [n168] (by decide +kernel)

def n170:= moveB 1449 424 [58,52,29,22,17,8,1] n39 (by decide +kernel)

def n171:= moveB 1353 328 [58,52,38,29,22,3] n30 (by decide +kernel)

def n172:= moveB 1417 392 [58,52,44,38,29,22,3] n30 (by decide +kernel)

def n173:= nodeB 1233 208 3 [] [] (by decide +kernel)

def n174:= nodeB 1497 472 7 [n171,n172,n173] [] (by decide +kernel)

def n175:= moveB 1121 96 [58,46,37,11,1] n5 (by decide +kernel)

def n176:= moveB 1185 160 [58,46,11,1] n5 (by decide +kernel)

def n177:= nodeB 1265 240 6 [n175,n176] [] (by decide +kernel)

set_option maxRecDepth 100000 in
def n178:= nodeB 1529 504 10 [n159,n170,n174,n177,n176,n171] [] (by decide +kernel)

def n179:= nodeB 3577 504 10 [] [n178] (by decide +kernel)

def n180:= moveB 1237 213 [58,51,44,40,29,16,2] n99 (by decide +kernel)

def n181:= moveB 1265 241 [58,51,44,40,22,16,5] n99 (by decide +kernel)

def n182:= moveB 1172 148 [65,44,29,22,15] n69 (by decide +kernel)

def n183:= moveB 1441 417 [65,59,53,37,29,22,15,1,72] n88 (by decide +kernel)

def n184:= moveB 1093 65 [37,29,22,15] n0 (by decide +kernel)

def n185:= moveB 325 65 [58,51,37,29,22,15] n0 (by decide +kernel)

def n186:= moveB 325 260 [58,51,44,37,29,22,15,2] n0 (by decide +kernel)

def n187:= nodeB 357 357 3 [] [] (by decide +kernel)

def n188:= nodeB 1381 1381 5 [n187,n129] [n100,n32,n135,n1,n184,n185,n186] (by decide +kernel)

def n189:= moveB 1137 97 [59,52,29,72] n30 (by decide +kernel)

def n190:= nodeB 1397 373 6 [] [n188,n189] (by decide +kernel)

def n191:= nodeB 1525 501 9 [n180,n181,n182,n183,n190,n135] [n3,n55] (by decide +kernel)

def n192:= moveB 1464 424 [58,52,23,17] n39 (by decide +kernel)

def n193:= moveB 1172 132 [58,46,29,8] n5 (by decide +kernel)

def n194:= moveB 1109 69 [58,52,29,72] n30 (by decide +kernel)

def n195:= nodeB 1237 197 6 [n193,n194] [n180] (by decide +kernel)

def n196:= moveB 1265 225 [23,17] n195 (by decide +kernel)

def n197:= nodeB 1749 709 7 [] [n195] (by decide +kernel)

def n198:= moveB 1200 160 [58,46,29,23,17,11] n5 (by decide +kernel)

def n199:= nodeB 1716 676 6 [n193,n198] [n41] (by decide +kernel)

def n200:= moveB 1653 613 [59,47,38,22,4,72] n174 (by decide +kernel)

def n201:= nodeB 1781 741 9 [n196,n197,n199,n200,n198] [] (by decide +kernel)

def n202:= moveB 1460 420 [51,17] n199 (by decide +kernel)

def n203:= moveB 1588 548 [59,47,38,22,16,10,4,72] n173 (by decide +kernel)

def n204:= nodeB 1972 932 8 [n202,n199,n198,n193,n203] [n46] (by decide +kernel)

def n205:= moveB 1336 296 [65,59,52,45,39,29,8,2,72] n30 (by decide +kernel)

def n206:= nodeB 1401 361 7 [n189,n205] [] (by decide +kernel)

def n207:= moveB 1397 357 [59,53,44,41,22,15,4,72] n174 (by decide +kernel)

set_option maxRecDepth 100000 in
def n208:= nodeB 1917 877 10 [n206,n205,n194,n207,n200] [] (by decide +kernel)

def n209:= moveB 1436 396 [58,52,44,38,29,15,8,3] n31 (by decide +kernel)

def n210:= moveB 1432 392 [58,52,44,38,29,15,9,3] n30 (by decide +kernel)

def n211:= nodeB 1501 461 9 [n195,n209,n193,n194,n210] [] (by decide +kernel)

def n212:= moveB 1525 485 [51,17] n201 (by decide +kernel)

def n213:= nodeB 1393 369 5 [] [n1,n175,n189] (by decide +kernel)

def n214:= moveB 1692 668 [51,37,29,23,16,10,4] n213 (by decide +kernel)

def n215:= nodeB 2045 1005 12 [n192,n201,n204,n208,n211,n212,n51,n198,n214] [] (by decide +kernel)

def n216:= nodeB 4093 1005 12 [] [n215] (by decide +kernel)

def n217:= nodeB 1684 656 4 [] [n59] (by decide +kernel)

def n218:= nodeB 1460 432 5 [] [n59] (by decide +kernel)

def n219:= moveB 804 800 [51,45,39,17,11] n10 (by decide +kernel)

def n220:= nodeB 1972 944 7 [n217,n218,n219] [] (by decide +kernel)

def n221:= moveB 1468 440 [65,53,46,29,23,16,9,72] n220 (by decide +kernel)

def n222:= nodeB 1836 808 5 [] [] (by decide +kernel)

def n223:= moveB 1172 144 [29,16,10,4] n0 (by decide +kernel)

def n224:= moveB 1320 296 [65] n69 (by decide +kernel)

set_option maxRecDepth 100000 in
def n225:= nodeB 1980 952 9 [n220,n221,n222,n223,n224] [] (by decide +kernel)

def n226:= nodeB 2044 1016 10 [] [n225] (by decide +kernel)

def n227:= moveB 1917 889 [65,53,46,40,29,16,11,1,72] n226 (by decide +kernel)

def n228:= moveB 1965 937 [10,1] n225 (by decide +kernel)

def n229:= moveB 935 805 [65,51,47,39,29,23,16,10,72] n220 (by decide +kernel)

def n230:= moveB 1453 425 [58,46,15,8,5] n229 (by decide +kernel)

def n231:= moveB 1200 176 [65,44,22] n69 (by decide +kernel)

def n232:= nodeB 1828 804 2 [] [] (by decide +kernel)

def n233:= nodeB 1972 948 7 [n182,n231,n232] [n220,n202] (by decide +kernel)

def n234:= moveB 1893 869 [37,22,9,1] n233 (by decide +kernel)

def n235:= moveB 1957 929 [22,9,1] n220 (by decide +kernel)

def n236:= moveB 1621 597 [51,23,15] n213 (by decide +kernel)

def n237:= moveB 1157 129 [58,52,44,29,22,16,9,1] n118 (by decide +kernel)

set_option maxRecDepth 100000 in
def n238:= nodeB 2045 1017 12 [n55,n227,n225,n228,n230,n234,n221,n235,n236,n237] [] (by decide +kernel)

set_option maxRecDepth 100000 in
def n239:= nodeB 2047 1019 13 [] [n238] (by decide +kernel)

def n240:= moveB 1779 723 [65] n27 (by decide +kernel)

def n241:= moveB 1385 360 [58,52,37,29,22,17,8,1] n39 (by decide +kernel)

def n242:= moveB 1208 184 [65,58,51,46,39,29,23,15,8,72] n15 (by decide +kernel)

def n243:= moveB 1185 161 [65,44,15,8,1] n69 (by decide +kernel)

def n244:= nodeB 1529 505 9 [n181,n224,n242,n243,n213] [n3,n90,n192,n241] (by decide +kernel)

def n245:= moveB 1267 243 [52,44,40,29,23,17,5] n109 (by decide +kernel)

def n246:= nodeB 1523 499 8 [] [n245] (by decide +kernel)

def n247:= moveB 1273 249 [65,59,52,47,39,23,15,9,2,72] n50 (by decide +kernel)

def n248:= nodeB 1275 251 8 [] [n247,n148] (by decide +kernel)

def n249:= moveB 1387 363 [52,23] n131 (by decide +kernel)

def n250:= moveB 1466 442 [52,44,38,29,23,15,3] n131 (by decide +kernel)

def n251:= nodeB 1353 329 3 [] [] (by decide +kernel)

def n252:= moveB 1432 408 [44,38,22,15,9,3] n251 (by decide +kernel)

def n253:= nodeB 1497 473 6 [n251,n252] [n83,n171,n210] (by decide +kernel)

def n254:= nodeB 1434 410 4 [] [n141] (by decide +kernel)

def n255:= moveB 1355 331 [44,37,22,16,2] n254 (by decide +kernel)

def n256:= nodeB 1170 146 1 [] [] (by decide +kernel)

def n257:= nodeB 1499 475 7 [n254,n255,n256] [n143,n253] (by decide +kernel)

def n258:= moveB 1451 427 [52,37,23] n131 (by decide +kernel)

set_option maxRecDepth 100000 in
def n259:= nodeB 1531 507 10 [n246,n248,n249,n250,n257,n258,n224] [n155,n244] (by decide +kernel)

def n260:= moveB 1781 757 [51,17] n191 (by decide +kernel)

def n261:= moveB 1535 511 [65] n77 (by decide +kernel)

def n262:= nodeB 2037 1013 10 [] [n191] (by decide +kernel)

def n263:= nodeB 1449 417 6 [] [n157] (by decide +kernel)

def n264:= moveB 1449 424 [44,3] n263 (by decide +kernel)

def n265:= moveB 1699 643 [65] n23 (by decide +kernel)

def n266:= moveB 1451 425 [65,37] n71 (by decide +kernel)

def n267:= nodeB 1963 939 8 [n258,n243,n224] [n263,n264,n265,n266] (by decide +kernel)

def n268:= moveB 1239 215 [52,44,40,29,2] n109 (by decide +kernel)

def n269:= moveB 1121 97 [65,44,37,15,8,1] n69 (by decide +kernel)

def n270:= nodeB 1383 359 6 [n269,n135] [n151,n188] (by decide +kernel)

def n271:= nodeB 1635 611 5 [] [n269] (by decide +kernel)

def n272:= nodeB 1638 614 4 [] [] (by decide +kernel)

def n273:= nodeB 1382 358 3 [] [] (by decide +kernel)

def n274:= nodeB 1894 870 6 [n272,n273] [] (by decide +kernel)

def n275:= nodeB 1895 871 8 [n270,n271,n274,n135] [n234] (by decide +kernel)

def n276:= moveB 1385 353 [37] n263 (by decide +kernel)

def n277:= nodeB 1903 879 9 [] [n275,n276] (by decide +kernel)

def n278:= moveB 1245 221 [58,52,44,39,23,15,9,2,72] n50 (by decide +kernel)

set_option maxRecDepth 100000 in
def n279:= Brick.mk 2047 1023 13 (zz313 (ls:=[(1531,11),(1781,10),(1535,12),(2037,11),(1529,10),(1963,9),(1972,8),(1239,8),(1903,10),(1245,8)]) (cs:=[(1529,497,10),(1779,723,10),(1529,504,10),(1535,509,12),(2045,1005,12),(2047,1019,13)]) (zz28 n259.valid (zz28 n260.valid (zz28 n261.valid (zz28 n262.valid (zz28 n244.valid (zz28 n267.valid (zz28 n233.valid (zz28 n268.valid (zz28 n277.valid (zz28 n278.valid zz281)))))))))) (zz28 n168.valid (zz28 n240.valid (zz28 n178.valid (zz28 n156.valid (zz28 n215.valid (zz28 n239.valid zz281)))))) (by decide +kernel) (by decide +kernel) (by
    change ContextOK hardP → ∀ s ∈ hardP.states, ¬zz74 hardP 13 s
    intro _ s hs; exact zz293 s hs))

def n280:= moveB 871 357 [65,51,47,39,29,23,16,10,1,72] n204 (by decide +kernel)

def n281:= moveB 1447 1317 [46,38,29,2] n138 (by decide +kernel)

def n282:= moveB 674 544 [58,45,11,5] n0 (by decide +kernel)

def n283:= nodeB 1699 1569 6 [n282] [] (by decide +kernel)

def n284:= moveB 678 548 [65,51,47,22,8,72] n217 (by decide +kernel)

def n285:= moveB 1185 1057 [65,52,44,23,15,8,1] n69 (by decide +kernel)

def n286:= moveB 1669 1541 [44,37,29,22,10,4,72] n88 (by decide +kernel)

def n287:= nodeB 1959 1829 9 [n229,n281,n283,n284,n285,n286] [n114] (by decide +kernel)

def n288:= moveB 1895 1829 [37] n287 (by decide +kernel)

def n289:= moveB 1387 1129 [65,52,23] n71 (by decide +kernel)

def n290:= moveB 1834 1576 [44,15,3] n283 (by decide +kernel)

def n291:= moveB 875 617 [65,51,47,38,29,23,10,1,72] n220 (by decide +kernel)

def n292:= moveB 1826 1568 [65,44,29,22,16,10,72] n117 (by decide +kernel)

def n293:= nodeB 1899 1641 9 [n289,n290,n291,n292] [n133] (by decide +kernel)

def n294:= moveB 1635 609 [44,37,15,9,2] n222 (by decide +kernel)

def n295:= moveB 1834 808 [8] n222 (by decide +kernel)

set_option maxRecDepth 100000 in
def n296:= nodeB 1899 873 9 [n153,n294,n295] [] (by decide +kernel)

def n297:= moveB 870 356 [58,44,22,15,1] n177 (by decide +kernel)

def n298:= moveB 1894 1892 [65,47,41,29,22,10,3,72] n270 (by decide +kernel)

def n299:= moveB 618 616 [51,45,37,23,11,5] n88 (by decide +kernel)

def n300:= nodeB 1714 1712 5 [] [n282] (by decide +kernel)

def n301:= moveB 1834 1832 [44,22] n300 (by decide +kernel)

def n302:= nodeB 474 472 4 [] [] (by decide +kernel)

def n303:= moveB 1386 1384 [58,46,29] n302 (by decide +kernel)

def n304:= nodeB 1358 1356 3 [] [] (by decide +kernel)

def n305:= moveB 1382 1380 [52,29,23] n304 (by decide +kernel)

def n306:= nodeB 1390 1388 6 [n303,n304,n305] [] (by decide +kernel)

def n307:= nodeB 1902 1900 8 [n298,n299,n301,n306] [n290,n297] (by decide +kernel)

def n308:= moveB 950 948 [65,58,52,47,29,23,16,10,72] n233 (by decide +kernel)

def n309:= moveB 1958 1956 [65,47,41,29,10,3,72] n270 (by decide +kernel)

def n310:= moveB 1462 1460 [65,58,47,41,29,10,72] n274 (by decide +kernel)

def n311:= moveB 802 800 [51,45,39,11] n10 (by decide +kernel)

def n312:= nodeB 1974 1972 8 [n309,n310,n300,n311] [n308] (by decide +kernel)

def n313:= moveB 1466 1208 [65,52,37,23,16,4] n71 (by decide +kernel)

def n314:= moveB 1466 1336 [65,52,44,38,29,23,15,3] n71 (by decide +kernel)

def n315:= moveB 1438 1436 [58,45,39,29,16,8,72] n274 (by decide +kernel)

def n316:= moveB 1238 1236 [58,52,15] n302 (by decide +kernel)

def n317:= nodeB 1502 1500 7 [n302,n316,n304] [n315] (by decide +kernel)

def n318:= moveB 1526 1524 [52,23] n317 (by decide +kernel)

def n319:= moveB 1434 1432 [58,40] n302 (by decide +kernel)

def n320:= moveB 1458 1456 [58,52,46,38,29,22] n302 (by decide +kernel)

def n321:= moveB 1450 1448 [58,46,37,29] n302 (by decide +kernel)

def n322:= nodeB 1466 1464 6 [n319,n320,n321] [n154,n313,n314] (by decide +kernel)

def n323:= moveB 1266 1264 [58,52,46,29,22] n302 (by decide +kernel)

def n324:= nodeB 1530 1528 7 [n323,n303,n302] [n322] (by decide +kernel)

def n325:= moveB 1454 1452 [37] n306 (by decide +kernel)

def n326:= nodeB 1534 1532 9 [n317,n306,n318,n324,n302,n323,n325] [n313,n154,n314] (by decide +kernel)

def n327:= moveB 1714 1584 [22,16,4] n283 (by decide +kernel)

def n328:= moveB 1635 1569 [37] n283 (by decide +kernel)

def n329:= moveB 754 240 [58,1] n177 (by decide +kernel)

def n330:= moveB 610 608 [39,11] n10 (by decide +kernel)

def n331:= moveB 688 160 [45,29,23,17,11] n5 (by decide +kernel)

def n332:= moveB 674 160 [45,11] n5 (by decide +kernel)

def n333:= moveB 674 674 [58,44,15,8] n127 (by decide +kernel)

def n334:= nodeB 1712 1712 3 [] [n231] (by decide +kernel)

def n335:= nodeB 1714 1714 5 [n333,n334] [n14,n300,n44,n5,n198,n331,n332] (by decide +kernel)

def n336:= nodeB 1715 1713 6 [] [n335] (by decide +kernel)

def n337:= moveB 1267 1265 [59,52,44,40,29,2,72] n274 (by decide +kernel)

def n338:= nodeB 1778 1776 6 [] [n300,n105] (by decide +kernel)

def n339:= nodeB 1779 1777 8 [n330,n336,n337,n338] [n327,n328,n329,n148] (by decide +kernel)

def n340:= moveB 954 952 [65,52,47,29,23,16,10,72] n233 (by decide +kernel)

def n341:= moveB 939 937 [44,22,16,2] n340 (by decide +kernel)

def n342:= moveB 1521 1489 [46,38,29,8,1] n50 (by decide +kernel)

def n343:= nodeB 1493 1489 7 [] [n57,n55] (by decide +kernel)

def n344:= moveB 1509 1508 [52,46,38,29,2] n343 (by decide +kernel)

def n345:= moveB 1445 1317 [51,37,17] n99 (by decide +kernel)

def n346:= moveB 469 213 [58,52,45,38,29,16,2] n99 (by decide +kernel)

def n347:= moveB 1460 1460 [37,22,10,4] n188 (by decide +kernel)

def n348:= moveB 1265 1265 [52,44,40,29,23,17,5] n188 (by decide +kernel)

def n349:= moveB 469 469 [58,45,38,29,2] n188 (by decide +kernel)

def n350:= nodeB 1525 1525 8 [n347,n348,n349,n188] [n342,n50,n343,n344,n345,n100,n180,n346] (by decide +kernel)

def n351:= moveB 471 213 [58,51] n138 (by decide +kernel)

def n352:= moveB 1462 1332 [46,38,29,22,16,2] n138 (by decide +kernel)

def n353:= moveB 1383 1317 [52,46,38,29,2] n138 (by decide +kernel)

def n354:= nodeB 470 470 4 [] [] (by decide +kernel)

def n355:= nodeB 467 467 3 [] [] (by decide +kernel)

def n356:= nodeB 471 471 6 [n354,n355] [n346,n349] (by decide +kernel)

def n357:= moveB 1267 1267 [58,52,23,17] n356 (by decide +kernel)

def n358:= moveB 1462 1462 [58,52,46,38,29,22,16,2] n356 (by decide +kernel)

def n359:= moveB 1383 1383 [58,46,38,29,2] n356 (by decide +kernel)

set_option maxRecDepth 100000 in
def n360:= nodeB 1527 1527 9 [n356,n357,n358,n359] [n350,n148,n351,n352,n353] (by decide +kernel)

def n361:= moveB 1438 1308 [52,44,40,22,16,2] n138 (by decide +kernel)

def n362:= moveB 1359 1293 [44,40,22,2] n138 (by decide +kernel)

def n363:= moveB 475 473 [52,44,40,29,22,15,3,72] n274 (by decide +kernel)

def n364:= moveB 1239 1237 [58,52,45,40,29,2,72] n274 (by decide +kernel)

def n365:= moveB 1359 1357 [46,39,29,16,8,1,72] n274 (by decide +kernel)

def n366:= nodeB 1503 1501 9 [n315,n363,n364,n365] [n138,n351,n361,n362] (by decide +kernel)

set_option maxRecDepth 100000 in
def n367:= nodeB 2047 2045 12 [n307,n312,n326,n339,n341,n360,n366,n322,n363] [n280,n287,n288,n293,n296] (by decide +kernel)

def n368:= moveB 1405 1341 [65,59,51,46,40,29,23,9,1,72] n54 (by decide +kernel)

def n369:= moveB 1387 1321 [65,52,38,23,3] n71 (by decide +kernel)

def n370:= moveB 1386 1320 [46,37,29] n141 (by decide +kernel)

def n371:= moveB 1358 1292 [44,40,22,2] n134 (by decide +kernel)

def n372:= moveB 1382 1316 [52,46,38,29,2] n134 (by decide +kernel)

def n373:= nodeB 1390 1324 6 [n370,n371,n372] [n306] (by decide +kernel)

def n374:= moveB 329 265 [65,58,45,37,29,16,8,1] n69 (by decide +kernel)

def n375:= moveB 1095 1029 [65,40,29,22,15,2] n70 (by decide +kernel)

set_option maxRecDepth 100000 in
def n376:= nodeB 1391 1325 9 [n369,n353,n362,n373,n374,n375] [] (by decide +kernel)

def n377:= nodeB 1407 1343 10 [] [n368,n376] (by decide +kernel)

def n378:= moveB 891 379 [65,52,47,40,29,23,16,10,1,72] n54 (by decide +kernel)

set_option maxRecDepth 100000 in
def n379:= nodeB 1919 1407 11 [] [n378,n63] (by decide +kernel)

def n380:= moveB 1535 1279 [65,52,23] n77 (by decide +kernel)

def n381:= moveB 1468 1340 [65,59,51,46,29,23,9,72] n46 (by decide +kernel)

def n382:= moveB 1438 1310 [52,37,29,22,4] n109 (by decide +kernel)

def n383:= moveB 1462 1334 [37,22,4] n109 (by decide +kernel)

def n384:= moveB 1200 1072 [65,52,44,29,23] n69 (by decide +kernel)

def n385:= moveB 410 282 [58,51,37,22,15,4] n107 (by decide +kernel)

def n386:= moveB 1450 1322 [46,29] n254 (by decide +kernel)

set_option maxRecDepth 100000 in
def n387:= nodeB 1470 1342 9 [n382,n383,n384,n385,n386] [n381] (by decide +kernel)

def n388:= moveB 1421 1292 [52,44,40,29,23,16,2] n3 (by decide +kernel)

set_option maxRecDepth 100000 in
def n389:= nodeB 1535 1407 11 [] [n387,n388] (by decide +kernel)

def n390:= moveB 1468 1452 [65,59,51,46,40,29,1,72] n103 (by decide +kernel)

def n391:= moveB 1389 1388 [65,59,51,29,72] n103 (by decide +kernel)

def n392:= moveB 871 839 [65,59,53,45,41,29,22,15,3,72] n103 (by decide +kernel)

def n393:= moveB 1501 1497 [52,23] n62 (by decide +kernel)

def n394:= nodeB 1891 1859 7 [] [n13,n31] (by decide +kernel)

def n395:= moveB 1778 1746 [44,37,22,16,4] n394 (by decide +kernel)

def n396:= moveB 803 547 [65,47,29,23,16,72] n15 (by decide +kernel)

def n397:= moveB 1321 1065 [65,59,53,47,23,15,72] n15 (by decide +kernel)

def n398:= nodeB 1835 1579 7 [n396,n397] [n122] (by decide +kernel)

def n399:= moveB 1651 1587 [44,37,22,4] n398 (by decide +kernel)

def n400:= moveB 1699 1571 [37] n106 (by decide +kernel)

def n401:= moveB 753 241 [52,44,39,22,16,5] n99 (by decide +kernel)

def n402:= moveB 1714 1570 [44,22] n119 (by decide +kernel)

def n403:= moveB 754 754 [58,51,44,39,29,23,17,11,5] n188 (by decide +kernel)

def n404:= moveB 1635 1635 [37,22,15,2] n335 (by decide +kernel)

def n405:= nodeB 1779 1779 8 [n348,n335,n403,n357,n404] [n339,n395,n399,n245,n400,n401,n402,n329] (by decide +kernel)

def n406:= moveB 1643 1579 [44,37,3] n398 (by decide +kernel)

def n407:= moveB 867 355 [58,52,39,17,8,5] n99 (by decide +kernel)

def n408:= moveB 873 353 [58,37] n263 (by decide +kernel)

def n409:= nodeB 875 363 7 [] [n407,n408] (by decide +kernel)

def n410:= moveB 1385 360 [44,37,3] n263 (by decide +kernel)

def n411:= moveB 875 873 [65,47,38,29,23,16,10,1,72] n233 (by decide +kernel)

def n412:= moveB 867 867 [58,39,8,5] n188 (by decide +kernel)

def n413:= moveB 1834 1834 [44,22] n335 (by decide +kernel)

def n414:= nodeB 1899 1899 8 [n412,n404,n130,n413] [n394,n398,n406,n409,n276,n410,n153,n411] (by decide +kernel)

def n415:= moveB 1978 1978 [44,38,22,15,3] n414 (by decide +kernel)

def n416:= moveB 1503 1503 [52,23] n360 (by decide +kernel)

def n417:= moveB 1781 1781 [51,17] n350 (by decide +kernel)

def n418:= moveB 762 250 [65,52,47,39,29,23,16,10,2,72] n50 (by decide +kernel)

def n419:= moveB 954 922 [65,52,47,41,29,22,15,9,3,72] n103 (by decide +kernel)

def n420:= moveB 952 816 [58,45,29,17,11,5] n263 (by decide +kernel)

def n421:= moveB 952 680 [58,51,45,29,22,17,11,5] n263 (by decide +kernel)

def n422:= moveB 752 672 [51,44,39,29,23,17,11,5] n30 (by decide +kernel)

def n423:= moveB 626 546 [59,52,47,41,29,22,3,72] n30 (by decide +kernel)

def n424:= nodeB 210 130 1 [] [] (by decide +kernel)

def n425:= nodeB 754 674 6 [n422,n423,n424] [] (by decide +kernel)

def n426:= moveB 874 802 [44,22] n425 (by decide +kernel)

def n427:= moveB 946 946 [58,45,39,29,23,17,11,5] n188 (by decide +kernel)

def n428:= moveB 952 952 [58,44,38,22,15,9,3] n130 (by decide +kernel)

def n429:= moveB 874 874 [58,51,39,23,17,11,5] n188 (by decide +kernel)

def n430:= moveB 818 546 [59,52,47,41,29,22,15,9,3,72] n30 (by decide +kernel)

def n431:= moveB 626 626 [51,29,23,17,1] n187 (by decide +kernel)

def n432:= moveB 824 824 [51,44,38,29,17,9,3] n187 (by decide +kernel)

def n433:= nodeB 890 890 6 [n431,n432] [n429,n430,n423] (by decide +kernel)

def n434:= moveB 474 474 [15] n354 (by decide +kernel)

def n435:= moveB 762 762 [44,22] n433 (by decide +kernel)

def n436:= nodeB 1018 1018 8 [n427,n428,n433,n429,n434,n435] [n418,n419,n340,n420,n421,n425,n426] (by decide +kernel)

def n437:= moveB 1014 1014 [15] n436 (by decide +kernel)

def n438:= moveB 1963 1963 [44,22,16,2] n415 (by decide +kernel)

def n439:= moveB 1447 1447 [58,52,46,38,29,2] n356 (by decide +kernel)

def n440:= moveB 1245 1245 [58,44,22,17,1] n433 (by decide +kernel)

def n441:= moveB 1933 1933 [39,22,17,8,72] n433 (by decide +kernel)

def n442:= moveB 1449 1449 [58,44,22,16,8,1] n428 (by decide +kernel)

def n443:= moveB 981 981 [58,52,40,22,17,4,72] n433 (by decide +kernel)

def n444:= moveB 1699 1699 [44,15,2] n413 (by decide +kernel)

def left445: List Brick:= [n405,n350,n415,n416,n360,n417,n414,n436,n437,n438,n439,n440,n441,n442,n443,n349,n444,n429]
def cut445: List Brick:= [n367,n377,n261,n379,n380,n389,n390,n391,n392,n393,n89]
def param445:= params 2047 2047 12 (left445.map asLane) (cut445.map asCut)

theorem brickCuts445 (bs: List Brick) (d: Cut) (h: d ∈ (bs.map asCut).map cutOf):
    zz46 d.xs d.d d.b:= by
  obtain ⟨q,hq,rfl⟩:= List.mem_map.mp h
  obtain ⟨b,_,rfl⟩:= List.mem_map.mp hq
  exact b.valid

def head445 (r s k: Nat) (ls cs: List Brick): Bool:=
  let p:= params r s k (ls.map asLane) (cs.map asCut)
  ls.all (zz219 s) && zz242 p.m p.t p.q p.sp p.g p.bi p.k p.ls

set_option maxHeartbeats 0 in
theorem node445Proof {r s k: Nat} {ls cs: List Brick} (h: head445 r s k ls cs = true)
    (hr: let p:= params r s k (ls.map asLane) (cs.map asCut); ContextOK p → ∀ u ∈ p.states, ¬zz74 p k u): B r s k:= by
  let p:= params r s k (ls.map asLane) (cs.map asCut)
  obtain ⟨hs,hi⟩:= Bool.and_eq_true_iff.mp h
  apply zz261 (hchk:=zz212 (zz22 s) hi) (hin:=rfl) (hRoots:=hr)
  · intro l hl
    change l ∈ (ls.map asLane).map laneOf at hl
    obtain ⟨q,hq,rfl⟩:= List.mem_map.mp hl
    obtain ⟨d,hd,rfl⟩:= List.mem_map.mp hq
    exact zz237 (List.all_eq_true.mp hs d hd)
  · exact brickCuts445 cs

def roots445: List St:= [⟨0,param445.bi - sumC param445.inputs,param445.inputs⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roots445_eq: param445.states = roots445:= by decide +kernel

def kids445:= param445.next 11 roots445
def lateBricks445:= [n350,n414,n415,n437,n417,n416,n114]
def lateCuts445:= (lateBricks445.map asCut).map cutOf
def bad445 (u: St): Bool:= lateCuts445.any (cutOK param445.m 11 u.ws) || param445.bad 11 u

theorem stop445 (ctx: ContextOK param445) (s: St) (h: bad445 s = true): ¬zz74 param445 11 s:= by
  intro H
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · obtain ⟨q,hq,hc⟩:= List.any_eq_true.mp hh
    obtain ⟨zs,hlen,_,_,_,hpor⟩:= H
    exact zz277 (brickCuts445 lateBricks445 _ hq) (zz204 hc) zs (ctx.ht ▸ zz27 hpor) hlen
  · rw [zz74.fallback ctx H] at hh
    contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_0: ((kids445.drop 0).take 24).all bad445 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_1: ((kids445.drop 24).take 24).all bad445 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_2: ((kids445.drop 48).take 24).all bad445 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_3: ((kids445.drop 72).take 24).all bad445 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_4: ((kids445.drop 96).take 24).all bad445 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_5: ((kids445.drop 120).take 24).all bad445 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_6: ((kids445.drop 144).take 24).all bad445 = true:= by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert445_7: (kids445.drop 168).all bad445 = true:= by decide +kernel

theorem allKids445: kids445.all bad445 = true:=
  zz159 kids445 bad445 24 cert445_0 (zz0 kids445 bad445 24 24 cert445_1 (zz0 kids445 bad445 48 24 cert445_2 (zz0 kids445 bad445 72 24 cert445_3 (zz0 kids445 bad445 96 24 cert445_4 (zz0 kids445 bad445 120 24 cert445_5 (zz0 kids445 bad445 144 24 cert445_6 (cert445_7)))))))

theorem nonGoal445: roots445.all (fun s => !isGoalW param445.t s.ws) = true:= by decide +kernel

theorem allRoots445 (ctx: ContextOK param445) (s: St) (hs: s ∈ param445.states): ¬zz74 param445 12 s:= by
  rw [roots445_eq] at hs
  intro H
  have hg: isGoalW param445.t s.ws = false:= by simpa using List.all_eq_true.mp nonGoal445 s hs
  obtain ⟨c,hc,h⟩:= zz74.child (k:=9) ctx H hg
  have hk: c ∈ kids445:= List.mem_flatMap.mpr ⟨s,hs,hc⟩
  exact stop445 ctx c (List.all_eq_true.mp allKids445 c hk) h

theorem ready445: head445 2047 2047 12 left445 cut445 = true:= by decide +kernel
set_option maxRecDepth 100000 in
def n445: Brick:= ⟨2047,2047,12,node445Proof ready445 allRoots445⟩

set_option maxRecDepth 100000 in
def n446:= nodeB 4095 4095 13 [] [n34,n54,n64,n67,n77,n91,n92,n113,n114,n133,n156,n169,n179,n191,n216,n239,n279,n367,n445] (by decide +kernel)

theorem rootB: B 4095 4095 13:= n446.valid

theorem zz263: zz46 INP_ALL zz3 13:= by
  have ha: zz22 4095 = INP_ALL:= by decide +kernel
  have hd: box 4095 = zz3:= by decide +kernel
  have hh:= rootB
  unfold B at hh
  rwa [ha,hd] at hh

theorem zz260 (C: Circuit) (hF: ∀ g ∈ C.gates,okGateN g) (hs: C.size ≤ 13)
    (hrep: PEqualNP.Represents.Represents (fun (u: Fin 6) (v: Fin 6) => (8555115068: ℕ).testBit (6 * u.val + v.val)) C): False:= by
  have hinv: ∀ i,zz12 zz3 (avM INP_ALL zz3) (beh X_FULL i):= by
    intro i; by_cases h: i < 12
    · have hm:= List.all_eq_true.mp zz331 i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0: beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1: beh X_FULL i = zz3
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u,hu,heq⟩:= List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
    · exact Or.inl (zz299 hX_wlen (Nat.le_of_not_lt h))
  have hfin: beh (stepAll C.gates X_FULL) C.output = zz2:= by
    rw [← zz332,beh,zz283,List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:= zz170 (zz300 C.gates hF zz89.1 zz89.2.1 12 X_FULL (avM INP_ALL zz3) hX_wlen hX_len hinv C.output hfin) hs
  rw [← zz89.2.2] at hb
  exact zz263 hb

end CircP

open PEqualNP.CircuitLowerBounds

def witness: Circuit:= ⟨[⟨.or,[9,0]⟩,
    ⟨.or,[10,4]⟩,
    ⟨.or,[13,11]⟩,
    ⟨.or,[7,5]⟩,
    ⟨.or,[15,3]⟩,
    ⟨.and,[16,14]⟩,
    ⟨.or,[17,12]⟩,
    ⟨.or,[18,1]⟩,
    ⟨.or,[15,6]⟩,
    ⟨.and,[20,19]⟩,
    ⟨.not,[21]⟩,
    ⟨.or,[18,4]⟩,
    ⟨.or,[23,20]⟩,
    ⟨.and,[24,22]⟩],25⟩

theorem upper: (∃ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j: Fin 6) => Nat.testBit 8555115068 (6 * i.val + j.val)) C):= by
  refine ⟨witness, ?_,by decide,by decide,by decide,by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo,witness]

end PEqualNP.Outside.V_meta_124870__k14_aux

open PEqualNP.Outside.V_meta_124870__k14_aux in
theorem PEqualNP.Outside.V_meta_124870__k14 :
(∃ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j: Fin 6) => Nat.testBit 8555115068 (6 * i.val + j.val)) C) ∧
(∀ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j: Fin 6) => Nat.testBit 8555115068 (6 * i.val + j.val)) C →
  14 ≤ C.size):= by
  refine ⟨upper, ?_⟩
  intro C hf _ _ hr
  by_contra hn
  exact zz260 C (fun g hg => ⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
