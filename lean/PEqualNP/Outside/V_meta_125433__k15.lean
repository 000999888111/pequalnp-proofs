import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125433__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α → α → Finset α) (uop:α → Finset α) (goal:α)
def build:ℕ → Finset α → Prop
  | 0,av => goal ∈ av
  | k + 1,av => build k av ∨
      (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ ∃ z ∈ bop a b,build k (insert z av)) ∨
      (∃ a ∈ av,∃ z ∈ uop a,build k (insert z av))
def reachAv:ℕ → Finset α → Finset α → Prop
  | 0,av0,av => av ⊆ av0
  | u + 1,av0,av => reachAv u av0 av ∨
      (∃ a ∈ av0,∃ b ∈ av0,a ≠ b ∧ ∃ z ∈ bop a b,reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0,∃ z ∈ uop a,reachAv u (insert z av0) av)
def stepOk (A:Finset α) (z:α):Prop:=
  (∃ a b,a ≠ b ∧ A = {a,b} ∧ z ∈ bop a b) ∨ (∃ a,A = {a} ∧ z ∈ uop a)
def liveStep (s:Finset α) (z:α) (s':Finset α):Prop:=
  ∃ A rest:Finset α,stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace:List α → Finset α → Prop
  | [],s => s = {goal}
  | z :: zs,s => ∃ s',liveStep bop uop s z s' ∧ liveTrace zs s'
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
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u:ℕ} {av0 av1 av2:Finset α}
    (h:reachAv bop uop u av0 av1) (hsub:av2 ⊆ av1):reachAv bop uop u av0 av2:=by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem reachAv_build {u m:ℕ} {av0 av:Finset α}
    (hr:reachAv bop uop u av0 av) (hb:build bop uop goal m av) :
    build bop uop goal (u + m) av0:=by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem reachAv_snoc_noop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av:=Or.inl h
theorem reachAv_snoc_bop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a ≠ b) (hz:z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem reachAv_snoc_uop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem liveStep_reachAv {u:ℕ} {av0 s s':Finset α} {z:α}
    (hr:reachAv bop uop u av0 s) (hs:liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s':=by
  rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
  have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k:ℕ} {av:Finset α} (h:build bop uop goal k av) :
    ∃ zs:List α,zs.length ≤ k ∧ ∃ s ⊆ av,liveTrace bop uop goal zs s:=by
  induction k generalizing av with
  | zero => exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
      exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
    · obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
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
        let s:Finset α:=({a,b}:Finset α) ∪ rest
        have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a,b},rest,Or.inl ⟨a,b,hab,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩,?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr
    · obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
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
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a},rest,Or.inr ⟨a,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩,?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
        b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,build_subset hb hsub⟩)
theorem liveTrace_card {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton,List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D:α → Prop) (hd:D goal)
    (hbop:∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
    (huop:∀ a,∀ z ∈ uop a,D z → D a)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s):∃ w ∈ s,D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
    obtain ⟨w,hw,hD⟩:=ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
    · exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem liveTrace_tight (D:α → Prop) (hd:D goal)
    (hbop:∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) (hc:s.card = zs.length + 1) :
    ∃ w ∈ s,D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard':(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w,hw,hD⟩:=ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨w,Finset.mem_union_right _ hw,hD⟩
    · simp only [Finset.card_singleton,List.length_cons] at hu hc; omega
end Live
section Por
variable (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ) (goal:ℕ)
def liveStepPor (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=
  ∃ A rest:Finset ℕ,stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor:ℕ → List ℕ → Finset ℕ → Prop
  | _,[],s => s = {goal}
  | ls,z :: zs,s => ∃ s',liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s:=by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
    exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma swap_or_shorten {s0 s1 s2:Finset ℕ} {z1 z2:ℕ}
    (h1:liveStep bop uop s0 z1 s1) (h2:liveStep bop uop s1 z2 s2)
    (hnot:¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0,liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm,liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2):=by
  rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
  rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
  have hne:z1 ≠ z2:=fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond:¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2):=fun hc =>
    hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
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
      have:insert z1 r1 = A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
      rw [this,Finset.union_insert]
    by_cases hx:x = z1
    · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
    · simpa [Finset.mem_insert,hx] using hmem
  by_cases hz2_0:z2 ∈ s0
  · left
    have hz2_nr1:z2 ∉ r1:=fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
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
      ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
      ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
    · rw [hs0,hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2,hr2_eq,Finset.insert_comm]
def listLex:List ℕ → List ℕ → Prop
  | [],[] => False
  | a :: xs,b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _,_ => False
lemma listLex_irrefl:∀ xs,¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_,htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx:List ℕ) {xs ys:List ℕ} (h:listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys):=by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl,ih⟩
lemma exists_lex_min:∀ (t:ℕ) (P:List ℕ → Prop),
    (∃ xs,xs.length = t ∧ P xs) →
    ∃ xs,xs.length = t ∧ P xs ∧ ∀ ys,ys.length = t → P ys → ¬ listLex ys xs:=by
  intro t; induction t with
  | zero =>
    intro P ⟨xs,hlen,hP⟩
    have hx:xs = []:=List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[],rfl,hP,fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd:∃ a:ℕ,∃ tl:List ℕ,tl.length = t ∧ P (a :: tl):=by
      rcases hex with ⟨xs,hlen,hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
    let a0:=Nat.find hex_hd
    have ha0:∃ tl:List ℕ,tl.length = t ∧ P (a0 :: tl):=Nat.find_spec hex_hd
    obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl,hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ):List ℕ → Finset ℕ → Finset ℕ → Prop
  | [],s0,s => s = s0
  | z :: zs,s0,s => ∃ sm,liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q:List ℕ} {s0 s1 s2:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩
lemma traceReach_snoc {p:List ℕ} {s0 s1 s2:Finset ℕ} {z:ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2:=
  traceReach_append h1 ⟨s2,h2,rfl⟩
lemma traceReach_to_liveTrace {p q:List ℕ} {s0 s1:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩
lemma traceReach_reachAv {p:List ℕ} {av0 s0 s:Finset ℕ}
    (hsub:s0 ⊆ av0) (h:traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s:=by
  have h0:reachAv bop uop 0 av0 s0:=hsub
  have go:∀ (p:List ℕ) (u:ℕ) (s1 s2:Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2:=by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm,hst,htr⟩
      have hr':=liveStep_reachAv hr hst
      have res:=ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
    (hmin_len:∀ zs,zs.length < t → ∀ s ⊆ av0,¬ liveTrace bop uop goal zs s)
    (hmin_lex:∀ ys,ys.length = t → (∃ s' ⊆ av0,liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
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
    rcases htr with ⟨s_next,hst2,htr_tl⟩
    have hpor2:liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:=by
      cases hpeq:pfx.reverse with
      | nil =>
        have hp:pfx = []:=List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
        exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
      | cons z1 prev_rev =>
        have hp:pfx = prev_rev.reverse ++ [z1]:=by
          have:=congrArg List.reverse hpeq; simpa using this
        have hlast:pfx.getLastD 0 = z1:=by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit:∃ s_prev,traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s:=by
          rw [hp] at hreach
          have go:∀ L s_cur,traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev,traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s:=by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm,hs1,hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur,rfl,hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm,liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm,hsu,htr_u⟩
              obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
              exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
        · have hr_av:reachAv bop uop prev_rev.reverse.length av0 s':=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short:liveTrace bop uop goal (z1 :: sfx) s':=⟨s_next,hst_short,htr_tl⟩
          have hb_tl:build bop uop goal (1 + sfx.length) s':=by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all:build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            reachAv_build hr_av hb_tl
          obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=compress_trace hb_all
          have hlt_t:zs'.length < t:=by
            rw [← heq_full,hp] at hlen; simp only [List.length_append,List.length_cons,List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:=prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys:liveTrace bop uop goal ys s0:=
            traceReach_to_liveTrace hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
          have hlen_ys:ys.length = t:=by
            rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢; omega
          have hlex:listLex ys full_zs:=by
            have heq:full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):=by rw [← heq_full,hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
    have hreach':traceReach bop uop (pfx ++ [z2]) s0 s_next:=traceReach_snoc hreach hst2
    have heq':(pfx ++ [z2]) ++ sfx = full_zs:=by simpa [List.append_assoc] using heq_full
    have hlast':(pfx ++ [z2]).getLastD 0 = z2:=by simp
    have htl_por:=ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next,hpor2,htl_por⟩
theorem exists_min_por {k:ℕ} {av0:Finset ℕ} (h:build bop uop goal k av0) :
    ∃ zs:List ℕ,zs.length ≤ k ∧ ∃ s ⊆ av0,livePor bop uop goal 0 zs s:=by
  classical
  obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=compress_trace h
  have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length = t ∧ ∃ s ⊆ av0,liveTrace bop uop goal zs s:=
    ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
  let t:=Nat.find hex
  have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
  have ht_spec:∃ zs:List ℕ,zs.length = t ∧ ∃ s ⊆ av0,liveTrace bop uop goal zs s:=Nat.find_spec hex
  have hmin_len:∀ zs,zs.length < t → ∀ s ⊆ av0,¬ liveTrace bop uop goal zs s:=by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
  obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩:=
    exists_lex_min t (fun xs => ∃ s ⊆ av0,liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
  have hpor:=suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem Nz {α:Type} {P:α → Prop}:∀ x ∈ ([]:List α),P x:=fun _ h => nomatch h
theorem Xq19 {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
    ∀ x ∈ a :: l,P x:=fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α:Type} {f:α → ℕ} {goal:ℕ} {ws:List α}
    (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset = {goal}) :
    ∃ a,ws = [a] ∧ f a = goal:=by
  have hc:=List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w,rfl,by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a ≠ b) :
    ∃ l0 l1 post,ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))):=by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1,post,rfl⟩:=List.append_of_mem hb'
        exact ⟨[],l1,post,Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1,post,rfl⟩:=List.append_of_mem ha'
        exact ⟨[],l1,post,Or.inr rfl⟩
      · obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
        · exact ⟨x :: l0,l1,post,Or.inl (by simp [h])⟩
        · exact ⟨x :: l0,l1,post,Or.inr (by simp [h])⟩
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
    rw [this,← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma laneVal_zero (x:ℕ):laneVal x 0 = x % 64:=by rw [laneVal_eq]; simp
lemma laneVal_succ (x l:ℕ):laneVal x (l + 1) = laneVal (x / 64) l:=by
  rw [laneVal_eq,laneVal_eq,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma laneVal_land (x y l:ℕ):laneVal (x &&& y) l = laneVal x l &&& laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l:ℕ):laneVal (x ||| y) l = laneVal x l ||| laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_add_packed:∀ (L x y:ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L,laneVal (x + y) l = laneVal x l + laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0:x % 64 + y % 64 < 64:=by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail:∀ l < L,laneVal (x / 64) l + laneVal (y / 64) l < 64:=fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hdiv:(x + y) / 64 = x / 64 + y / 64:=by omega
    have hmod:(x + y) % 64 = x % 64 + y % 64:=by omega
    refine ⟨?_,fun l hl => ?_⟩
    · have:64 ^ (L + 1) = 64 * 64 ^ L:=by rw [Nat.pow_succ,Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
      | succ l => rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed:∀ (L x y:ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L,laneVal (x - y) l = laneVal x l - laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0:y % 64 ≤ x % 64:=by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail:∀ l < L,laneVal (y / 64) l ≤ laneVal (x / 64) l:=fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hge_div:y / 64 ≤ x / 64:=by
      by_contra hlt
      have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
      have:∀ (k a b:ℕ),a < 64 ^ k → b < 64 ^ k → (∀ l < k,laneVal b l ≤ laneVal a l) → b ≤ a:=by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha':a / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
          have hb':b / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
          have hhd:b % 64 ≤ a % 64:=by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv:(x - y) / 64 = x / 64 - y / 64:=by omega
    have hmod:(x - y) % 64 = x % 64 - y % 64:=by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
    | succ l => rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def pkG:ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * pkG L
def packedBInit (K:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma laneVal_guard_iff:∀ (L x:ℕ),x < 64 ^ L →
    (x &&& pkG L = pkG L ↔ ∀ l < L,32 ≤ laneVal x l):=by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0:x = 0:=by simp at hx; omega
    subst hx0; simp [pkG]
  | succ L ih =>
    intro x hx
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hsplit:∀ a b:ℕ,(a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):=by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
          by_cases hr:r < 6
          · simp only [hr,decide_true,Bool.true_and]; rw [← Nat.testBit_land,h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
      · rintro ⟨hlo,hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr:r < 6
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have h1:=congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
          simp only [hr,decide_true,Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have hr':r = (r - 6) + 6:=by omega
          have h1:=congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
          rw [hr',Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold pkG
    have hm:(32 + 64 * pkG L) % 64 = 32:=by omega
    have hd:(32 + 64 * pkG L) / 64 = pkG L:=by omega
    rw [hm,hd,ih (x / 64) hx']
    have hbit32:∀ v < 64,(v &&& 32 = 32 ↔ 32 ≤ v):=by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0,htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K:ℕ) (Lz:List (ℕ × ℕ))
    (hK:K ≤ 30) (hLb:∀ p ∈ Lz,1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K Lz < 64 ^ Lz.length ∧
    ∀ l < Lz.length,laneVal (packedBInit K Lz) l = 32 + K - (Lz.getD l (0,0)).2:=by
  induction Lz with
  | nil => exact ⟨by simp [packedBInit],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp:=hLb p (by simp)
    obtain ⟨hlt,hl_eq⟩:=ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval:32 + K - p.2 < 64:=by omega
    unfold packedBInit
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; omega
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
    rw [this,← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b:ℕ):Finset ℕ:=({a &&& b,a ||| b}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a:ℕ):Finset ℕ:=({M ^^^ a}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b:ℕ):bopM M a b = bopM M b a:=by
  simp [bopM,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma restrict_and (M a b:ℕ):(a &&& b) &&& M = (a &&& M) &&& (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b:ℕ):(a ||| b) &&& M = (a &&& M) ||| (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land,Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M':ℕ} (hsub:M' &&& M = M') (a:ℕ):(M ^^^ a) &&& M' = M' ^^^ (a &&& M'):=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x:ℕ} (h:x &&& M = x):x ||| M = M:=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hb:inAvailM M' av (b &&& M'))
    (hz:z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av,∃ b' ∈ av,a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b'):=by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  by_cases h0:z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1:z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1,Nat.and_comm,restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1,Nat.and_assoc,Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he:a &&& M' = b &&& M'
            · left; rw [he,Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0,Nat.zero_or]; exact hb
        · rw [ha1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0,Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he:a &&& M' = b &&& M'
            · left; rw [he,Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma restrict_step_uop {M M':ℕ} (hsub:M' &&& M = M') (av:Finset ℕ) {a z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hz:z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av,(z &&& M') ∈ uopM M' a'):=by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0:M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1:M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def Xq7 (M' w:ℕ):Bool:=decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w:ℕ):Xq7 M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):=by
  unfold Xq7; simp
theorem liveTrace_proj_submat {M M' Tz:ℕ} (hsub:M' &&& M = M')
    (ht0:Tz &&& M' ≠ 0) (ht1:Tz &&& M' ≠ M') :
    ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
      liveTrace (bopM M) (uopM M) Tz zs s →
      (∀ w ∈ s,inAvailM M' av (w &&& M')) →
      ∃ m,m + (s.filter (fun w => Xq7 M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (Tz &&& M') m av:=by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {Tz} at htr; subst htr
    have hnf:Xq7 M' Tz = false:=by
      cases h:Xq7 M' Tz
      · rfl
      · rcases (isFlatOn_iff M' Tz).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc:({Tz}:Finset ℕ).filter (fun w => Xq7 M' w = true) = ∅:=by
      ext x; simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
      rintro rfl; simp [hnf]
    refine ⟨0,by simp [hfc],?_⟩
    rcases hinv Tz (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,inAvailM M' av (w &&& M'):=fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hb_inv:=hinv b hb_mem
      have hcard_s:(s.filter (fun w => Xq7 M' w = true)).card ≤
          (rest.filter (fun w => Xq7 M' w = true)).card +
          (if Xq7 M' a = true then 1 else 0) + (if Xq7 M' b = true then 1 else 0):=by
        rw [hs,Finset.filter_union]
        have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w => Xq7 M' w = true))
          (rest.filter (fun w => Xq7 M' w = true))
        have hpair:(({a,b}:Finset ℕ).filter (fun w => Xq7 M' w = true)).card ≤
            (if Xq7 M' a = true then 1 else 0) + (if Xq7 M' b = true then 1 else 0):=by
          rw [Finset.filter_insert,Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s':((insert z rest).filter (fun w => Xq7 M' w = true)).card =
          (rest.filter (fun w => Xq7 M' w = true)).card + (if Xq7 M' z = true then 1 else 0):=by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat:Xq7 M' a = true → Xq7 M' b = true → Xq7 M' z = true:=by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
      by_cases htriv:Xq7 M' a = true ∨ Xq7 M' b = true ∨ Xq7 M' z = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h0]; left; simp
              · rw [restrict_or,h0,Nat.zero_or]; exact hb_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hb_inv
              · rw [restrict_or,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h0]; left; simp
              · rw [restrict_or,h0,Nat.or_zero]; exact ha_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h1,Nat.and_assoc,Nat.and_self]; exact ha_inv
              · rw [restrict_or,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv':∀ w ∈ insert z rest,inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        refine ⟨m',?_,hb'⟩
        simp only [List.length_cons]
        cases hfa:Xq7 M' a <;> cases hfb:Xq7 M' b
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:=hboth_flat hfa hfb
          simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa,hfb,hfz⟩:=htriv
        have hfa':Xq7 M' a = false:=Bool.eq_false_iff.mpr hfa
        have hfb':Xq7 M' b = false:=Bool.eq_false_iff.mpr hfb
        have hfz':Xq7 M' z = false:=Bool.eq_false_iff.mpr hfz
        simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
        · have hinv':∀ w ∈ insert z rest,inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hbm'⟩
        · have hinv':∀ w ∈ insert z rest,inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a',ha',b',hb',hab',z &&& M',hz',hbm'⟩)⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hzeq:z = M ^^^ a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq:Xq7 M' z = Xq7 M' a:=by
        rw [hzeq,Bool.eq_iff_iff,isFlatOn_iff,isFlatOn_iff,restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:=congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have:=congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s:(s.filter (fun w => Xq7 M' w = true)).card ≤
          (rest.filter (fun w => Xq7 M' w = true)).card + (if Xq7 M' a = true then 1 else 0):=by
        rw [hs,Finset.filter_union,Finset.filter_singleton]
        have hu:=Finset.card_union_le (if Xq7 M' a = true then {a} else ∅)
          (rest.filter (fun w => Xq7 M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
      have hcard_s':((insert z rest).filter (fun w => Xq7 M' w = true)).card =
          (rest.filter (fun w => Xq7 M' w = true)).card + (if Xq7 M' a = true then 1 else 0):=by
        rw [Finset.filter_insert,hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa:Xq7 M' a = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv':∀ w ∈ insert z rest,inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
        · have hinv':∀ w ∈ insert z rest,inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
        · have hinv':∀ w ∈ insert z rest,inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hb'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a',ha',z &&& M',hz',hb'⟩)⟩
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
    | zero => simp only [enc,Nat.testBit_zero,List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (Pz:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (Pz.map fun pq => w.testBit pq.1)
def hiOf (Pz:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (Pz.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α:Type} (l:List α) (f:α → Bool) (r:ℕ) :
    (l.map f).getD r false = if h:r < l.length then f l[r] else false:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h:r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (Pz:List (ℕ × ℕ)) (w r:ℕ) :
    (loOf Pz w).testBit r = if h:r < Pz.length then w.testBit Pz[r].1 else false:=by
  rw [loOf,testBit_enc,getD_map_bool]
lemma testBit_hiOf (Pz:List (ℕ × ℕ)) (w r:ℕ) :
    (hiOf Pz w).testBit r = if h:r < Pz.length then w.testBit Pz[r].2 else false:=by
  rw [hiOf,testBit_enc,getD_map_bool]
lemma loOf_and (Pz:List (ℕ × ℕ)) (a b:ℕ):loOf Pz (a &&& b) = loOf Pz a &&& loOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,testBit_loOf,testBit_loOf,testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (Pz:List (ℕ × ℕ)) (a b:ℕ):loOf Pz (a ||| b) = loOf Pz a ||| loOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,testBit_loOf,testBit_loOf,testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (Pz:List (ℕ × ℕ)) (a b:ℕ):hiOf Pz (a &&& b) = hiOf Pz a &&& hiOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,testBit_hiOf,testBit_hiOf,testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (Pz:List (ℕ × ℕ)) (a b:ℕ):hiOf Pz (a ||| b) = hiOf Pz a ||| hiOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,testBit_hiOf,testBit_hiOf,testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M:ℕ} {Pz:List (ℕ × ℕ)} (hM:∀ pq ∈ Pz,M.testBit pq.1 = true) (a:ℕ) :
    loOf Pz (M ^^^ a) = (2 ^ Pz.length - 1) ^^^ loOf Pz a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_loOf,testBit_loOf]
  by_cases hr:r < Pz.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M:ℕ} {Pz:List (ℕ × ℕ)} (hM:∀ pq ∈ Pz,M.testBit pq.2 = true) (a:ℕ) :
    hiOf Pz (M ^^^ a) = (2 ^ Pz.length - 1) ^^^ hiOf Pz a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_hiOf,testBit_hiOf]
  by_cases hr:r < Pz.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M Tz:ℕ) (cells:List ℕ):List (ℕ × ℕ):=
  (cells.filter fun b => M.testBit b && Tz.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !Tz.testBit b).map fun q => (p,q)
lemma valid_mkPairs (M Tz:ℕ) (cells:List ℕ) :
    ∀ pq ∈ mkPairs M Tz cells,
      M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=by
  intro pq hpq
  simp only [mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
  exact ⟨hMp,htp,hMq,htq⟩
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
theorem W.tt_mk:W.tt (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x0:=rfl
theorem W.lo_mk:W.lo (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x1:=rfl
theorem W.hi_mk:W.hi (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x2:=rfl
theorem W.s0_mk:W.s0 (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x3:=rfl
theorem W.s1_mk:W.s1 (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x4:=rfl
theorem W.a_mk:W.a (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x5:=rfl
theorem W.b_mk:W.b (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x6:=rfl
theorem W.c_mk:W.c (((x0,x1),(x2,x3)),((x4,x5),(x6,x7))) = x7:=rfl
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
  | cons x xs ih => simp [ncuts_cons,ih,Nat.or_assoc]
theorem testBit_ncuts (d:Bool) (ws:List W) (r:ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r):=by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons,ih]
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
    rw [brec,ih,List.map_cons,List.contains_cons]
    have hq:Nat.beq z x.tt = (z == x.tt):=rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (Xq21 z:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (memW z ws))
      false (Nat.beq z Xq21))
    false (Nat.beq z 0)
theorem isFreshW_true {Xq21 z:ℕ} {ws:List W} (h0:z ≠ 0) (h1:z ≠ Xq21) (hm:z ∉ ws.map W.tt) :
    isFreshW Xq21 z ws = true:=by
  unfold isFreshW; simp only [brec,memW_eq]
  have b0:Nat.beq z 0 = false:=by
    cases h:Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1:Nat.beq z Xq21 = false:=by
    cases h:Nat.beq z Xq21
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm:(ws.map W.tt).contains z = false:=by
    cases h:(ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def revK (xs acc:List W) (k:List W → Bool):Bool:=
  List.rec (motive:=fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs:List W):∀ acc k,revK xs acc k = k (xs.reverse ++ acc):=by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (Tz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool) (Nat.beq a.tt Tz) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (Tz:ℕ) (ws:List W):isGoalW Tz ws = (ws.map W.tt == [Tz]):=by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (Tz Uz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt Tz) (Nat.beq a.tt Uz))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) Tz) (Nat.beq (Nat.lor a.tt b.tt) Tz))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (Xq21 Tz Uz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt Tz) (Nat.beq a.tt Uz))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt Tz)
           (orB (Nat.beq b.tt Tz)
           (orB (Nat.beq ab Tz)
           (orB (Nat.beq aob Tz)
           (orB (Nat.beq ab Uz)
           (orB (Nat.beq aob Uz)
             (st (Nat.xor Xq21 a.tt) fun na =>
              st (Nat.xor Xq21 b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) Tz)
                (orB (Nat.beq (Nat.lor na b.tt) Tz)
                (orB (Nat.beq (Nat.land a.tt nb) Tz)
                     (Nat.beq (Nat.lor a.tt nb) Tz))))))))))
        (fun c t3 _ => List.rec (motive:=fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt Tz)
             (orB (Nat.beq b.tt Tz)
             (orB (Nat.beq c.tt Tz)
             (orB (Nat.beq (Nat.land ab c.tt) Tz)
             (orB (Nat.beq (Nat.lor aob c.tt) Tz)
             (orB (Nat.beq (Nat.lor ab c.tt) Tz)
             (orB (Nat.beq (Nat.land aob c.tt) Tz)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) Tz)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) Tz)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) Tz)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) Tz)))))))))))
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
def Xq30 (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls z:ℕ) (c:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool) (next ls z c) (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (disjPair mQ c)) chkS)
    (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) mQ))
    chkT
def bOneG (mQ Gz:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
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
            (Xq30 mQ false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨zs1,x⟩,⟨y,zc⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (Xq30 mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨zs1,x⟩,⟨y,zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) mQ))
              (Nat.beq (Nat.land pza Gz) Gz))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (Xq30 mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨zs1,x⟩,⟨y,zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) mQ))
              (Nat.beq (Nat.land pzb Gz) Gz))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive:=fun _ => Bool) false
              (Xq30 mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨zs1,x⟩,⟨y,zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab Gz) Gz))
          (Nat.ble (Nat.succ sz) maxNext)))))
def bOneL (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt:ℕ):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (bOneG mQ Gz d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW Xq21 tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def bOne (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (bOneL Xq21 mQ Gz d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (sa:ℕ) (pre:List W) (rem mid:List W) (pmCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:=fun _ => Bool)
          (Bool.rec (motive:=fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne Xq21 mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne Xq21 mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner Xq21 mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOneG (mQ Gz:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (a:W) (preCut:ℕ) (pre post:List W) (tt pz0:ℕ):Bool:=
  (st (Nat.xor mQ a.lo) fun zlo =>
   st (Nat.xor mQ a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (Xq30 mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨a.s1,a.b⟩,⟨a.a,a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (Xq30 mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨a.s1,a.b⟩,⟨a.a,a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza Gz) Gz))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W) (tt:ℕ):Bool:=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (uOneG mQ Gz d maxNext sz next a preCut pre post tt pz0)
        (isFreshW Xq21 tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def uOne (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W):Bool:=
  st (Nat.xor Xq21 a.tt) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (uOneL Xq21 mQ Gz d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)
def uAux (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne Xq21 mQ Gz d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (Xq21 Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (ws:List W):Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW Tz ws)
        (Bool.rec (motive:=fun _ => Bool)
          (orB (bOuter Xq21 mQ Gz true maxNext sz ls pz next ws ws [] 0)
               (uAux Xq21 mQ Gz true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive:=fun _ => Bool) false (bOuter Xq21 mQ Gz false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) mQ))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (Xq21 Tz Uz mQ Gz:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW Tz ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W Tz Uz ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W Xq21 Tz Uz ws)
            (fun k2 _ => stepF Xq21 Tz mQ Gz (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post:List W):List W:=pre.reverse ++ (mid.reverse ++ post)
def keepChk (mQ:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List W):List St:=
  if chkT then (if Nat.beq (ncuts false c) mQ then [⟨ls,pz,c⟩] else [])
  else if chkS then (if disjPair mQ c then [⟨ls,pz,c⟩] else [])
  else [⟨ls,pz,c⟩]
theorem callChk_eq (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (c:List W) :
    Xq30 mQ chkT chkS next ls pz c = (keepChk mQ chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws):=by
  unfold Xq30 keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) mQ <;> cases disjPair mQ c <;> simp
def kidsBOne (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (r post:List W) (isOr:Bool):List St:=
  let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:=Nat.lor x y
  let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW Xq21 tt ws then [] else
  let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1:=Nat.xor zlo zhi
  let zs0:=Nat.land zlo zs1
  let nw:W:=⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨zs1,x⟩,⟨y,zc⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ mQ then keepChk mQ false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza Gz) Gz && Nat.beq (Nat.lor baseZ sa) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb:=Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb Gz) Gz && Nat.beq (Nat.lor baseZ sb) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab Gz) Gz
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    List W → List W → ℕ → List St
  | [],_,_ => []
  | b :: post,mid,pmCut =>
    let sb:=wsep d b
    let r:=rOfW pre mid post
    kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner Xq21 mQ Gz d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [],_,_ => []
  | a :: rest,pre,preCut =>
    let sa:=wsep d a
    kidsBInner Xq21 mQ Gz d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter Xq21 mQ Gz d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (preCut:ℕ) (r post:List W):List St:=
  let tt:=Nat.xor Xq21 a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:=Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW Xq21 tt ws then [] else
  let zlo:=Nat.xor mQ a.lo
  let zhi:=Nat.xor mQ a.hi
  let zs0:=Nat.land a.hi a.s1
  let nw:W:=⟨⟨⟨tt,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨a.s1,a.b⟩,⟨a.a,a.c⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza Gz) Gz
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [],_,_ => []
  | a :: post,pre,preCut =>
    kidsUOne Xq21 mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU Xq21 mQ Gz d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (Xq21 mQ Gz:ℕ) (nk:ℕ) (st0:St):List St:=
  let sz:=lenW st0.ws
  let maxNext:=Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) mQ then kidsBOuter Xq21 mQ Gz false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter Xq21 mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU Xq21 mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α:Type} (c:Bool) (l:List α) (f:α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):=by
  cases c <;> simp
theorem bOne_eq (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) :
    bOne Xq21 mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool),(if b1 = true then c else false) = (b1 && c):=by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) Gz) Gz
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases isFreshW Xq21 (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            if_bool_any,hd,Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) Gz) Gz
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases isFreshW Xq21 (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            if_bool_any,hd,Bool.and_assoc]
theorem bInner_eq (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    ∀ rem mid pmCut,
      bInner Xq21 mQ Gz d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner Xq21 mQ Gz d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) (bInner Xq21 mQ Gz d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne Xq21 mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne Xq21 mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq,brec,brec,ih,bOne_eq,bOne_eq]
    simp only [kidsBInner,List.any_append]
    cases (kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      bOuter Xq21 mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter Xq21 mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:=fun _ => Bool)
        (bOuter Xq21 mQ Gz d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner Xq21 mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq,brec,ih,bInner_eq]
    simp only [kidsBOuter,List.any_append]
    cases (kidsBInner Xq21 mQ Gz d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (preCut:ℕ) (pre post:List W) :
    uOne Xq21 mQ Gz d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne Xq21 mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool),(if b1 = true then c else false) = (b1 && c):=by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor Xq21 a.tt)
  · simp
  · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) Gz) Gz
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases isFreshW Xq21 (Nat.xor Xq21 a.tt) ws
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,if_bool_any,hd,Bool.and_assoc]
theorem uAux_eq (Xq21 mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      uAux Xq21 mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsU Xq21 mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _ => Bool)
      (uAux Xq21 mQ Gz d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne Xq21 mQ Gz d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec,ih,uOne_eq]
    simp only [kidsU,List.any_append]
    cases (kidsUOne Xq21 mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (Xq21 Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (st0:St) :
    stepF Xq21 Tz mQ Gz nk next st0.ls st0.pz st0.ws =
      (isGoalW Tz st0.ws || (kidsL Xq21 mQ Gz nk st0).any (fun s => next s.ls s.pz s.ws)):=by
  unfold stepF kidsL
  simp only [st_eq,orB_eq,brec,bOuter_eq,uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) mQ <;> simp
def sumC (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (mQ Gz Iz k:ℕ) (l:List W):Bool:=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub Iz (sumC l)) Gz) Gz &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) mQ &&
  (if Nat.beq l.length k then disjPair mQ l else true)
end FastEval
section Soundness
def bitLane (x L:ℕ) (P:ℕ → Prop):Prop:=
  x < 64 ^ L ∧ ∀ l < L,laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
def WWF (M:ℕ) (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:W):Prop:=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf Pz w.tt) ∧ (w.hi = hiOf Pz w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a Lz.length (fun l => w.tt &&& (Lz.getD l (0,0)).1 = 0) ∧
  bitLane w.b Lz.length (fun l => w.tt &&& (Lz.getD l (0,0)).1 = (Lz.getD l (0,0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M:ℕ} {Pz Lz:List (ℕ × ℕ)} {w:W}
theorem WWF.sub (h:WWF M Pz Lz w):w.tt &&& M = w.tt:=h.1
theorem WWF.hlo (h:WWF M Pz Lz w):w.lo = loOf Pz w.tt:=h.2.1
theorem WWF.hhi (h:WWF M Pz Lz w):w.hi = hiOf Pz w.tt:=h.2.2.1
theorem WWF.hs1 (h:WWF M Pz Lz w):w.s1 = w.lo ^^^ w.hi:=h.2.2.2.1
theorem WWF.hs0 (h:WWF M Pz Lz w):w.s0 = w.lo &&& w.s1:=h.2.2.2.2.1
theorem WWF.ha (h:WWF M Pz Lz w):bitLane w.a Lz.length (fun l => w.tt &&& (Lz.getD l (0,0)).1 = 0):=h.2.2.2.2.2.1
theorem WWF.hb (h:WWF M Pz Lz w):bitLane w.b Lz.length (fun l => w.tt &&& (Lz.getD l (0,0)).1 = (Lz.getD l (0,0)).1):=h.2.2.2.2.2.2.1
theorem WWF.hc (h:WWF M Pz Lz w):w.c = w.a ||| w.b:=h.2.2.2.2.2.2.2
end WWFacc
lemma WWF_c_bitLane {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) :
    bitLane w.c Lz.length (fun l => Xq7 (Lz.getD l (0,0)).1 w.tt = true):=by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1,fun l hl => ?_⟩
  rw [hw.hc,laneVal_lor]
  have ⟨ha1,haP⟩:=hw.ha.2 l hl
  have ⟨hb1,hbP⟩:=hw.hb.2 l hl
  obtain ⟨h1,h2⟩:=bit01_or ha1 hb1
  refine ⟨h1,fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    w.s0.testBit r = if h:r < Pz.length then (w.tt.testBit Pz[r].1 && !w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    (w.hi &&& w.s1).testBit r = if h:r < Pz.length then (!w.tt.testBit Pz[r].1 && w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    w.s1.testBit r = if h:r < Pz.length then (w.tt.testBit Pz[r].1 != w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_and {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) :
    let tt:=a.tt &&& b.tt
    let lo:=a.lo &&& b.lo
    let hi:=a.hi &&& b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a ||| b.a
    let xb:=a.b &&& b.b
    WWF M Pz Lz ⟨⟨⟨tt,lo⟩,⟨hi,s0⟩⟩,⟨⟨s1,xa⟩,⟨xb,xa ||| xb⟩⟩⟩:=by
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
  · rw [restrict_and,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,loOf_and]
  · rw [ha.hhi,hb.hhi,hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1,fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
    obtain ⟨h1,h2⟩:=bit01_or u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h,Nat.zero_and]
    · rw [vP h,Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1,fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
    obtain ⟨h1,h2⟩:=bit01_and u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_and,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma WWF_or {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) :
    let tt:=a.tt ||| b.tt
    let lo:=a.lo ||| b.lo
    let hi:=a.hi ||| b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a &&& b.a
    let xb:=a.b ||| b.b
    WWF M Pz Lz ⟨⟨⟨tt,lo⟩,⟨hi,s0⟩⟩,⟨⟨s1,xa⟩,⟨xb,xa ||| xb⟩⟩⟩:=by
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
  · rw [restrict_or,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,loOf_or]
  · rw [ha.hhi,hb.hhi,hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1,fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
    obtain ⟨h1,h2⟩:=bit01_and u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_or,uP (h2 he).1,vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1,fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
    obtain ⟨h1,h2⟩:=bit01_or u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]
    · rw [vP h,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]
lemma WWF_not {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a:W}
    (hM_p:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub:∀ p ∈ Lz,p.1 &&& M = p.1)
    (ha:WWF M Pz Lz a) :
    let mQ:=2 ^ Pz.length - 1
    let lo:=mQ ^^^ a.lo
    let hi:=mQ ^^^ a.hi
    WWF M Pz Lz ⟨⟨⟨M ^^^ a.tt,lo⟩,⟨hi,a.hi &&& a.s1⟩⟩,⟨⟨a.s1,a.b⟩,⟨a.a,a.c⟩⟩⟩:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [W.tt_mk,W.lo_mk,W.hi_mk,W.s0_mk,W.s1_mk,W.a_mk,W.b_mk,W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub:=congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo,loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi,hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ Pz.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1,ha.hlo,ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_loOf,testBit_hiOf]
    by_cases hr:r < Pz.length
    · simp only [hr,↓reduceDIte,decide_true]
      cases a.tt.testBit Pz[r].1 <;> cases a.tt.testBit Pz[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1,fun l hl => ?_⟩
    obtain ⟨h1,hP⟩:=ha.hb.2 l hl
    refine ⟨h1,fun he => ?_⟩
    have hmem:Lz.getD l (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_self]
  · refine ⟨ha.ha.1,fun l hl => ?_⟩
    obtain ⟨h1,hP⟩:=ha.ha.2 l hl
    refine ⟨h1,fun he => ?_⟩
    have hmem:Lz.getD l (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_zero]
  · rw [ha.hc,Nat.or_comm]
lemma flat_binary_closed {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) (isOr:Bool) :
    ∀ l < Lz.length,
      let za:=if isOr then a.a &&& b.a else a.a ||| b.a
      let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
      let zc:=za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l:=by
  intro l hl
  have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
  have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
  rw [ha.hc,hb.hc]
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:=by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q:ℕ) (hp:M.testBit p = true) (hq:M.testBit q = true)
    (a z:ℕ) (hz:z ∈ uopM M a) (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q:=by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  revert hd; simp only [Nat.testBit_xor,hp,hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false):=by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true):=by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {zs:List ℕ} {ws:List W} (hwf:∀ w ∈ ws,WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ Pz.length - 1:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:Tz.testBit Pz[r].1 ≠ Tz.testBit Pz[r].2:=by simp [hpr.2.1,hpr.2.2.2]
    obtain ⟨t,ht,hd⟩:=liveTrace_separates (fun w => w.testBit Pz[r].1 ≠ w.testBit Pz[r].2)
      hgd (bopM_sep M Pz[r].1 Pz[r].2) (uopM_sep M Pz[r].1 Pz[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw,?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hd]
  · simp only [hr,decide_false]
    cases h1:ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws,WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k + 1) :
    ncuts false ws = 2 ^ Pz.length - 1:=by
  have hcard_le:=liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
  have hzeq:zs.length = k:=by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:Tz.testBit Pz[r].1 = true ∧ Tz.testBit Pz[r].2 = false:=⟨hpr.2.1,hpr.2.2.2⟩
    obtain ⟨t,ht,hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
      hgd (bopM_mon M Pz[r].1 Pz[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw,?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr,hd.1,hd.2]
  · simp only [hr,decide_false]
    cases h1:ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M Tz:ℕ} {Pz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false) :
    ∀ (zs:List ℕ) (s:Finset ℕ),liveTrace (bopM M) (uopM M) Tz zs s → s.card = zs.length →
    ∃ R S:Finset ℕ,R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr:r < Pz.length),
        (∃ w ∈ R,w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false) ∨
        (∃ w ∈ S,w.testBit Pz[r].1 = false ∧ w.testBit Pz[r].2 = true):=by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {Tz} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs':s = insert a (insert b rest):=by rw [hs]; ext x; simp
      by_cases hreuse:a ∈ rest ∨ b ∈ rest
      · have hrc:rest.card ≥ zs.length:=by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
            have:=Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have:=Finset.card_insert_le a rest; omega
        have ht_eq:(insert z rest).card = zs.length + 1:=by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr => ?_⟩
        have hpr:=hp _ (List.getElem_mem hr)
        obtain ⟨w,hw,hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
          ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M Pz[r].1 Pz[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M Pz[r].1 Pz[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
          · exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
        · exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
      · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩:=hreuse
        have hsc:s.card = rest.card + 2:=by
          rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
        have ht_eq:(insert z rest).card = zs.length:=by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih (insert z rest) htl ht_eq
        have hsubR:R'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS:S'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR:z ∈ R'
        · have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
          have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)),S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]),?_,fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            · by_cases hwz:w = z
              · subst hwz
                rcases bopM_mon M Pz[r].1 Pz[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a,by simp,h1⟩
                · exact Or.inl ⟨b,by simp,h2⟩
              · exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
            · exact Or.inr ⟨w,hw,hwA⟩
        · by_cases hzS:z ∈ S'
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R',insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS),?_,fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
              · exact Or.inl ⟨w,hw,hw0⟩
              · by_cases hwz:w = z
                · subst hwz
                  rcases bopM_anti M Pz[r].1 Pz[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a,by simp,h1⟩
                  · exact Or.inr ⟨b,by simp,h2⟩
                · exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R',S',hRrest.trans (fun u hu => hs' ▸ by simp [hu]),hSrest.trans (fun u hu => hs' ▸ by simp [hu]),hdisj,hcov⟩
    · have hs':s = insert a rest:=by rw [hs]; ext x; simp
      have ha_nr:a ∉ rest:=by
        intro hm; rw [hs',Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc:s.card = rest.card + 1:=by rw [hs',Finset.card_insert_of_notMem ha_nr]
      have ht_eq:(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq:z = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest,{a},fun u hu => hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr,fun r hr => ?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
        ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M Pz[r].1 Pz[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a,Finset.mem_singleton_self _,?_⟩
        rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
        cases ha1:a.testBit Pz[r].1 <;> cases ha2:a.testBit Pz[r].2 <;> simp_all
      · exact Or.inl ⟨w,hw',hd⟩
lemma suf_eq_m60 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (rest:List W) (hwf:∀ w ∈ rest,WWF M Pz Lz w)
    (R S:Finset ℕ) (r0 sA:ℕ)
    (hR:R ⊆ (rest.map W.tt).toFinset) (hS:S ⊆ (rest.map W.tt).toFinset)
    (hcov:∀ r (hr:r < Pz.length),r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R,u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
      (∃ u ∈ S,u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true))
    (hhi:∀ r,Pz.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ Pz.length - 1) = true:=by
  rw [Nat.beq_eq,lor_eq,lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,Nat.testBit_lor,testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w,hw,?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w,hw,?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
  · simp only [hr,decide_false]
    have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
    have h3:rest.any (fun w => (wsep true w).testBit r) = false:=by
      cases hq:rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1,h2,h3]
lemma disjPairGo_of_split {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} :
    ∀ (ws:List W),(ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M Pz Lz w) →
    ∀ (R S:Finset ℕ) (r0 sA:ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr:r < Pz.length),r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R,u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
        (∃ u ∈ S,u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true)) →
      (∀ r,Pz.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ Pz.length - 1) ws r0 sA = true:=by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0:R = ∅:=Finset.subset_empty.mp (by simpa using hR)
    have hS0:S = ∅:=Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1) = true
    rw [Nat.beq_eq,lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
    by_cases hr:r < Pz.length
    · simp only [hr,decide_true,Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr,decide_false]
      have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr); simp [h1,h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd':w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup:=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest,WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Pz.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Pz.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Pz.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Pz.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1))))) r0 sA = true
    simp only [stT_eq,st_eq,brec]
    by_cases hdone:Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1) = true
    · simp only [hdone,↓reduceIte]
    · simp only [hdone,Bool.false_eq_true,↓reduceIte]
      have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset:=by
        intro A hA u hu
        have hu':=Finset.mem_erase.mp hu
        have hm:=List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1:∀ r,Pz.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false:=by
        intro r hr; have ⟨h1,h2⟩:=hhi r hr
        have hlt:¬ r < Pz.length:=by omega
        rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [h1,h2,hlt]
      have hhi_s1:∀ r,Pz.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false:=by
        intro r hr; have ⟨h1,h2⟩:=hhi r hr
        have hlt:¬ r < Pz.length:=by omega
        rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [h1,h2,hlt]
      have hcov_R:w.tt ∉ S → ∀ r (hr:r < Pz.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt,u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
          (∃ u ∈ S,u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
        · right; left; exact h2
        · by_cases huw:u = w.tt
          · subst huw; left; rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
          · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        · right; right; right; exact ⟨u,hu,hu1,hu2⟩
      have hcov_S:w.tt ∉ R → ∀ r (hr:r < Pz.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R,u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt,u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
        · right; right; left; exact ⟨u,hu,hu1,hu2⟩
        · by_cases huw:u = w.tt
          · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
          · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      by_cases hr1:Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1,↓reduceIte]
        have heq_r:Nat.lor r0 w.s0 = r0:=Nat.beq_eq.mp hr1
        have hcov':∀ r (hr:r < Pz.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt,u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt,u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
          · by_cases huw:u = w.tt
            · subst huw; left; rw [← heq_r,lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
            · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          · by_cases huw:u = w.tt
            · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
            · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1,Bool.false_eq_true,↓reduceIte]
        by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1,↓reduceIte]
          have heq_s:Nat.lor sA (Nat.land w.hi w.s1) = sA:=Nat.beq_eq.mp hs1
          have hcov':∀ r (hr:r < Pz.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt,u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt,u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
            · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
            · right; left; exact h2
            · by_cases huw:u = w.tt
              · subst huw; left; rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
              · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
            · by_cases huw:u = w.tt
              · subst huw; right; left; rw [← heq_s,lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
              · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1,Bool.false_eq_true,↓reduceIte,orB_eq,Bool.or_eq_true]
          by_cases hwS:w.tt ∈ S
          · right
            have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
            have hRrest:R ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf,↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest:S ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf,↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws,WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k) :
    disjPair (2 ^ Pz.length - 1) ws = true:=by
  unfold disjPair; rw [brec]
  by_cases h0:Nat.beq (ncuts false ws) (2 ^ Pz.length - 1) = true
  · simp only [h0,↓reduceIte]
  · simp only [h0,Bool.false_eq_true,↓reduceIte]
    have hcard_le:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
    by_cases htight:zs.length + 1 = k
    · exfalso
      have hcut0:=ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq:zs.length = k:=by omega
      obtain ⟨R,S,hR,hS,hdisj,hcov⟩:=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp,by simp⟩)
lemma reach1W_complete {M Tz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 1) :
    reach1W Tz (M ^^^ Tz) ws = true:=by
  cases zs with
  | nil =>
    obtain ⟨a,rfl,ha⟩:=singleton_list_map hnd h
    simp [reach1W,orB_eq,ha]
  | cons z zs =>
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    change insert z rest = {Tz} at htl
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest = ∅:=by
      have hc:=congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z = Tz:=Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs':(ws.map W.tt).toFinset = {a,b}:=by simpa using hs
      have hlen:ws.length = 2:=by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
      match ws,hlen,hs' with
      | [x,y],_,hs' =>
        have hxy_fs:({x.tt,y.tt}:Finset ℕ) = {a,b}:=by simpa using hs'
        have hxy:(x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):=by
          have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
          have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
          have hne:x.tt ≠ y.tt:=by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W,orB_eq,h1,h2,← he]
        · rcases hz.1 with he | he
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq]; left; rw [h1,h2,Nat.and_comm,← he]
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,lor_eq]; right; rw [h1,h2,Nat.or_comm,← he]
    · have hs':(ws.map W.tt).toFinset = {a}:=by simpa using hs
      obtain ⟨x,rfl,hx⟩:=singleton_list_map hnd hs'
      simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
      have hae:a = M ^^^ z:=by
        have:=congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W,orB_eq,hx,hae]
lemma reach2W_complete {M Tz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hsub:∀ w ∈ ws,w.tt &&& M = w.tt) (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 2) :
    reach2W M Tz (M ^^^ Tz) ws = true:=by
  have hcomp_and_or:∀ a:ℕ,a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M:=by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1:zs.length ≤ 1
  · have hr1:=reach1W_complete hnd h h1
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
  · have hlen2:zs.length = 2:=by omega
    have hcard_ws:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
    match zs,hlen2 with
    | [z1,z2],_ =>
      rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨s2,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
      change insert z2 rest2 = {Tz} at htl
      have hzr2:z2 ∉ rest2:=fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20:rest2 = ∅:=by
        have hc:=congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g:z2 = Tz:=Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1':insert z1 rest1 = A2:=by simpa using hs1
      have hzr1:z1 ∉ rest1:=fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne:ws ≠ []:=by
        intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
        rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
      match ws,hcard_ws,hws_ne with
      | [x],_,_ =>
        have hxfs:({x.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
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
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · exfalso
            have hsub2:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu:u = z1 ∨ u = a:=by simpa using hsub2 (by simp)
            have hv:v = z1 ∨ v = a:=by simpa using hsub2 (by simp)
            have huv_pair:(u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):=by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:Tz = M ^^^ z1:=by
              have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt:x.tt = Tz:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
            simp [reach2W,orB_eq,hxt]
      | [x,y],_,_ =>
        have hndxy:x.tt ≠ y.tt:=by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs:({x.tt,y.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq,xor_eq]
        have hmem_xy:∀ u,u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:=fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
        · have hab_xy:(a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):=by
            have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
          have hz1_op:z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:=by
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h,Nat.and_comm]
              · right; rw [h,Nat.or_comm]
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother:∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩:=hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz:Tz = z1 &&& w ∨ Tz = z1 ||| w:=by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            have habsorb:∀ p q:ℕ,(p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:=fun p q => by
              refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land,Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h,(habsorb x.tt y.tt).1]
            · left; rw [h,(habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
            · right; left; rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
            · left; rw [h,(habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h,(habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:z1 = M ^^^ Tz:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have:=congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy:a = x.tt ∨ a = y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq:z1 = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother:∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩:=hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz:Tz = z1 &&& w ∨ Tz = z1 ||| w:=by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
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
            have hz2_eq:Tz = M ^^^ z1:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat:a = Tz:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x,y,w],_,_ =>
        have hnd3:x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:=by
          have h1:=List.nodup_cons.mp hnd
          have h2:=List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]),fun he => h1.1 (by simp [he]),fun he => h2.1 (by simp [he])⟩
        have h3fs:({x.tt,y.tt,w.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        have hcard3:(A1 ∪ rest1).card = 3:=by
          rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
        · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
          · have hrcard:rest1.card = 1:=by
              have hc2:(insert z1 rest1).card = 2:=by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair:(u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):=by
              have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
              have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
              simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have habc:({a,b,c}:Finset ℕ) = {x.tt,y.tt,w.tt}:=by
              rw [h3fs]; ext q; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
            have ha_nc:a ≠ c:=by
              intro he; subst he
              have:({a,b}:Finset ℕ) ∪ {a} = {a,b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc:b ≠ c:=by
              intro he; subst he
              have:({a,b}:Finset ℕ) ∪ {b} = {a,b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hperm3:(c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):=by
              have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
              have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
              have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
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
            have htz:Tz = z1 &&& c ∨ Tz = z1 ||| c:=by
              rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq]
            have hl3:∀ p q r:ℕ,(p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:=fun p q r => by
              refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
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
            have hc1:(insert z1 rest1).card = 1:=by rw [hs1',Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0:rest1.card = 0:=by omega
            have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1
            have h2:=Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard:rest1.card ≤ 1:=by
            rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
            · have hc2:(insert z1 rest1).card = 2:=by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1:(insert z1 rest1).card = 1:=by rw [hs1',Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _,hc,_ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws:List W) (l:ℕ):ℕ:=(ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {ws:List W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M Pz Lz w)
    {l:ℕ} (hl:l < Lz.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => Xq7 (Lz.getD l (0,0)).1 t = true)).card:=by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd':=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest,WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht:=ih hnd'.2 hwf_r
    have ⟨hc1,hcP⟩:=(WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
    have hnm:w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => Xq7 (Lz.getD l (0,0)).1 t = true):=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf:Xq7 (Lz.getD l (0,0)).1 w.tt = true
    · simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0:laneVal w.c l = 0:=by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf,hc0,Nat.zero_add]; exact iht
def LaneInv (avF:ℕ → Finset ℕ) (Lz:List (ℕ × ℕ)) (k pz:ℕ) (ws:List W):Prop:=
  pz < 64 ^ Lz.length ∧
  ∀ l < Lz.length,
    let M_l:=(Lz.getD l (0,0)).1
    let lb_l:=(Lz.getD l (0,0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u:ℕ,∃ av:Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avF M_l) av ∧
      (∀ w ∈ ws,inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hL_ok:∀ p ∈ Lz,p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1))
    {k pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M Pz Lz w)
    (hinv:LaneInv avF Lz k pz ws)
    (htr:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ k) :
    pz &&& pkG Lz.length = pkG Lz.length:=by
  rw [laneVal_guard_iff Lz.length pz hinv.1]
  intro l hl
  have hmem:Lz.getD l (0,0) ∈ Lz:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have hav_fs:∀ t ∈ (ws.map W.tt).toFinset,inAvailM (Lz.getD l (0,0)).1 av (t &&& (Lz.getD l (0,0)).1):=by
    intro t ht; obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m,hm_le,hb_m⟩:=liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all:=reachAv_build hr_av hb_m
  have hge_lb:(Lz.getD l (0,0)).2 ≤ u + m:=by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc:=sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {Xq21 mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List W} {a b:W} :
    ∀ (l1 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      (c ∈ kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner Xq21 mQ Gz d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:=by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append,kidsBInner,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append,kidsBInner,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {Xq21 mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a b:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (l1 post:List W) (c:St),
      (c ∈ kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne Xq21 mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter Xq21 mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:=by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append,kidsBOuter,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append,kidsBOuter,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
lemma mem_kidsU_app {Xq21 mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      c ∈ kidsUOne Xq21 mQ Gz d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU Xq21 mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut:=by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append,kidsU,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append,kidsU,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2:List W} (hp:l1.Perm l2) (l:ℕ):sumLaneC l1 l = sumLaneC l2 l:=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {k pz:ℕ} {ws r:List W} {a b nw:W} (isOr:Bool)
    (hwf_a:WWF M Pz Lz a) (hwf_b:WWF M Pz Lz b)
    (hnw_tt:nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c:nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop:nw.tt ∈ bopM M a.tt b.tt)
    (hperm:ws.Perm (a :: b :: r))
    (hinv:LaneInv avF Lz (k + 1) pz ws)
    (hge32:∀ l < Lz.length,32 ≤ laneVal pz l)
    (keepA keepB:Bool) :
    let pz0:=(pz + (a.c &&& b.c)) - nw.c
    let pz':=match keepA,keepB with
      | false,false => pz0
      | true,false => pz0 - a.c
      | false,true => pz0 - b.c
      | true,true => (pz0 - a.c) - b.c
    let cws:=match keepA,keepB with
      | false,false => nw :: r
      | true,false => nw :: a :: r
      | false,true => nw :: b :: r
      | true,true => nw :: a :: b :: r
    LaneInv avF Lz k pz' cws ∧
    (pz0 < 64 ^ Lz.length ∧ ∀ l < Lz.length,laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hbc_bl:=WWF_c_bitLane hwf_b
  have habc_lt:a.c &&& b.c < 64 ^ Lz.length:=lt_64_pow_land_left hac_bl.1
  have hzc_lt:nw.c < 64 ^ Lz.length:=by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1:∀ l < Lz.length,laneVal nw.c l ≤ 1:=by
    intro l hl; rw [hnw_c]
    have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
    have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1:∀ l < Lz.length,laneVal (a.c &&& b.c) l ≤ 1:=by
    intro l hl; rw [laneVal_land]
    have h1:=(hac_bl.2 l hl).1; have h2:=(hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd:=laneVal_add_packed Lz.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have:=(hinv.2 l hl).1; have:=habc_le1 l hl; omega)
  have hsub0:=laneVal_sub_packed Lz.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
  have hcl:=flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props:∀ l < Lz.length,laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l:=by
    intro l hl
    rw [hsub0.2 l hl,hadd.2 l hl]
    have h62:=(hinv.2 l hl).1
    have h32:=hge32 l hl
    have hcz:=hzc_le1 l hl
    have hle_cz:laneVal (a.c &&& b.c) l ≤ laneVal nw.c l:=by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane:∀ l (hl:l < Lz.length),
      let M_l:=(Lz.getD l (0,0)).1
      let lb_l:=(Lz.getD l (0,0)).2
      ∃ u':ℕ,∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r),inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l:=by
      simp only [sumLaneC,List.map_cons,List.sum_cons]
    have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
    have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
    by_cases hboth0:laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      · refine ⟨u + 1,av,reachAv_snoc_noop hr_av,?_,?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
          omega
      · refine ⟨u + 1,insert (nw.tt &&& (Lz.getD l (0,0)).1) av,reachAv_snoc_bop hr_av ha' hb' hab' hz',?_,?_⟩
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
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
          omega
    · have hone:laneVal a.c l = 1 ∨ laneVal b.c l = 1:=by omega
      have hz_in:inAvailM (Lz.getD l (0,0)).1 av (nw.tt &&& (Lz.getD l (0,0)).1):=by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h0]; left; simp
            · rw [restrict_or,h0,Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h0]; left; simp
            · rw [restrict_or,h0,Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h1,Nat.and_assoc,Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
      refine ⟨u,av,hr_av,?_,?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel:=(bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_,hsub0.1,fun l hl => ⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
    exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsb:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
    have hsc:sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    have hsab:=laneVal_sub_packed Lz.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
    have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsab.2 l hl,hsa.2 l hl]
    refine ⟨by omega,u',av',hr',hav',?_⟩
    have hsc:sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hL_sub:∀ p ∈ Lz,p.1 &&& M = p.1)
    {k pz:ℕ} {ws r:List W} {a nw:W}
    (hwf_a:WWF M Pz Lz a)
    (hnw_tt:nw.tt = M ^^^ a.tt) (hnw_c:nw.c = a.c)
    (hz_uop:nw.tt ∈ uopM M a.tt)
    (hperm:ws.Perm (a :: r))
    (hinv:LaneInv avF Lz (k + 1) pz ws)
    (hge32:∀ l < Lz.length,32 ≤ laneVal pz l)
    (keepA:Bool) :
    let pz0:=pz - a.c
    let pz':=if keepA then pz0 - a.c else pz0
    let cws:=if keepA then nw :: a :: r else nw :: r
    LaneInv avF Lz k pz' cws ∧
    (pz0 < 64 ^ Lz.length ∧ ∀ l < Lz.length,laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hsub0:=laneVal_sub_packed Lz.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
  have hstep_lane:∀ l (hl:l < Lz.length),
      let M_l:=(Lz.getD l (0,0)).1
      let lb_l:=(Lz.getD l (0,0)).2
      ∃ u':ℕ,∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: r),inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    have hmem:Lz.getD l (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC,List.map_cons,List.sum_cons]
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l:=by
      simp only [sumLaneC,List.map_cons,List.sum_cons,hnw_c]
    have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0:laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
      · refine ⟨u + 1,av,reachAv_snoc_noop hr_av,?_,by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1,insert (nw.tt &&& (Lz.getD l (0,0)).1) av,reachAv_snoc_uop hr_av ha' hz',?_,by omega⟩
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
      have hz_in:inAvailM (Lz.getD l (0,0)).1 av (nw.tt &&& (Lz.getD l (0,0)).1):=by
        rw [hnw_tt,restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0,Nat.xor_zero]
        · left; rw [h1,Nat.xor_self]
      refine ⟨u,av,hr_av,?_,by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_,hsub0.1,fun l hl => ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega,hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
  · refine ⟨hsub0.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega,u',av',hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsa:=laneVal_sub_packed Lz.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
    have h62:=(hinv.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl,hsub0.2 l hl]
    refine ⟨by omega,u',av',hr',hav',?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz,p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1))
    {k ls pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M Pz Lz w)
    (hinv:LaneInv avF Lz (k + 3) pz ws)
    (hpor:livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k + 3) (hng:ws.map W.tt ≠ [Tz]) :
    ∃ c ∈ kidsL M (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2) ⟨ls,pz,ws⟩,
      ∃ zs',zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M Pz Lz w) ∧
        LaneInv avF Lz (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) Tz c.ls zs' (c.ws.map W.tt).toFinset:=by
  have htr:=livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x,rfl,hx⟩:=singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
    have htl_tr:=livePor_to_trace htl_por
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k + 2:=by simp only [List.length_cons] at hle; omega
    have htr_card:=liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32:∀ l < Lz.length,32 ≤ laneVal pz l:=
      (laneVal_guard_iff Lz.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let mQ:=2 ^ Pz.length - 1
    let gd:=pkG Lz.length
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M Pz Lz w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls,cpz,cws⟩ ∈ keepChk mQ chkT chkS cls cpz cws:=by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true,↓reduceIte]
        cases chkS
        · simp
        · have hd:=disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd,mQ]
      · have h0:=ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0,mQ]
    rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem:b_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
      obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
      have hwab:wa ≠ wb:=fun he => hab_tt (congrArg W.tt he)
      have go:∀ {d:Bool} {a b:W} {l0 l1 post:List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt,b.tt}:Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws:List W,(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M Pz Lz w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = mQ) →
          ∃ c ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs',zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M Pz Lz w) ∧
              LaneInv avF Lz (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) Tz c.ls zs' (c.ws.map W.tt).toFinset:=by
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
        have hwf_a:WWF M Pz Lz a:=hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b:WWF M Pz Lz b:=hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r:∀ w ∈ r,WWF M Pz Lz w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props:=Finset.mem_filter.mp hz'
        have hfr:isFreshW M z ws = true:=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b:porOk ls a.tt b.tt z = true:=porOk_of ls a.tt b.tt z hpor_ab
        have hz_op:∃ isOr:Bool,z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt:=by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false,h⟩
          · exact ⟨true,h⟩
        obtain ⟨isOr,hz_eq⟩:=hz_op
        let zlo:=if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi:=if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1:=zlo ^^^ zhi
        let zs0:=zlo &&& zs1
        let za:=if isOr then a.a &&& b.a else a.a ||| b.a
        let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
        let zc:=za ||| zb
        let nw:W:=⟨⟨⟨z,zlo⟩,⟨zhi,zs0⟩⟩,⟨⟨zs1,za⟩,⟨zb,zc⟩⟩⟩
        have hwf_nw:WWF M Pz Lz nw:=by
          cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne:∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt:=by
          intro v
          have hbase:(ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he:v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
            rw [← hbase,← hset]
          simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
          constructor
          · intro hv
            have h1:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
            have h2:v ≠ b.tt:=fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr,h1,h2⟩
          · rintro ⟨hv,h1,h2⟩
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
            cws = (match keepA,keepB with | false,false => nw :: r | true,false => nw :: a :: r | false,true => nw :: b :: r | true,true => nw :: a :: b :: r) ∧
            cpz = (match keepA,keepB with | false,false => pz0 | true,false => pz0 - a.c | false,true => pz0 - b.c | true,true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws,WWF M Pz Lz w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3:=by
          have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
          have hz_na:z ≠ a.tt:=fun he => hout (hset ▸ by simp [he])
          have hz_nb:z ≠ b.tt:=fun he => hout (hset ▸ by simp [he])
          cases hka:keepA <;> cases hkb:keepB
          · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
            have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: r).map W.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
            have hfs_c:((nw :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv,fun h => ha' (h ▸ hv),fun h => hb' (h ▸ hv)⟩
            have hlen_c:(nw :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r,pz0,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
            have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
            have hfs_c:((nw :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2:v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv,fun h => ha' (h ▸ hv),h2⟩)
            have hlen_c:(nw :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
            have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: a :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
            have hfs_c:((nw :: a :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv,h1,fun h => hb' (h ▸ hv)⟩)
            have hlen_c:(nw :: a :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
            have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: a :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
            have hfs_c:((nw :: a :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2:v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
            have hlen_c:(nw :: a :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
        obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
        have hstep_inv':LaneInv avF Lz (k + 2) cpz cws:=by rw [hcws_eq,hcpz_eq]; exact hstep_inv
        have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd:pz0 &&& gd = gd:=by
          rw [laneVal_guard_iff Lz.length pz0 hpz0_lt]
          intro l hl
          have h32c:=(laneVal_guard_iff Lz.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le:laneVal cpz l ≤ laneVal pz0 l:=by
            rw [hcpz_eq]
            have hac_bl:=WWF_c_bitLane hwf_a; have hbc_bl:=WWF_c_bitLane hwf_b
            have h31:∀ j < Lz.length,31 ≤ laneVal pz0 j:=by
              intro j hj
              have hq:laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j:=(hli.2.2 j hj).2
              have:=hge32 j hj
              have:=(WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed Lz.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed Lz.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa:=laneVal_sub_packed Lz.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
              have hsab:=laneVal_sub_packed Lz.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl,hsa.2 l hl]; omega
          omega
        have hcut:ncuts d cws = mQ:=hcut_c cws hnc hwfc hfc
        have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r:=by
          simp [r,ncuts_append,Nat.or_assoc]
        have hbin:⟨z,cpz,cws⟩ ∈ kidsBOne M mQ gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr:=by
          unfold kidsBOne
          have hpor':porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true:=by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hpor_b
          have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true:=by
            simpa [Nat.beq_eq,land_eq,lor_eq,pz0,nw,zc,za,zb] using hpz0_gd
          have hfr':isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true:=by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hfr
          simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
          have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
          have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r:=by
            rw [hbase_cut,lor_eq,Nat.or_comm]; cases d <;> rfl
          have hnw_eq:(⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩,⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩,⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩,⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩:W) = nw:=by
            cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
          have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:=by
            cases isOr <;> simp [hz_eq]
          have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:=by
            cases isOr <;> rfl
          simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r:=by
            cases isOr <;> simpa [zlo,zhi,zs1,zs0,land_eq,lor_eq,xor_eq] using hbase_eq
          rw [hnw_eq,hz_if,hbase_if]
          simp only [List.mem_append]
          cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b:Nat.ble (Nat.sub ws.length 1) (k + 3) = true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b:Nat.beq (wsep d nw ||| ncuts d r) mQ = true:=by simpa [Nat.beq_eq,ncuts_cons] using hcut
            simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) mQ = true:=by
              rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) mQ = true:=by
              rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out:⟨z,cpz,cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0:=by
          have htmp:⟨z,cpz,cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0:=by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z,cpz,cws⟩
            have hrEq:rOfW (l0.reverse ++ []) l1.reverse post = r:=by simp [rOfW,r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t:ws.length = k + 4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List W),(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M Pz Lz w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = mQ:=by
          intro cws hnc hwfc hfc
          have hwr:ws.length ≤ rest.card + 2:=by
            rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
            have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
            have h2:=Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen:cws.length = k + 3:=by
            rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩:=split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0:=ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩:=split_two hwa_in hwb_in hwab
        · obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
        · obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
      have hz_props:=Finset.mem_filter.mp hz
      have hzeq:z = M ^^^ a.tt:=Finset.mem_singleton.mp hz_props.1
      have hws_le:ws.length ≤ k + 3:=by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
        have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr:isFreshW M z ws = true:=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u:porOk1 ls a.tt z = true:=porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
      let r:=l0 ++ post
      have hperm:ws.Perm (a :: r):=by rw [hws]; exact List.perm_middle
      have hnd_ar:((a :: r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr:a.tt ∉ r.map W.tt:=(List.nodup_cons.mp hnd_ar).1
      have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
      have hr_len:ws.length = r.length + 1:=by simpa using hperm.length_eq
      have hwf_a:WWF M Pz Lz a:=hwf a ha_in
      have hwf_r:∀ w ∈ r,WWF M Pz Lz w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw:W:=⟨⟨⟨z,mQ ^^^ a.lo⟩,⟨mQ ^^^ a.hi,a.hi &&& a.s1⟩⟩,⟨⟨a.s1,a.b⟩,⟨a.a,a.c⟩⟩⟩
      have hwf_nw:WWF M Pz Lz nw:=by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne:∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt:=by
        intro v
        have hbase:(ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:=by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he:v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
        simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
        constructor
        · intro hv; have hne:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr,hne⟩
        · rintro ⟨hv,hne⟩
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
        cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
      have hwfc:∀ w ∈ cws,WWF M Pz Lz w:=by
        cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc:(cws.map W.tt).toFinset = insert z rest:=by
        cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv,fun h => ha' (h ▸ hv)⟩
        · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1:v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv,h1⟩)
      have hlen_c:cws.length ≤ k + 3:=by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd:(pz - a.c) &&& gd = gd:=by
        rw [laneVal_guard_iff Lz.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c:=(laneVal_guard_iff Lz.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl:=WWF_c_bitLane hwf_a
          have hsa:=laneVal_sub_packed Lz.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut:ncuts true cws = mQ:=ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut:Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r:=by
        simp [r,ncuts_append]
      have hun:⟨z,cpz,cws⟩ ∈ kidsUOne M mQ gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:=by
        unfold kidsUOne
        have hpor':porOk1 ls a.tt (Nat.xor M a.tt) = true:=by simpa [xor_eq,← hzeq] using hpor_u
        have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
        have hfr':isFreshW M (Nat.xor M a.tt) ws = true:=by simpa [xor_eq,← hzeq] using hfr
        simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
        have hnw_eq:(⟨⟨⟨Nat.xor M a.tt,Nat.xor mQ a.lo⟩,⟨Nat.xor mQ a.hi,Nat.land a.hi a.s1⟩⟩,⟨⟨a.s1,a.b⟩,⟨a.a,a.c⟩⟩⟩:W) = nw:=by
          simp [nw,hzeq]
        have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r:=by
          rw [hbase_cut,lor_eq,Nat.or_comm]; rfl
        rw [hnw_eq,hbase_eq,show Nat.xor M a.tt = z from hzeq.symm]
        cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr hws_le
          have hcut_b:Nat.beq (wsep true nw ||| ncuts true r) mQ = true:=by simpa [Nat.beq_eq,ncuts_cons] using hcut
          simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un:⟨z,cpz,cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws ws [] 0:=by
        have htmp:⟨z,cpz,cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0:=by
          apply mem_kidsU_app l0 [] 0 post ⟨z,cpz,cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap:Nat.beq ws.length (k + 4) = false:=by
        cases hb:Nat.beq ws.length (k + 4)
        · rfl
        · have:=Nat.beq_eq.mp hb; omega
      simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
      exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem noptF_complete {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (hp:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz,p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1)) :
    ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M Pz Lz w) →
      LaneInv avF Lz k pz ws →
      livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x,rfl,hx⟩:=singleton_list_map hnd hpor
    simp [noptF,isGoalW_eq,hx]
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
        change stepF M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ls pz ws = true
        have hst:=stepF_eq M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ⟨ls,pz,ws⟩
        rw [hst,Bool.or_eq_true]
        by_cases hg:ws.map W.tt = [Tz]
        · left; simp [isGoalW_eq,hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,_) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,_) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt:ℕ) (Lz:List (ℕ × ℕ)) :
    bitLane (packFlatA tt Lz) Lz.length (fun l => tt &&& (Lz.getD l (0,0)).1 = 0):=by
  induction Lz with
  | nil => exact ⟨by simp [packFlatA],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit,fun he => ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest:=by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt:ℕ) (Lz:List (ℕ × ℕ)) :
    bitLane (packFlatB tt Lz) Lz.length (fun l => tt &&& (Lz.getD l (0,0)).1 = (Lz.getD l (0,0)).1):=by
  induction Lz with
  | nil => exact ⟨by simp [packFlatB],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit,fun he => ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest:=by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {ws:List W} (hwf:∀ w ∈ ws,WWF M Pz Lz w) (hlen:ws.length ≤ 63) :
    sumC ws < 64 ^ Lz.length ∧
    ∀ l < Lz.length,laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length:=by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _ => ⟨by simp [sumC,sumLaneC,laneVal_eq],by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest,WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl:=WWF_c_bitLane hwf_w
    have hadd:=laneVal_add_packed Lz.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1,fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl,(hl_r l hl).1]
    have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
    exact ⟨rfl,by omega⟩
end Soundness
section CircP
def NM:ℕ:=36
def gMF:ℕ:=68719476735
def gTF:ℕ:=14367465622
lemma hCELL_def:gMF = 2 ^ NM - 1:=by decide +kernel
lemma testBit_CELL (r:ℕ):gMF.testBit r = decide (r < NM):=by
  rw [hCELL_def,Nat.testBit_two_pow_sub_one]
def allCells:List (Fin 6 × Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p:Fin 6 × Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def X_FULL:List (List Bool):=allCells.map oneRow
def INP_ALL:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Xq22 (M:ℕ):Finset ℕ:=(INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k:ℕ):Prop:=¬ build (bopM M) (uopM M) (gTF &&& M) k (Xq22 M)
def checkW (M:ℕ) (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:W):Bool:=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf Pz w.tt) && Nat.beq w.hi (hiOf Pz w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt Lz) && Nat.beq w.b (packFlatB w.tt Lz) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:ℕ):W:=
  let lo:=loOf Pz w
  let hi:=hiOf Pz w
  let s1:=Nat.xor lo hi
  let s0:=Nat.land lo s1
  let a:=packFlatA w Lz
  let b:=packFlatB w Lz
  ⟨⟨⟨w,lo⟩,⟨hi,s0⟩⟩,⟨⟨s1,a⟩,⟨b,Nat.lor a b⟩⟩⟩
def dedupNat:List ℕ → List ℕ → List ℕ
  | [],acc => acc.reverse
  | x :: xs,acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
lemma checkW_WWF {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (h:checkW M Pz Lz w = true):WWF M Pz Lz w:=by
  unfold checkW at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq,lor_eq,xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
  refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt Lz
  · rw [hb]; exact packFlatB_bitLane w.tt Lz
def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W:List (List Bool)) (i:ℕ):ℕ:=enc (W.map fun w => w.getD i false)
theorem getD_map_row (W:List (List Bool)) (i r:ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W:List (List Bool)) (i r:ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false:=by
  rw [beh,testBit_enc,getD_map_row]
theorem row_of_lt {W:List (List Bool)} {r:ℕ} (h:r < W.length):W.getD r [] ∈ W:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W:List (List Bool)} {r:ℕ} (h:W.length ≤ r):W.getD r [] = []:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem getD_step_ne {w:List Bool} {g:Gate} {i:ℕ} (hi:i ≠ w.length) :
    (step w g).getD i false = w.getD i false:=by
  simp only [step,List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w:List Bool} {g:Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false):=by
  simp [step,List.getD_eq_getElem?_getD]
theorem mapstep_row (W:List (List Bool)) (g:Gate) (r:ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h:r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L) (g:Gate) {i:ℕ}
    (hi:i ≠ L):beh (W.map (fun w => step w g)) i = beh W i:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,beh_testBit,mapstep_row]
  by_cases h:r < W.length
  · simp only [h,↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h,↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L) {i:ℕ}
    (hi:L ≤ i):beh W i = 0:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,Nat.zero_testBit]
  by_cases h:r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W:List (List Bool)} (hN:W.length = NM) (i r:ℕ) (hr:NM ≤ r) :
    (beh W i).testBit r = false:=by
  rw [beh_testBit,row_of_ge (by omega)]; rfl
lemma land_CELL {x:ℕ} (hx:∀ r,NM ≤ r → x.testBit r = false):x &&& gMF = x:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land,testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x:ℕ} (hx:∀ r,NM ≤ r → x.testBit r = false):x ||| gMF = gMF:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g:Gate):Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L)
    (hN:W.length = NM) (g:Gate) (z:ℕ)
    (hz:∀ r,(r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,mapstep_row]
  by_cases h:r < W.length
  · simp only [h,↓reduceIte]
    have:=getD_step_eq (w:=W.getD r []) (g:=g)
    rw [hl _ (row_of_lt h)] at this
    rw [this,(hz r).1 (hN ▸ h)]
  · simp only [h,↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length = L)
    (hN:W.length = NM) (av:Finset ℕ) (hinv:∀ i,inAvailM gMF av (beh W i))
    (g:Gate) (hg:okGateN g) :
    ∃ z,(inAvailM gMF av z ∨ (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ z ∈ bopM gMF a b) ∨
        (∃ a ∈ av,z ∈ uopM gMF a)) ∧
      beh (W.map (fun w => step w g)) L = z:=by
  obtain ⟨op,inputs⟩:=g
  obtain ⟨hop,hlen⟩:=hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi:=beh_ltNM hN
  have hmk:∀ r,NM ≤ r → gMF.testBit r = false:=fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk':∀ r,r < NM → gMF.testBit r = true:=fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs,hlen with
  | [],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨gMF,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
    · refine ⟨0,Or.inl (Or.inl rfl),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval],fun _ => by simp⟩
    · refine ⟨gMF,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
  | [i],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],hi i r⟩
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],hi i r⟩
    · refine ⟨gMF ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
          fun hr => by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | [i,j],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j,?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i &&& beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1,Nat.and_comm,land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1,land_CELL (hi i)]; exact hinv i
              · by_cases he:beh W i = beh W j
                · left; rw [he,Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j,?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i ||| beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0,Nat.zero_or]; exact hinv j
            · rw [hi1,Nat.or_comm,lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0,Nat.or_zero]; exact hinv i
              · rw [hj1,lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he:beh W i = beh W j
                · left; rw [he,Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],fun hr => by simp [hi i r hr,hi j r hr]⟩
    · refine ⟨gMF ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
          fun hr => by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | _ :: _ :: _ :: _,h => simp at h
def stepAll (gs:List Gate) (W:List (List Bool)):List (List Bool):=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs:List Gate) :
    ∀ W,stepAll gs W = W.map (fun w => gs.foldl step w):=by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih,List.map_map]; rfl
theorem to_buildM (gs:List Gate) (hg:∀ g ∈ gs,okGateN g)
    (ht0:gTF ≠ 0) (ht1:gTF ≠ gMF) :
    ∀ (L:ℕ) (W:List (List Bool)) (av:Finset ℕ),(∀ w ∈ W,w.length = L) → W.length = NM →
      (∀ i,inAvailM gMF av (beh W i)) → ∀ o,beh (stepAll gs W) o = gTF →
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
    obtain ⟨z,hz,hbz⟩:=gate_stepM hl hN av hinv g (hg g (by simp))
    have hl':∀ w ∈ W.map (fun w => step w g),w.length = L + 1:=by
      intro w hw; obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw; simp [step,hl w0 hw0]
    have hN':(W.map (fun w => step w g)).length = NM:=by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
    · have hinv':∀ i,inAvailM gMF av (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv':∀ i,inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv':∀ i,inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a,ha,z,hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len:X_FULL.length = NM:=by decide +kernel
lemma hX_wlen:∀ w ∈ X_FULL,w.length = 12:=by decide +kernel
lemma hTARGET_proper:gTF ≠ 0 ∧ gTF ≠ gMF ∧ gTF &&& gMF = gTF:=by decide +kernel
lemma hINP_cov:(List.range 12).all (fun i =>
    let x:=beh X_FULL i
    Nat.beq x 0 || Nat.beq x gMF || (INP_ALL.map (fun u => Nat.land u gMF)).contains x) = true:=by decide +kernel
lemma hGOAL_eq:enc (allCells.map (fun p => (14367465622:ℕ).testBit (6 * p.1.val + p.2.val))) = gTF:=by decide +kernel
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
    · simpa only [swapGateWord,if_pos h] using h
    · simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.true_or]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  by_cases kj:k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h:w.testBit i = w.testBit j
    · simpa only [swapGateWord,if_pos h] using h.symm
    · simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.or_true]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:List (Nat × Nat) → Nat → Nat
  | [],w => w
  | (i,j)::xs,w => swapGateWord i j (permGateWord xs w)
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
  simp only [permGateWord_bit,Nat.testBit_land]
theorem permGateWord_or (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit,Nat.testBit_lor]
theorem permGateWord_xor (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit,Nat.testBit_xor]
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
      refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
        fun e => ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
        ⟨?_,proper pr⟩,?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Xq1 (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (gTF &&& M) k (avMA M A)
def maskList:List ℕ → ℕ → List ℕ
  | [],_ => []
  | x :: xs,am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am:ℕ):List ℕ:=maskList INP_ALL am
theorem subRefute_of_all {M k:ℕ} (h:Xq1 M INP_ALL k):SubRefute M k:=h
def RootFree (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req,r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K:ℕ} {A:List ℕ} (h:RootFree M A K []) :
    Xq1 M A K:=by
  intro hb
  obtain ⟨zs,hle,S,hS,hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def reqIn (M:ℕ) (req:List ℕ) (l:List W):Bool:=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def Xq0 (M Tz:ℕ) (Lz:List (ℕ × ℕ)) (A:List ℕ):List W:=
  let Pz:=mkPairs M Tz (List.range NM)
  let raw:=(A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW Pz Lz)
def checkNodeA (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land gTF M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M Pz Lz) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem Xq9 (xs:List (ℕ × ℕ)) {M M' k:ℕ} {A A':List ℕ}
    (hM:permGateWord xs M = M')
    (hT:permGateWord xs (gTF &&& M) = gTF &&& M')
    (hA:(avMA M A).image (permGateWord xs) = avMA M' A')
    (h:Xq1 M' A' k):Xq1 M A k:=by
  intro hb
  have hb':=permGateWord_build xs M (gTF &&& M) k (avMA M A) hb
  rw [hM,hT,hA] at hb'
  exact h hb'
def checkNodeS (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land gTF M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeA M Tz Uz mQ Gz Iz K Lz inpw A =
      (checkNodeS M Tz Uz mQ Gz Iz K Lz &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M Tz (List.range NM)) Lz) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem dedupNat_mem:∀ (xs acc:List ℕ) (y:ℕ),y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc:=by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc:acc.contains x = true
    · have hx:x ∈ acc:=List.contains_iff_mem.mp hc
      rw [dedupNat,if_pos hc,ih,List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat,if_neg hc,ih,List.mem_cons,List.mem_cons]
      tauto
theorem dedupNat_nodup:∀ (xs acc:List ℕ),acc.Nodup → (dedupNat xs acc).Nodup:=by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc:acc.contains x = true
    · rw [dedupNat,if_pos hc]; exact ih acc h
    · rw [dedupNat,if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx),h⟩)
theorem mkW_tt (Pz Lz:List (ℕ × ℕ)) (w:ℕ):(mkW Pz Lz w).tt = w:=rfl
theorem map_tt_mkW (Pz Lz:List (ℕ × ℕ)) :
    ∀ L:List ℕ,(L.map (mkW Pz Lz)).map W.tt = L:=by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons,ih,mkW_tt]
theorem mkInpwA_tt (M Tz:ℕ) (Lz:List (ℕ × ℕ)) (A:List ℕ) :
    (Xq0 M Tz Lz A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []:=
  map_tt_mkW _ _ _
theorem checkW_mkW {M:ℕ} {Pz Lz:List (ℕ × ℕ)} {y:ℕ} (hy:Nat.land y M = y)
    (h0:Nat.beq y 0 = false) (h1:Nat.beq y M = false) :
    checkW M Pz Lz (mkW Pz Lz y) = true:=by
  have e:checkW M Pz Lz (mkW Pz Lz y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf Pz y) (loOf Pz y) && Nat.beq (hiOf Pz y) (hiOf Pz y) &&
      Nat.beq (Nat.xor (loOf Pz y) (hiOf Pz y)) (Nat.xor (loOf Pz y) (hiOf Pz y)) &&
      Nat.beq (Nat.land (loOf Pz y) (Nat.xor (loOf Pz y) (hiOf Pz y)))
        (Nat.land (loOf Pz y) (Nat.xor (loOf Pz y) (hiOf Pz y))) &&
      Nat.beq (packFlatA y Lz) (packFlatA y Lz) && Nat.beq (packFlatB y Lz) (packFlatB y Lz) &&
      Nat.beq (Nat.lor (packFlatA y Lz) (packFlatB y Lz))
        (Nat.lor (packFlatA y Lz) (packFlatB y Lz))):=rfl
  rw [e,hy,h0,h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M Tz:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ} {w:W}
    (hw:w ∈ Xq0 M Tz Lz A) :
    ∃ x ∈ A,w = mkW (mkPairs M Tz (List.range NM)) Lz (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false:=by
  simp only [Xq0,List.mem_map] at hw
  obtain ⟨y,hy,rfl⟩:=hw
  have h:=(dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
  exact ⟨x,hx,rfl,h0,h1⟩
theorem checkNodeA_mk {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeS M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeA M Tz Uz mQ Gz Iz K Lz (Xq0 M Tz Lz A) A = true:=by
  rw [checkNodeA_eqS,h,Bool.true_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x,_,rfl,h0,h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq,land_eq,Nat.and_assoc,Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((Xq0 M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
        exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x,hx,rfl,_,_⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem bc {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
    ∀ x ∈ a :: l,P x:=Xq19 ha hl
def unpackSwF:ℕ → ℕ → List (ℕ × ℕ)
  | 0,_ => []
  | n + 1,h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64,Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)
abbrev unpackSw (h:ℕ):List (ℕ × ℕ):=unpackSwF 96 h

theorem maskList_sublist:∀ (L:List ℕ) (am:ℕ),(maskList L am).Sublist L
  | [],_ => List.Sublist.slnil
  | x :: xs,am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons₂ x
    · exact (maskList_sublist xs (am / 2)).cons x
lemma inpAll_cell_nodup:(INP_ALL.map (· &&& gMF)).Nodup:=by decide +kernel
def chkKill (Ms Ks K:ℕ) (A:List ℕ):Bool:=
  Nat.beq (Nat.land Ms gMF) Ms && !Nat.beq (Nat.land gTF Ms) 0 &&
  !Nat.beq (Nat.land gTF Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem killP {Ms Ks K m:ℕ} (h:chkKill Ms Ks K (inpA m) = true) (hL:Xq1 Ms (inpA m) Ks) :
    RootFree gMF (inpA m) K (inpA m):=by
  unfold chkKill at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb,ht0b⟩,ht1b⟩,hlenb⟩:=h
  have hsub:Ms &&& gMF = Ms:=Nat.eq_of_beq_eq_true hsubb
  have ht0:gTF &&& Ms ≠ 0:=fun he => by simp [land_eq,he] at ht0b
  have ht1:gTF &&& Ms ≠ Ms:=fun he => by simp [land_eq,he] at ht1b
  have hlen:K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks:=
    Nat.le_of_ble_eq_true hlenb
  have hcm:∀ u:ℕ,(u &&& gMF) &&& Ms = u &&& Ms:=fun u => by
    rw [Nat.and_assoc,Nat.and_comm gMF Ms,hsub]
  intro zs S hzs hS hreq hpor
  have htr:=livePor_to_trace hpor
  have hinv:∀ w ∈ S,inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms):=by
    intro w hw
    have hav:=hS hw
    simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    obtain ⟨⟨u,hu,rfl⟩,_,_⟩:=hav
    rw [hcm u]
    by_cases h0:u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1:u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩),h0,h1⟩))
  obtain ⟨mc,hmc,hb⟩:=liveTrace_proj_submat (M:=gMF) (M':=Ms)
    (Tz:=gTF &&& gMF) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard:((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => Xq7 Ms w = true)).card:=by
    have hsl:(((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& gMF)).Sublist (INP_ALL.map (· &&& gMF)):=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd:=inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f:=(· &&& gMF)),← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hy
    obtain ⟨hu1,hu2⟩:=List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1,(isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK:mc ≤ Ks:=by omega
  have hb2:=build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeA M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz,Xq1 p.1 A (p.2 - 1))
    (hR:∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l),
      ∀ zs:List ℕ,zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req:=by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
    hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz,p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = gTF &&& p.1:=by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub,?_,?_,hp1,?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz,1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l,WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1,fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega,0,avMA (Lz.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0,0)).1 = u &&& (Lz.getD idx (0,0)).1:=by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0,0)).1 = (Lz.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl,ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM,M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg:∃ b < NM,M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩:=hpos
        obtain ⟨q,hq1,hq2,hq3⟩:=hneg
        have hmem:(p,q) ∈ Pz:=by
          simp only [Pz,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F:ℕ:=2 ^ (mkPairs gMF gTF (List.range NM)).length - 1
theorem coverTop {K:ℕ} {masks:List ℕ}
    (hcov:(checkNodeS gMF gTF (Nat.xor gMF gTF) m60F 0 0 K [] &&
      (((Xq0 gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0,Nat.sub 0 (sumC l),l⟩:St))).all
      (fun (s:St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& gMF)))) = true)
    (every:∀ m ∈ masks,RootFree gMF (inpA m) K (inpA m)):Xq1 gMF INP_ALL K:=by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS,hc⟩:=hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req:=[]) (checkNodeA_mk (A:=INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl':=List.mem_filter.mp hl
  have hok:okRoot m60F 0 0 K l = true:=((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub:=List.mem_sublists.mp hl'.1
  have hmem:(⟨0,Nat.sub 0 (sumC l),l⟩:St) ∈
      (((Xq0 gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0,Nat.sub 0 (sumC l),l⟩:St))):=
    List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl'.1,hok⟩,rfl⟩
  obtain ⟨m,hm,he⟩:=List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e:l.map W.tt = (inpA m).map (· &&& gMF):=beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx':=hx
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
    obtain ⟨y,_,hwy,h0,h1⟩:=mem_mkInpwA (hlsub.subset hw)
    have htt:w.tt = y &&& gMF:=by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx',?_,?_⟩
    · rw [htt]; intro hz; rw [land_eq,hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq,hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset,e]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
abbrev root (a:Nat):=RootFree gMF (inpA a) 14 (inpA a)
def cases935:List Nat:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute gMF 14:=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute gMF 14) (C:Circuit) (hF:∀ g ∈ C.gates,okGateN g) (hs:C.size ≤ 14)
    (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6) => (14367465622:ℕ).testBit (6 * u.val + v.val)) C):False:=by
  have hinv:∀ i,inAvailM gMF (Xq22 gMF) (beh X_FULL i):=by
    intro i; by_cases h:i < 12
    · have hm:=List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0:beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1:beh X_FULL i = gMF
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin:beh (stepAll C.gates X_FULL) C.output = gTF:=by
    rw [← hGOAL_eq,beh,stepAll_eq,List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:=build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (Xq22 gMF) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:SubRefute gMF 14) (C:Circuit) (hf:FanInTwo C)
    (_:NestedCover.ReadsBack 12 C)
    (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
      (14367465622:ℕ).testBit (6 * u.val + v.val)) C):15 ≤ C.size:=by
  by_contra h
  exact PEqualNP.Outside.V_meta_125433__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125433__k15_aux
namespace PEqualNP.Outside.V_meta_125433__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E:Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: stepOk (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w,w &&& M=z ∧ stepOk (bopM E) (uopM E) (a.image f) w:=by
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
    ∀ (s:Finset Nat) (f:Nat → Nat),liveTrace (bopM M) (uopM M) t zs s →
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
def Y (j:Nat):Nat:=14367465622+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& gMF=gTF) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=14367465622 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d,y%(68719476736*2^d)=14367465622+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def sFV (Q:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def rFV (Q:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req,r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem subRefuteFrom_of_rootFreeV {M K:ℕ} {A:List ℕ} (h:rFV Q M A K []) :
    sFV Q M A K:=by
  intro hb
  obtain ⟨zs,hle,S,hS,hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def checkNodeAV (Q:Nat) (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land Q M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M Pz Lz) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz,sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    rFV Q M A K req:=by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
    hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz,p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = Q &&& p.1:=by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub,?_,?_,hp1,?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz,1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l,WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1,fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega,0,avMA (Lz.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0,0)).1 = u &&& (Lz.getD idx (0,0)).1:=by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0,0)).1 = (Lz.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl,ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM,M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg:∃ b < NM,M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩:=hpos
        obtain ⟨q,hq1,hq2,hq3⟩:=hneg
        have hmem:(p,q) ∈ Pz:=by
          simp only [Pz,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
  have h1:=noptF_complete (avF:=fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (Iz - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal,← hm60,← hguard] at h1
  have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub Iz (sumC l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
  change !noptF M Tz Uz mQ Gz K 0 (Iz - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nilV (M:ℕ) (p:List W → Bool) (L:List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p:=by
  have h:(fun l => reqIn M [] l && p l) = p:=by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatAV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz,sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeV (req:=[]) hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
def Xq15 (Q:Nat) (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land Q M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A =
      (Xq15 Q M Tz Uz mQ Gz Iz K Lz &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M Tz (List.range NM)) Lz) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem checkNodeA_mkV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:Xq15 Q M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeAV Q M Tz Uz mQ Gz Iz K Lz (Xq0 M Tz Lz A) A = true:=by
  rw [checkNodeA_eqSV,h,Bool.true_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x,_,rfl,h0,h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq,land_eq,Nat.and_assoc,Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((Xq0 M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
        exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x,hx,rfl,_,_⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem ePV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (hchk:Xq15 Q M Tz Uz mQ Gz Iz K Lz = true)
    (hL:∀ p ∈ Lz,sFV Q p.1 A (p.2 - 1))
    (hRoots:(((Xq0 M Tz Lz A).sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=
  prove_submatAV (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125433__k15_aux
namespace PEqualNP.Outside.V_meta_125433__k15_aux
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
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>Xq7 m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkill d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkill,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv:∀ w ∈ U.toFinset,inAvailM m (avMA m U) (w &&& m):=by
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
end PEqualNP.Outside.V_meta_125433__k15_aux
namespace PEqualNP.Outside.V_meta_125433__k15_aux
abbrev Entry:=Nat × Nat × List Nat
def validB (M T:Nat) (b:Entry):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ sFV T b.1 b.2.2 b.2.1
def verifyB (M T:Nat) (b:Entry):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(mkPairs m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && Xq15 T m t (m ^^^ t) q 0 0 k [] &&
 (((Xq0 m t [] b.2.2).sublists.filter (okRoot q 0 0 k)).map
   (fun l => (⟨0,Nat.sub 0 (sumC l),l⟩:St))).all (fun (s:St)=> !noptF m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:Entry} (h:verifyB M T b=true):validB M T b:=by
 simp only [verifyB,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,ePV hk Nz hv⟩
def evB (b:Entry) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (Xq7 b.1)).length)) &&
 words.all (fun x=>Xq7 b.1 x || b.2.2.contains (x &&& b.1))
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
  have eq: (xs.filter (Xq7 b.1)).toFinset=xs.toFinset.filter (fun w=>Xq7 b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (Xq7 b.1))
  change (xs.filter (Xq7 b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=liveTrace_proj_submat hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (build_mono hv (by omega))
inductive TreeB where
| leaf:Entry → TreeB
| bZ:Nat → TreeB → TreeB → TreeB
def Xq12 (M T:Nat):TreeB → Bool
| .leaf b => verifyB M T b
| .bZ _ l r => Xq12 M T l && Xq12 M T r
def Xq25 (x:Nat):TreeB → Entry
| .leaf b => b
| .bZ n l r => if x < Nat.shiftLeft 1 n then Xq25 x l else Xq25 x r
lemma goodPick {M T} (t:TreeB) (x:Nat) (h:Xq12 M T t=true):validB M T (Xq25 x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | bZ a l r il ir =>
  simp only [Xq12,Bool.and_eq_true] at h
  simp only [Xq25];split
  · exact il h.1
  · exact ir h.2
def listB:TreeB → List Entry
 | .leaf x => [x]
 | .bZ _ a b => listB a ++ listB b
def packB (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def Xq13 (f:Nat → List W → Bool) (Xq21 Tz Uz mQ Gz:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW Tz ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W Tz Uz ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W Xq21 Tz Uz ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (stepF Xq21 Tz mQ Gz (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (hp:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz,p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1)) :
    ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M Pz Lz w) →
      LaneInv avF Lz k pz ws →
      livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      Xq13 f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x,rfl,hx⟩:=singleton_list_map hnd hpor
    simp [Xq13,isGoalW_eq,hx]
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
        change Bool.rec (motive:=fun _=>Bool) (stepF M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (Xq13 f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (livePor_to_trace hpor) hle]
        dsimp only
        have hst:=stepF_eq M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (Xq13 f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ⟨ls,pz,ws⟩
        rw [hst,Bool.or_eq_true]
        by_cases hg:ws.map W.tt = [Tz]
        · left; simp [isGoalW_eq,hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz,sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !Xq13 f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    rFV Q M A K req:=by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
    hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz,M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz,p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = Q &&& p.1:=by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub,?_,?_,hp1,?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz,1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l,WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1,fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0,0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega,0,avMA (Lz.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0,0)).1 = u &&& (Lz.getD idx (0,0)).1:=by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0,0)).1 = (Lz.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl,ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM,M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg:∃ b < NM,M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩:=hpos
        obtain ⟨q,hq1,hq2,hq3⟩:=hneg
        have hmem:(p,q) ∈ Pz:=by
          simp only [Pz,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
  have h1:=vetoF_complete (avF:=fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (Iz - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal,← hm60,← hguard] at h1
  have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub Iz (sumC l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
  change !Xq13 f M Tz Uz mQ Gz K 0 (Iz - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz,sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !Xq13 f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeVX (req:=[]) safe hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
theorem ePX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:Xq15 Q M Tz Uz mQ Gz Iz K Lz = true)
    (hL:∀ p ∈ Lz,sFV Q p.1 A (p.2 - 1))
    (hRoots:(((Xq0 M Tz Lz A).sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !Xq13 f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=
  prove_submatAVX safe (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125433__k15_aux
namespace PEqualNP.Outside.V_meta_125433__k15_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (14≤b.2.2+(U.toFinset.filter (fun w=>Xq7 b.1 w=true)).card)
abbrev qa0:List Nat:=[15,3840,61440,4369,8738,17476,34952]
abbrev qa1:List Nat:=[240,3840,61440,4369,8738,17476,34952]
abbrev qa2:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev qa3:List Nat:=[15,3840,61440,4369,17476,34952]
abbrev qa4:List Nat:=[240,3840,273,546,1092,2184]
abbrev qa5:List Nat:=[7,448,3584,585,1170]
abbrev qa6:List Nat:=[31,31744,1015808,33825,67650,135300,270600]
abbrev qa7:List Nat:=[56,448,73,146,292]
abbrev qa8:List Nat:=[7,448,73,146,292]
abbrev qa9:List Nat:=[7,448,3584,585,1170,2340]
abbrev qa10:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
abbrev qa11:List Nat:=[15,3840,273,546,1092,2184]
abbrev qa12:List Nat:=[15,3840,273,1092,2184]
abbrev qa13:List Nat:=[56,448,3584,585,1170,2340]
abbrev qa14:List Nat:=[15,3840,61440,983040,69905,139810,279620,559240]
abbrev qa15:List Nat:=[31,31744,1015808,33825,67650,135300,270600,541200]
abbrev qa16:List Nat:=[15,3840,61440,983040,69905,279620,559240]
abbrev qa17:List Nat:=[15,3840,61440,4369,8738,34952]
abbrev qa18:List Nat:=[31,31744,1015808,33825,67650,270600,541200]
abbrev qa19:List Nat:=[7,448,73,146]
abbrev qa20:List Nat:=[7,448,73,292]
abbrev qa21:List Nat:=[7,56,448,73,146,292]
abbrev qa22:List Nat:=[12,48,21,42]
abbrev qa23:List Nat:=[15,240,61440,983040,69905,139810,279620,559240]
abbrev qa24:List Nat:=[56,448,73,146]
abbrev qa25:List Nat:=[7,56,73,146]
abbrev qa26:List Nat:=[7,56,448,585,2340]
abbrev qa27:List Nat:=[7,56,3584,585,2340]
abbrev qa28:List Nat:=[7,448,3584,28672,4681,18724]
abbrev qa29:List Nat:=[240,3840,61440,4369,17476,34952]
abbrev qa30:List Nat:=[15,240,273,546,1092,2184]
abbrev qa31:List Nat:=[15,3840,273,546,1092]
abbrev qa32:List Nat:=[7,448,3584,585,2340]
abbrev qa33:List Nat:=[15,3840,61440,983040,69905,139810,279620]
abbrev qa34:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa35:List Nat:=[31,31744,1015808,33825,135300,270600,541200]
abbrev qa36:List Nat:=[7,56,448,3584,585,1170,2340]
abbrev qa37:List Nat:=[15,240,3840,61440,4369,8738,17476,34952]
abbrev qa38:List Nat:=[15,240,273,546,1092]
abbrev qa39:List Nat:=[15,240,61440,4369,8738,17476]
abbrev qa40:List Nat:=[15,240,61440,983040,69905,279620,559240]
abbrev qa41:List Nat:=[15,3840,546,1092,2184]
abbrev qa42:List Nat:=[15,240,61440,8738,17476,34952]
abbrev qa43:List Nat:=[15,240,61440,4369,17476,34952]
abbrev qa44:List Nat:=[31,992,1015808,33825,135300,270600,541200]
abbrev qa45:List Nat:=[240,3840,273,546,1092]
abbrev qa46:List Nat:=[31,31744,1057,2114,4228,8456]
abbrev qa47:List Nat:=[992,31744,1015808,33825,67650,270600,541200]
abbrev qa48:List Nat:=[15,3840,61440,983040,69905,139810,559240]
abbrev qa49:List Nat:=[7,56,448,585,1170,2340]
abbrev qa50:List Nat:=[15,240,3840,4369,8738,17476,34952]
abbrev qa51:List Nat:=[992,31744,1015808,33825,67650,135300,270600,541200]
abbrev qa52:List Nat:=[992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
abbrev qa53:List Nat:=[15,240,61440,4369,8738,17476,34952]
abbrev qa54:List Nat:=[7,56,3584,28672,4681,9362,18724]
abbrev qa55:List Nat:=[11,4353,34824,45056]
abbrev qa56:List Nat:=[2816,4353,8706,45056]
abbrev qa57:List Nat:=[31,992,1015808,32505856,1040187392,34636833,69273666,138547332,277094664,554189328]
abbrev qa58:List Nat:=[240,3840,61440,983040,69905,139810,279620]
abbrev qa59:List Nat:=[15,240,3840,983040,69905,279620,559240]
abbrev qa60:List Nat:=[31,992,31744,32505856,1040187392,34636833,138547332,277094664,554189328]
abbrev qa61:List Nat:=[63,258048,16515072,1056964608,17043521,34087042,136348168,272696336,545392672]
abbrev qa62:List Nat:=[31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa63:List Nat:=[31,992,1015808,33825,67650,135300,270600]
abbrev qa64:List Nat:=[31,992,31744,1015808,1082401,2164802,4329604,17318416]
abbrev qa65:List Nat:=[31,992,31744,33825,135300,270600,541200]
abbrev qa66:List Nat:=[15,240,3840,61440,139810,279620,559240]
abbrev qa67:List Nat:=[15,240,3840,61440,69905,139810,279620]
abbrev qa68:List Nat:=[31,31744,1015808,32505856,1082401,4329604,8659208,17318416]
abbrev qa69:List Nat:=[31,992,31744,1015808,1082401,4329604,8659208,17318416]
abbrev qa70:List Nat:=[31,992,31744,32505856,2164802,4329604,8659208,17318416]
abbrev qa71:List Nat:=[992,31744,1015808,67650,135300,270600,541200]
abbrev qa72:List Nat:=[63,258048,16515072,1056964608,17043521,34087042,68174084,272696336,545392672]
abbrev qa73:List Nat:=[31,992,31744,32505856,1082401,4329604,8659208,17318416]
abbrev qa74:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa75:List Nat:=[184320,1065220,2130477,2396781,11796480]
abbrev qa76:List Nat:=[63,258048,16515072,1056964608,17043521,34087042,68174084,136348168,272696336]
abbrev qa77:List Nat:=[31,31744,1057,2114,4228,8456,16912]
abbrev qa78:List Nat:=[240,3840,61440,983040,69905,139810,279620,559240]
abbrev qa79:List Nat:=[992,31744,1057,2114,4228,8456,16912]
abbrev qa80:List Nat:=[31,992,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
abbrev qa81:List Nat:=[31,992,31744,1015808,33825,67650,135300,270600,541200]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=8521760
abbrev qn2:Nat:=34359738367
abbrev qn3:Nat:=33554431
abbrev qn4:Nat:=9223372036854775807
abbrev qn5:Nat:=34905131040
abbrev qn6:Nat:=1073741823
abbrev qn7:Nat:=545392672
abbrev qn8:Nat:=18446744073709551615
abbrev qn9:Nat:=68719476735
abbrev qn10:Nat:=633825300114114700748351602687
abbrev qn11:Nat:=2233928386592
abbrev qn12:Nat:=1152921504606846975
abbrev qn13:Nat:=462127190
abbrev qn14:Nat:=4294967295
abbrev qn15:Nat:=1056964608
abbrev qn16:Nat:=67645734912
abbrev qn17:Nat:=69810262081
abbrev qn18:Nat:=139620524162
abbrev qn19:Nat:=279241048324
abbrev qn20:Nat:=558482096648
abbrev qn21:Nat:=1116964193296
abbrev qn22:Nat:=1090785345
abbrev qn23:Nat:=2181570690
abbrev qn24:Nat:=4363141380
abbrev qn25:Nat:=8726282760
abbrev qn26:Nat:=17452565520
abbrev qn27:Nat:=79228162514264337593543950335
abbrev qn28:Nat:=142971416741920
abbrev qn29:Nat:=1267650600228229401496703205375
abbrev qn30:Nat:=68719476799
abbrev qn31:Nat:=137438957504
abbrev qn32:Nat:=274878164992
abbrev qn33:Nat:=549772328960
abbrev qn34:Nat:=1100568592384
abbrev qn35:Nat:=2266668990464
abbrev qn36:Nat:=18014398509481983
abbrev qn37:Nat:=64356331520
abbrev qn38:Nat:=9824920946709367261104160
abbrev qn39:Nat:=36028797018963967
abbrev qn40:Nat:=22835963083295358096932575511191922182123945983
abbrev qn41:Nat:=3369993333393829974333376885877453834204643052817571560137951281151
abbrev qn42:Nat:=2475880078570760549798248447
abbrev qn43:Nat:=91343852333181432387730302044767688728495783935
abbrev qn44:Nat:=1427247692705959881058285969449495136382746623
abbrev qn45:Nat:=10438903565699500284991780
def cvC (d:Nat) (U:List Nat) (L:List CellC):Bool:=
 L.all (chkC d U) && (List.range (2^d)).all (fun j=>L.any (fun b=>Y j &&& b.1 == b.2.1))
lemma Xq8 {d:Nat} {U:List Nat} {L:List CellC}
 (h:cvC d U L=true) (hs:∀b∈L,V b.1 b.2.1 U b.2.2):
 ∀j∈List.range (2^d),Cut d j U:=by
 simp only [cvC,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
 intro j hj
 obtain ⟨b,hb,eq⟩:=h.2 j hj
 have ok:=h.1 b hb
 apply vcut (m:=b.1) (k:=b.2.2)
 · unfold vkill;rw [eq];exact ok
 · rw [eq];exact hs b hb
lemma Yv (i:Nat) {M T M' T' k} {A A'} (h:V M' T' A' k) (e:vt i M M' T T' A A'=true):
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
 k≤((ws.map W.tt).filter (Xq7 m)).length ∧
 (ws.map W.tt).all (fun x=>Xq7 m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (allowedB x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [st_eq,land_eq] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=Xq7 m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [orB_eq,Xq7]
   rw [hh,allowedBeq] at h
   cases hf:Xq7 m w.tt with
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
   (let b:=Xq25 x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma Xq10 {M T} {t:TreeB} (key:Nat → List W → Nat) (h:Xq12 M T t=true):
 Safe M T (speedB t key):=by
 intro k ws zs nd tr hl
 unfold speedB
 rw [st_eq]
 cases Nat.beq (key k ws) 0
 · let b:=Xq25 (key k ws) t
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
def Xq11 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packB (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
abbrev us2047:List Nat:=[63,4032,258048,16515072,qn15,qn16,qn17,qn18,qn19,qn20,qn21]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z0:V 15 6 [12,5] 3:=ePV (Q:=6) (M:=15) (A:=[12,5]) (K:=3) (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z4:V 511 212 qa24 7:=ePV (Q:=212) (M:=511) (A:=qa24) (K:=7) (Tz:=212) (Uz:=299) (mQ:=qn0) (Gz:=133152) (Iz:=145635) (Lz:=[(325,4),(54,4),(390,4)]) (by decide +kernel) (bc (Yv 0x82204183 z0 (by decide +kernel)) (bc (Yv 0x82081144103 z0 (by decide +kernel)) (bc (Yv 0x820812041c3 z0 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z9:V 15 6 [3,5] 3:=ePV (Q:=6) (M:=15) (A:=[3,5]) (K:=3) (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z11:V 511 140 qa19 7:=ePV (Q:=140) (M:=511) (A:=qa19) (K:=7) (Tz:=140) (Uz:=371) (mQ:=262143) (Gz:=32) (Iz:=35) (Lz:=[(45,4)]) (by decide +kernel) (bc (Yv 0x144143142 z9 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z17:V 63 54 [3,12,21] 4:=ePV (Q:=54) (M:=63) (A:=[3,12,21]) (K:=4) (Tz:=54) (Uz:=9) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z19:V 511 350 qa25 7:=ePV (Q:=350) (M:=511) (A:=qa25) (K:=7) (Tz:=350) (Uz:=161) (mQ:=262143) (Gz:=2080) (Iz:=2211) (Lz:=[(432,4),(365,5)]) (by decide +kernel) (bc (Yv 0x2021c1144103 z0 (by decide +kernel)) (bc (Yv 0x206204082185203 z17 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z26:V 4095 980 [7,56,3584,585,1170] 8:=ePV (Q:=980) (M:=4095) (A:=[7,56,3584,585,1170]) (K:=8) (Tz:=980) (Uz:=3115) (mQ:=qn9) (Gz:=2080) (Iz:=2275) (Lz:=[(2885,5),(438,5)]) (by decide +kernel) (bc (Yv 0x2062c4082185243 z17 (by decide +kernel)) (bc (Yv 0x2062040821c51c31c1 z17 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z30:V 63 18 [3,12,21] 4:=ePV (Q:=18) (M:=63) (A:=[3,12,21]) (K:=4) (Tz:=18) (Uz:=45) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z35:V 511 225 qa25 6:=ePV (Q:=225) (M:=511) (A:=qa25) (K:=6) (Tz:=225) (Uz:=286) (mQ:=qn0) (Gz:=2080) (Iz:=2210) (Lz:=[(360,4),(432,4)]) (by decide +kernel) (bc (Yv 0x204183142201 z9 (by decide +kernel)) (bc (Yv 0x2041c3142101 z9 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z38:V 4095 1697 [7,56,448,585,1170] 8:=ePV (Q:=1697) (M:=4095) (A:=[7,56,448,585,1170]) (K:=8) (Tz:=1697) (Uz:=2398) (mQ:=qn2) (Gz:=qn1) (Iz:=8788259) (Lz:=[(2920,5),(3120,4),(3647,7),(4088,7)]) (by decide +kernel) (bc (Yv 0x2c62042c2245183201 z30 (by decide +kernel)) (bc (Yv 0x2c4283142101 z9 (by decide +kernel)) (bc (Yv 0x2c9288247 z35 (by decide +kernel)) (bc (Yv 0x2c92482870c52c3282241 z35 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z40:V 4095 1120 [56,448,3584,585,1170] 6:=ePV (Q:=1120) (M:=4095) (A:=[56,448,3584,585,1170]) (K:=6) (Tz:=1120) (Uz:=2975) (mQ:=134217727) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z45:V 15 6 [3,12,5] 3:=ePV (Q:=6) (M:=15) (A:=[3,12,5]) (K:=3) (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z49:V 511 156 [7,56,448,73,146] 6:=ePV (Q:=156) (M:=511) (A:=[7,56,448,73,146]) (K:=6) (Tz:=156) (Uz:=355) (mQ:=qn0) (Gz:=133152) (Iz:=141474) (Lz:=[(45,4),(54,4),(390,4)]) (by decide +kernel) (bc (Yv 0x144082143 z45 (by decide +kernel)) (bc (Yv 0x144082103101 z45 (by decide +kernel)) (bc (Yv 0x2040821c31c1 z45 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z52:V 32767 5344 [56,448,3584,28672,4681,9362] 8:=ePV (Q:=5344) (M:=32767) (A:=[56,448,3584,28672,4681,9362]) (K:=8) (Tz:=5344) (Uz:=27423) (mQ:=1125899906842623) (Gz:=133152) (Iz:=137313) (Lz:=[(32319,7),(4088,7),(29176,7)]) (by decide +kernel) (bc (Yv 0x389307348 z40 (by decide +kernel)) (bc (Yv 0x2c92c62c3247244241288285282 z49 (by decide +kernel)) (bc (Yv 0x3893863833471c4101308345302 z49 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z61:V 4095 1624 [15,240,3840,273,546,1092] 8:=ePV (Q:=1624) (M:=4095) (A:=[15,240,3840,273,546,1092]) (K:=8) (Tz:=1624) (Uz:=2471) (mQ:=qn2) (Gz:=qn7) (Iz:=562448676) (Lz:=[(153,4),(2570,4),(204,4),(3549,7),(3822,7)]) (by decide +kernel) (bc (Yv 0x1c41c2103 z45 (by decide +kernel)) (bc (Yv 0x2c42c22432c1 z45 (by decide +kernel)) (bc (Yv 0x1c41c2183181 z45 (by decide +kernel)) (bc (Yv 0x2c91c60c32c71042882c52c2 z49 (by decide +kernel)) (bc (Yv 0x1c92c60c32c72440412c8285242 z49 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z65:V qn0 222592 qa58 10:=ePV (Q:=222592) (M:=qn0) (A:=qa58) (K:=10) (Tz:=222592) (Uz:=825983) (mQ:=qn42) (Gz:=9150170671482912) (Iz:=9436113504975075) (Lz:=[(48059,7),(905437,7),(921326,7),(908765,9),(978670,9),(768955,9),(65520,9),(987120,9),(1044720,9)]) (by decide +kernel) (bc (Yv 0xc33cc3c91c630a3c710434b308305 z40 (by decide +kernel)) (bc (Yv 0xc33cc4c91c630a40710410238b488405 z40 (by decide +kernel)) (bc (Yv 0xc34c91c60414471c41c2488445 z40 (by decide +kernel)) (bc (Yv 0xc33cc4cf3c91c630a40d3c71041024cb48e4c83c5 z52 (by decide +kernel)) (bc (Yv 0xc34cf3c91c604144d3471c41c248e4c8485 z52 (by decide +kernel)) (bc (Yv 0xc33cc3cf4c91c630a4cd40710434b4ce448445 z52 (by decide +kernel)) (bc (Yv 0x1c41421011832c82462052873cc34a30938b z61 (by decide +kernel)) (bc (Yv 0x1c41421811032c82462852074cc44a48940b z61 (by decide +kernel)) (bc (Yv 0x1c41021811433c83063853474cc40a48944b z61 (by decide +kernel)) Nz))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol2047:root 2047:=extension 2047 6 us2047 (fun w:Nat=>if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn24 then qn19 else if w=qn25 then qn20 else if w=qn26 then qn21 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(3849244901376,2199430103040,7),(2442771824640,2200097783808,7),(3574298836992,2199296933888,7),(3071639814144,2212042375168,7),(2818186579968,68853825536,7),(3023668690944,549756993536,7),(3574285418496,275146473472,7),(3419867910144,1100585500672,7),(2405191004160,2267743657984,7),(3368089288704,2199296147456,7),(2862209826816,2208821149696,7),(2542630338597,2199024566276,7),(3908435148800,3856884957184,8),(2818197327872,2817633157120,8),(3630119993344,3577976324096,8),(3024395354156,824768069636,8),(4188615720960,13292929024,10)]) (by decide +kernel) (bc (Yv 0xa439c1a025c65445857496c7708 z4 (by decide +kernel)) (bc (Yv 0xa439419028c67c47855c94c7488 z4 (by decide +kernel)) (bc (Yv 0xa43981a027466847055c9507588 z4 (by decide +kernel)) (bc (Yv 0xa439819c27466846c58c9807848 z4 (by decide +kernel)) (bc (Yv 0xa469c59044433c23017496c8607 z11 (by decide +kernel)) (bc (Yv 0xa469859c44433823c15c9508547 z11 (by decide +kernel)) (bc (Yv 0xa46a05984443402381749708687 z11 (by decide +kernel)) (bc (Yv 0xa46905a044433024018c9788887 z11 (by decide +kernel)) (bc (Yv 0xa499489074433423015c64c5484 z19 (by decide +kernel)) (bc (Yv 0xa43901a027466047055c9487588 z4 (by decide +kernel)) (bc (Yv 0xa439019c27466046c58c9787848 z4 (by decide +kernel)) (bc (Yv 0xa43901982904a455c9487508 z4 (by decide +kernel)) (bc (Yv 0xa495c68cc4439c754484a3c1a0858588b402 z26 (by decide +kernel)) (bc (Yv 0xa497465cc44390760448a3019c86c554b3c2 z26 (by decide +kernel)) (bc (Yv 0xa497468cc44398768480a381a0870588b402 z26 (by decide +kernel)) (bc (Yv 0xa4c74914344698a6874413849cb6c83823c5 z38 (by decide +kernel)) (bc (Yv 0xa447505cc8d444898168d5098113859c26ce54a852746a0370f58b893807 z65 (by decide +kernel)) Nz))))))))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072,qn15,qn16,qn17,qn18,qn19,qn20,qn11]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z83:V 511 157 [56,448,73,292] 7:=ePV (Q:=157) (M:=511) (A:=[56,448,73,292]) (K:=7) (Tz:=157) (Uz:=354) (mQ:=qn0) (Gz:=133152) (Iz:=145635) (Lz:=[(195,4),(54,4),(390,4)]) (by decide +kernel) (bc (Yv 0x440031c2181 z9 (by decide +kernel)) (bc (Yv 0x44102141 z9 (by decide +kernel)) (bc (Yv 0x441c2201 z9 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z85:V 511 318 qa25 4:=ePV (Q:=318) (M:=511) (A:=qa25) (K:=4) (Tz:=318) (Uz:=193) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z87:V 63 37 [7,9,18] 3:=ePV (Q:=37) (M:=63) (A:=[7,9,18]) (K:=3) (Tz:=37) (Uz:=26) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z90:V 4095 2234 qa38 6:=ePV (Q:=2234) (M:=4095) (A:=qa38) (K:=6) (Tz:=2234) (Uz:=1861) (mQ:=qn9) (Gz:=133152) (Iz:=141473) (Lz:=[(3003,5),(3536,4),(3598,4)]) (by decide +kernel) (bc (Yv 0x2c90c31c62c7104248245 z85 (by decide +kernel)) (bc (Yv 0x2c62852041c3182281 z87 (by decide +kernel)) (bc (Yv 0x2c6285244243242241 z87 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z94:V 511 230 qa19 6:=ePV (Q:=230) (M:=511) (A:=qa19) (K:=6) (Tz:=230) (Uz:=281) (mQ:=qn0) (Gz:=2080) (Iz:=2210) (Lz:=[(360,4),(432,4)]) (by decide +kernel) (bc (Yv 0x1420c1204183 z0 (by decide +kernel)) (bc (Yv 0x1421012041c3 z0 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z98:V 65535 30906 qa39 9:=ePV (Q:=30906) (M:=65535) (A:=qa39) (K:=9) (Tz:=30906) (Uz:=34629) (mQ:=qn4) (Gz:=qn1) (Iz:=9054370) (Lz:=[(4095,7),(47883,7),(56784,7),(60942,7)]) (by decide +kernel) (bc (Yv 0x0 z90 (by decide +kernel)) (bc (Yv 0x2c63c90c33c4307245348 z94 (by decide +kernel)) (bc (Yv 0x2c63c91c32843873813c53083c2 z94 (by decide +kernel)) (bc (Yv 0x2c63c90c3284387281245348 z94 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z100:V 4095 1925 qa5 7:=ePV (Q:=1925) (M:=4095) (A:=qa5) (K:=7) (Tz:=1925) (Uz:=2170) (mQ:=qn9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z102:V 4095 1798 qa5 7:=ePV (Q:=1798) (M:=4095) (A:=qa5) (K:=7) (Tz:=1798) (Uz:=2297) (mQ:=qn2) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z105:V 65535 31754 qa2 9:=ePV (Q:=31754) (M:=65535) (A:=qa2) (K:=9) (Tz:=31754) (Uz:=33781) (mQ:=qn4) (Gz:=133152) (Iz:=137313) (Lz:=[(61166,8),(48059,8),(56797,8)]) (by decide +kernel) (bc (Yv 0x1c63cc3c90c31c434a34704134538b388382 z100 (by decide +kernel)) (bc (Yv 0x1c63cc3c90c310430a3c71c534b308 z102 (by decide +kernel)) (bc (Yv 0x1c63cc0c93c310430a00710138b3c8382 z102 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3071:root 3071:=extension 3071 6 us3071 (fun w:Nat=>if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn24 then qn19 else if w=qn25 then qn20 else if w=qn5 then qn11 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(3368076644352,68988043264,7),(1326389919744,138781130752,7),(3435974044800,1099511767168,7),(3436812700800,2199291691136,7),(3435987148800,3298539741184,7),(1326389997568,1307012243456,8),(1744837017600,1658935574528,7),(1535819907072,142002356224,7),(3574285418496,275146473472,7),(1954679881728,1387677089792,7),(3848305606656,549760139264,7),(3908434919424,2207617384448,7),(3917981417472,3298941992960,8),(3368089288704,2268015624192,7),(2024010940445,1113475776532,9),(2024489877533,14361296916,9)]) (by decide +kernel) (bc (Yv 0xa06a45904703742601409448307 z11 (by decide +kernel)) (bc (Yv 0xa069059447036026418897887c7 z11 (by decide +kernel)) (bc (Yv 0xa03a419422862c41c5409447348 z4 (by decide +kernel)) (bc (Yv 0xa06945a447036427412892c7 z11 (by decide +kernel)) (bc (Yv 0xa09948a475834c25c1406345444 z19 (by decide +kernel)) (bc (Yv 0xa0940688c70390730478a6019483457cb642 z26 (by decide +kernel)) (bc (Yv 0xa099089c7583482541886785844 z19 (by decide +kernel)) (bc (Yv 0xa069859447036826418898087c7 z11 (by decide +kernel)) (bc (Yv 0xa06a45984703742681409448387 z11 (by decide +kernel)) (bc (Yv 0xa099c89877036c2681886845804 z19 (by decide +kernel)) (bc (Yv 0xa06a459c45835c25414094483c7 z11 (by decide +kernel)) (bc (Yv 0xa069c5a445835425c18898488c7 z11 (by decide +kernel)) (bc (Yv 0xa099c690ca4358754448a5c17086c560b742 z26 (by decide +kernel)) (bc (Yv 0xa02a439017087496075855c6484 z83 (by decide +kernel)) (bc (Yv 0xa0c8901045889cb84f10354790978d48598a80e482506 z98 (by decide +kernel)) (bc (Yv 0xa0889070c10490578d60998680e68a0829c784f6cb903 z105 (by decide +kernel)) Nz)))))))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072,qn15,qn16,qn17,qn18,qn19,qn21,qn11]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z123:V 511 213 [7,56,73,292] 6:=ePV (Q:=213) (M:=511) (A:=[7,56,73,292]) (K:=6) (Tz:=213) (Uz:=298) (mQ:=qn0) (Gz:=2080) (Iz:=2146) (Lz:=[(390,4),(219,5)]) (by decide +kernel) (bc (Yv 0x1c22011c4 z0 (by decide +kernel)) (bc (Yv 0x1c6044102185003181 z17 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z126:V 4095 1705 qa26 8:=ePV (Q:=1705) (M:=4095) (A:=qa26) (K:=8) (Tz:=1705) (Uz:=2390) (mQ:=qn9) (Gz:=133152) (Iz:=145508) (Lz:=[(3120,4),(4088,7),(1731,5)]) (by decide +kernel) (bc (Yv 0x2822c1104143 z0 (by decide +kernel)) (bc (Yv 0x2881022852c91432c62470c1244 z123 (by decide +kernel)) (bc (Yv 0x2860441c2245003181 z17 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3583:root 3583:=extension 3583 6 us3583 (fun w:Nat=>if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn24 then qn19 else if w=qn26 then qn21 else if w=qn5 then qn11 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(2818186579968,68853825536,7),(755917172736,549756608512,7),(977108729856,700081242112,7),(3908434919424,2207617384448,7),(3909359763456,3307527471104,7),(1718412902400,618882400256,7),(3024395354112,275012255744,7),(767728287744,696859230208,7),(3908420468792,3856880762896,8),(2886229204992,549756477440,7),(3908420468736,1108101693440,7),(1884876963840,10071310336,9),(1884869885952,147505283072,8),(2886922840704,687329124480,8)]) (by decide +kernel) (bc (Yv 0x9c6a459046c37426013c9448307 z11 (by decide +kernel)) (bc (Yv 0x9c39019423c63043455494874c8 z4 (by decide +kernel)) (bc (Yv 0x9c99889478438027c15465054c4 z19 (by decide +kernel)) (bc (Yv 0x9c6a05a448438828c15495885c7 z11 (by decide +kernel)) (bc (Yv 0x9c2a43a018488c98876c5746704 z83 (by decide +kernel)) (bc (Yv 0x9c9a089076c3702601546585484 z19 (by decide +kernel)) (bc (Yv 0x9c6a459846c37426813c9448387 z11 (by decide +kernel)) (bc (Yv 0x9c99089478437827c15464854c4 z19 (by decide +kernel)) (bc (Yv 0x9c93c60cc843a0740410a881a484453cb8c2 z26 (by decide +kernel)) (bc (Yv 0x9c3a419425465c44c53c9447348 z4 (by decide +kernel)) (bc (Yv 0x9c6a45a048438c28813c9448407 z11 (by decide +kernel)) (bc (Yv 0x9c85506cc8449454cd6497c190648e60a782a0758f70b883 z105 (by decide +kernel)) (bc (Yv 0x9cc909a039466ca60770164484b7888827c5 z38 (by decide +kernel)) (bc (Yv 0x9cb2423c56c8a4ca4344674994a6c1344647 z126 (by decide +kernel)) Nz)))))))))))))))
abbrev us3839:List Nat:=[63,4032,258048,16515072,qn15,qn16,qn17,qn18,qn20,qn21,qn11]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z140:V 511 387 qa20 4:=ePV (Q:=387) (M:=511) (A:=qa20) (K:=4) (Tz:=387) (Uz:=124) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z142:V 4095 3083 qa27 6:=ePV (Q:=3083) (M:=4095) (A:=qa27) (K:=6) (Tz:=3083) (Uz:=1012) (mQ:=qn2) (Gz:=32) (Iz:=33) (Lz:=[(4039,5)]) (by decide +kernel) (bc (Yv 0x1c52881842472062c9 z140 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z147:V 511 131 qa20 4:=ePV (Q:=131) (M:=511) (A:=qa20) (K:=4) (Tz:=131) (Uz:=380) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z149:V 4095 1035 qa27 6:=ePV (Q:=1035) (M:=4095) (A:=qa27) (K:=6) (Tz:=1035) (Uz:=3060) (mQ:=qn14) (Gz:=32) (Iz:=33) (Lz:=[(4039,5)]) (by decide +kernel) (bc (Yv 0x1c52882062c9184247 z147 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z152:V qn0 147479 qa40 9:=ePV (Q:=147479) (M:=qn0) (A:=qa40) (K:=9) (Tz:=147479) (Uz:=901096) (mQ:=19342813113834066795298815) (Gz:=133152) (Iz:=141474) (Lz:=[(489328,7),(723899,7),(978446,7)]) (by decide +kernel) (bc (Yv 0x24334c14944644130a10740428238b108485 z40 (by decide +kernel)) (bc (Yv 0x24814544b2c92464cc0c34c724440a z149 (by decide +kernel)) (bc (Yv 0x24834544b2c93c64cc0c344738448a381 z149 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z155:V 4095 1569 [7,56,3584,1170,2340] 6:=ePV (Q:=1569) (M:=4095) (A:=[7,56,3584,1170,2340]) (K:=6) (Tz:=1569) (Uz:=2526) (mQ:=qn14) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z161:V 4095 773 qa41 6:=ePV (Q:=773) (M:=4095) (A:=qa41) (K:=6) (Tz:=773) (Uz:=3322) (mQ:=qn14) (Gz:=133152) (Iz:=137313) (Lz:=[(1911,5),(3003,5),(3549,5)]) (by decide +kernel) (bc (Yv 0x8202144207241206089283 z140 (by decide +kernel)) (bc (Yv 0x82020060c92c3004007241 z147 (by decide +kernel)) (bc (Yv 0x2080022062c90c3184287281 z147 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z163:V 65535 12421 qa42 8:=ePV (Q:=12421) (M:=65535) (A:=qa42) (K:=8) (Tz:=12421) (Uz:=53114) (mQ:=qn39) (Gz:=qn1) (Iz:=8788067) (Lz:=[(30471,5),(48059,7),(56797,7),(65295,7)]) (by decide +kernel) (bc (Yv 0x205008302244307341286089383 z140 (by decide +kernel)) (bc (Yv 0x20710430a30814534b2c93063033cc z155 (by decide +kernel)) (bc (Yv 0x20710430130a28820538208b2c90863c3 z155 (by decide +kernel)) (bc (Yv 0x2052c82462873093cc34a38b z161 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z168:V qn0 147601 qa40 9:=ePV (Q:=147601) (M:=qn0) (A:=qa40) (K:=9) (Tz:=147601) (Uz:=900974) (mQ:=37778931862957161709567) (Gz:=133152) (Iz:=141474) (Lz:=[(489223,7),(978656,7),(721083,7)]) (by decide +kernel) (bc (Yv 0x24334c04944604130a04740428238b308485 z40 (by decide +kernel)) (bc (Yv 0x24314c34944628118a3874844421cb3c84c5 z40 (by decide +kernel)) (bc (Yv 0x494430c71c44c14c8402 z49 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z174:V 65535 24595 qa43 8:=ePV (Q:=24595) (M:=65535) (A:=qa43) (K:=8) (Tz:=24595) (Uz:=40940) (mQ:=qn39) (Gz:=qn1) (Iz:=8788067) (Lz:=[(60942,5),(30583,7),(65295,7),(48059,7)]) (by decide +kernel) (bc (Yv 0x2450483422c60c93c32843c7381 z147 (by decide +kernel)) (bc (Yv 0x24814534b34918638c34734430a z142 (by decide +kernel)) (bc (Yv 0x2452c82862070410823493cc38a30b z161 (by decide +kernel)) (bc (Yv 0x24814534b2c92463cc0c33c724430a z149 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z177:V 4095 331 qa26 6:=ePV (Q:=331) (M:=4095) (A:=qa26) (K:=6) (Tz:=331) (Uz:=3764) (mQ:=qn2) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z179:V qn0 264467 qa59 9:=ePV (Q:=264467) (M:=qn0) (A:=qa59) (K:=9) (Tz:=264467) (Uz:=784108) (mQ:=19342813113834066795298815) (Gz:=2080) (Iz:=2210) (Lz:=[(978446,7),(48059,7)]) (by decide +kernel) (bc (Yv 0x34324c44904638128a4873443c24c8345 z40 (by decide +kernel)) (bc (Yv 0x34b1452483cc2463c90c330a3043c7 z177 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z181:V qn6 213926955 qa60 12:=ePV (Q:=213926955) (M:=qn6) (A:=qa60) (K:=12) (Tz:=213926955) (Uz:=859814868) (mQ:=1606938044258990275541962092341162602522202993782792835301375) (Gz:=qn28) (Iz:=151975866550565) (Lz:=[(235117575,7),(484900878,8),(638176275,8),(935166843,10),(1007646750,9),(935194464,10),(772506359,9),(24895223,10)]) (by decide +kernel) (bc (Yv 0x4082c568b4493066cc3c768464a z142 (by decide +kernel)) (bc (Yv 0x40654c04968344458a6876c14855cb448702 z100 (by decide +kernel)) (bc (Yv 0x4066890434c438a7471013c56483c2 z102 (by decide +kernel)) (bc (Yv 0x40a54e1866924cc61040875410460950d18565148b5cf607713603 z152 (by decide +kernel)) (bc (Yv 0x4092c504168d44a6860826ce48b6c70c370f4cc7084c4750 z163 (by decide +kernel)) (bc (Yv 0x40a18254e2c66924cc40461038875448b2035cf54771360974150d705651 z168 (by decide +kernel)) (bc (Yv 0x40a18668e4cc40810475044b4076cf74940564d z174 (by decide +kernel)) (bc (Yv 0x40e1865522ca4d02c861438c10454f54759330b60d545511609 z179 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3839:root 3839:=extension 3839 6 us3839 (fun w:Nat=>if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn25 then qn20 else if w=qn26 then qn21 else if w=qn5 then qn11 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(1535819907072,142002356224,7),(2611340274048,274878046336,7),(3629247578112,1103806726144,7),(1535819908480,1516391891072,8),(2611350233088,2473902874624,7),(3629260996608,3302835093504,7),(1924622450688,825041616896,7),(3630119780352,2203586658304,7),(3023668690944,549756993536,7),(4187593113660,2486786064404,8),(2652142463360,416611967104,8),(2542620790821,68719607812,7),(4328219996094,13287694486,12)]) (by decide +kernel) (bc (Yv 0x986a059448038827c1689708647 z11 (by decide +kernel)) (bc (Yv 0x983a419422062c41c5389447348 z4 (by decide +kernel)) (bc (Yv 0x986a45a048038c2881389448407 z11 (by decide +kernel)) (bc (Yv 0x98968698c8039476441ca7c1a08705882 z26 (by decide +kernel)) (bc (Yv 0x989948a475034c25c1386345444 z19 (by decide +kernel)) (bc (Yv 0x982a43a018088c98875055c6584 z83 (by decide +kernel)) (bc (Yv 0x989a089c75035825416867056c4 z19 (by decide +kernel)) (bc (Yv 0x986a05a448038828c1689708747 z11 (by decide +kernel)) (bc (Yv 0x986a459c45035c25413894483c7 z11 (by decide +kernel)) (bc (Yv 0x9899c6a0ca43a4710a9c180884588b8c2 z26 (by decide +kernel)) (bc (Yv 0x98b202385808a4ca434468c994a8013447c7 z126 (by decide +kernel)) (bc (Yv 0x986a45904982389448307 z11 (by decide +kernel)) (bc (Yv 0x99120769638c81b082a5438a75944f8de145a1328971898e89d1449d29c86d73cd85c1439509c665598b7da9c1 z181 (by decide +kernel)) Nz))))))))))))))
abbrev us3967:List Nat:=[63,4032,258048,16515072,qn15,qn16,qn17,qn19,qn20,qn21,qn11]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z195:V 32767 24198 qa28 8:=ePV (Q:=24198) (M:=32767) (A:=qa28) (K:=8) (Tz:=24198) (Uz:=8569) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(29183,8)]) (by decide +kernel) (bc (Yv 0x10634c1c904330a38b z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z198:V 32767 22146 qa28 8:=ePV (Q:=22146) (M:=32767) (A:=qa28) (K:=8) (Tz:=22146) (Uz:=10621) (mQ:=qn36) (Gz:=32) (Iz:=32) (Lz:=[(32319,8)]) (by decide +kernel) (bc (Yv 0x10634c04928310438a28734130b348382 z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z201:V 32767 26179 [7,448,3584,28672,9362,18724] 8:=ePV (Q:=26179) (M:=32767) (A:=[7,448,3584,28672,9362,18724]) (K:=8) (Tz:=26179) (Uz:=6588) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(29183,8)]) (by decide +kernel) (bc (Yv 0xc630c18900338a34b z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z204:V 65535 53766 qa3 8:=ePV (Q:=53766) (M:=65535) (A:=qa3) (K:=8) (Tz:=53766) (Uz:=11769) (mQ:=qn12) (Gz:=32) (Iz:=32) (Lz:=[(30583,8)]) (by decide +kernel) (bc (Yv 0x34c24904310430a30730538b388 z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z207:V 65535 55046 qa3 8:=ePV (Q:=55046) (M:=65535) (A:=qa3) (K:=8) (Tz:=55046) (Uz:=10489) (mQ:=qn8) (Gz:=32) (Iz:=32) (Lz:=[(48059,8)]) (by decide +kernel) (bc (Yv 0x34c0492431c43ca1c734130b348 z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z210:V 65535 55072 qa29 8:=ePV (Q:=55072) (M:=65535) (A:=qa29) (K:=8) (Tz:=55072) (Uz:=10463) (mQ:=qn4) (Gz:=32) (Iz:=32) (Lz:=[(48059,8)]) (by decide +kernel) (bc (Yv 0x4634c0492433ca1c734134530b348 z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z216:V 65535 29190 qa3 7:=ePV (Q:=29190) (M:=65535) (A:=qa3) (K:=7) (Tz:=29190) (Uz:=36345) (mQ:=qn12) (Gz:=qn1) (Iz:=9054370) (Lz:=[(1911,5),(45243,5),(48048,5),(3822,5)]) (by decide +kernel) (bc (Yv 0x145248003184287 z147 (by decide +kernel)) (bc (Yv 0x1450483423460c93c3344007301 z147 (by decide +kernel)) (bc (Yv 0x1452483422462c93c32442c7301 z147 (by decide +kernel)) (bc (Yv 0x1452482462c90c3184287281 z147 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z218:V qn0 881158 qa16 10:=ePV (Q:=881158) (M:=qn0) (A:=qa16) (K:=10) (Tz:=881158) (Uz:=167417) (mQ:=qn10) (Gz:=qn11) (Iz:=2372458125409) (Lz:=[(489335,9),(768955,9),(978670,9),(987135,9),(1044735,9),(1048560,9),(65535,8)]) (by decide +kernel) (bc (Yv 0x14544e24844b14440d20740a20648f44948c z195 (by decide +kernel)) (bc (Yv 0x14544e24844b2464cf0c32c93cc24440d3c740a z198 (by decide +kernel)) (bc (Yv 0x14444d24704134a1c64cf2c91c33cc34548e2882824cb z201 (by decide +kernel)) (bc (Yv 0x44e40d4d048f z204 (by decide +kernel)) (bc (Yv 0x44e44a4d04cc40d40948f48b z207 (by decide +kernel)) (bc (Yv 0x14244e24644a1c44d02c84cc10140d20540918348f28748b z210 (by decide +kernel)) (bc (Yv 0x0 z216 (by decide +kernel)) Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3967:root 3967:=extension 3967 6 us3967 (fun w:Nat=>if w=qn22 then qn17 else if w=qn24 then qn19 else if w=qn25 then qn20 else if w=qn26 then qn21 else if w=qn5 then qn11 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(1305988902912,68987920384,7),(977339940864,150458073088,7),(977108729856,700081242112,7),(1326071153856,1100585369728,7),(1305670059219,1168231104658,7),(1535819908480,1516391891072,8),(1512197588352,275146342528,7),(1815059890176,146431541248,7),(1787149418496,687602139136,7),(3436812700800,2199291691136,7),(2954948947968,549756739584,8),(1046902272015,13960486918,10)]) (by decide +kernel) (bc (Yv 0x946a05904343402301649708607 z11 (by decide +kernel)) (bc (Yv 0x9439819c26466846c57c9807848 z4 (by decide +kernel)) (bc (Yv 0x9499889c74c35025417c6805844 z19 (by decide +kernel)) (bc (Yv 0x946905a041c31822817c9788887 z11 (by decide +kernel)) (bc (Yv 0x942903a01189287945a06944 z83 (by decide +kernel)) (bc (Yv 0x9496467cc1c398768480a941a0870588b882 z26 (by decide +kernel)) (bc (Yv 0x946a059841c3282201649708687 z11 (by decide +kernel)) (bc (Yv 0x943a019c27c68848456497076c8 z4 (by decide +kernel)) (bc (Yv 0x949a089c74c35825416467056c4 z19 (by decide +kernel)) (bc (Yv 0x946a05a441c32822c1649708747 z11 (by decide +kernel)) (bc (Yv 0x94c909a439c634a3074413c44cb4885c2545 z38 (by decide +kernel)) (bc (Yv 0x9467d234a4ce9c88543cc55090579130948d98781338b50f z218 (by decide +kernel)) Nz)))))))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072,qn15,qn16,qn18,qn19,qn20,qn21,qn11]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4031:root 4031:=extension 4031 6 us4031 (fun w:Nat=>if w=qn23 then qn18 else if w=qn24 then qn19 else if w=qn25 then qn20 else if w=qn26 then qn21 else if w=qn5 then qn11 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(2405181831360,68719616128,7),(1326389919744,138781130752,7),(1326071153856,1100585369728,7),(1326389997568,1307012243456,8),(2405191004160,2267743657984,7),(1326389920960,1238292758656,8),(1326071230483,207232180242,8),(2442762651840,2200096997504,7),(4118805462720,10071449728,12),(2817509462016,549756207104,7)]) (by decide +kernel) (bc (Yv 0x903a419421862c41c5309447348 z4 (by decide +kernel)) (bc (Yv 0x906a059447838827c1609708647 z11 (by decide +kernel)) (bc (Yv 0x906945a047837c2881189287 z11 (by decide +kernel)) (bc (Yv 0x90960630c78394764434a7c1a0870540b882 z26 (by decide +kernel)) (bc (Yv 0x909948a474834c25c1306345444 z19 (by decide +kernel)) (bc (Yv 0x90c60918378694a6471c17c4a0b708a02885 z38 (by decide +kernel)) (bc (Yv 0x90b302005788a0c40300688994a3413047c7 z126 (by decide +kernel)) (bc (Yv 0x906945a447837c28c11892c7 z11 (by decide +kernel)) (bc (Yv 0x91161630c79b482a5430a75944f8de5c5a1328971890e89d5849d23086d73cd85c8c395094665590b7daa41 z181 (by decide +kernel)) (bc (Yv 0x906a459c44835c25413094483c7 z11 (by decide +kernel)) Nz)))))))))))
abbrev us4063:List Nat:=[qn30,qn31,qn32,qn33,qn34,qn22,qn23,qn24,qn25,qn26,qn5]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4063:root 4063:=extension 4063 6 us4063 (fun w:Nat=>if w=63 then qn30 else if w=4032 then qn31 else if w=258048 then qn32 else if w=16515072 then qn33 else if w=qn15 then qn34 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(2585570476072,77309542400,7),(3595223252992,279441309696,7),(3586499067904,1387408654336,7),(3060173250560,2199023919104,7),(2549063114758,2478196137990,7),(2602750410808,2551210704912,8),(2654289955328,146029019136,7),(2579128000546,2199023394818,7),(3066617298944,558345879552,7),(2647847479424,2199023394944,7),(3108486574095,13960486918,10),(3874469445632,2757775851520,7),(3459965257088,3440537239680,8)]) (by decide +kernel) (bc (Yv 0xa468c5844903a428419894483c7 z11 (by decide +kernel)) (bc (Yv 0xa46885804983402381a09708687 z11 (by decide +kernel)) (bc (Yv 0xa428038419883893c7a056866c4 z83 (by decide +kernel)) (bc (Yv 0xa438c17c29c65c44c5989447348 z4 (by decide +kernel)) (bc (Yv 0xa497c8807983342381906345984 z19 (by decide +kernel)) (bc (Yv 0xa498c688c8439078c410a8c198844540b3c2 z26 (by decide +kernel)) (bc (Yv 0xa468c58449432c22419894483c7 z11 (by decide +kernel)) (bc (Yv 0xa438c17c29069047c5989447348 z4 (by decide +kernel)) (bc (Yv 0xa468c58449c35c25419894483c7 z11 (by decide +kernel)) (bc (Yv 0xa438c17c29462c41c5989447348 z4 (by decide +kernel)) (bc (Yv 0xa467d284a78280e9888143cc30439090579130908d9c781354b80350f z218 (by decide +kernel)) (bc (Yv 0xa498888479c3582541a067056c4 z19 (by decide +kernel)) (bc (Yv 0xa498867cc8039472841caa41a0870564b682 z26 (by decide +kernel)) Nz))))))))))))))
abbrev us4079:List Nat:=[qn30,qn31,qn32,qn33,qn35,qn22,qn23,qn24,qn25,qn26,qn5]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z256:V 63 53 [7,9,18,36] 4:=ePV (Q:=53) (M:=63) (A:=[7,9,18,36]) (K:=4) (Tz:=53) (Uz:=10) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(27,4)]) (by decide +kernel) (bc (Yv 0x102003101 z45 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z260:V 4095 3258 qa30 7:=ePV (Q:=3258) (M:=4095) (A:=qa30) (K:=7) (Tz:=3258) (Uz:=837) (mQ:=qn2) (Gz:=133152) (Iz:=133282) (Lz:=[(3536,5),(3598,5),(1911,7)]) (by decide +kernel) (bc (Yv 0x2042852c62811821c3 z256 (by decide +kernel)) (bc (Yv 0x2442852c6041082243 z256 (by decide +kernel)) (bc (Yv 0x246283007044281108245282 z49 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z262:V 4095 1420 qa12 6:=ePV (Q:=1420) (M:=4095) (A:=qa12) (K:=6) (Tz:=1420) (Uz:=2675) (mQ:=qn2) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z266:V 65535 55380 qa43 8:=ePV (Q:=55380) (M:=65535) (A:=qa43) (K:=8) (Tz:=55380) (Uz:=10155) (mQ:=qn4) (Gz:=2080) (Iz:=2145) (Lz:=[(3549,7),(65295,7)]) (by decide +kernel) (bc (Yv 0x2862c30072c42c11082c52c2 z49 (by decide +kernel)) (bc (Yv 0x24b2052482c20060890c334a3043873c1 z177 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z271:V qn0 451252 qa44 10:=ePV (Q:=451252) (M:=qn0) (A:=qa44) (K:=10) (Tz:=451252) (Uz:=597323) (mQ:=qn29) (Gz:=qn5) (Iz:=37086697698) (Lz:=[(30653,8),(777239,7),(507375,9),(913248,8),(1013790,8),(1014720,8)]) (by decide +kernel) (bc (Yv 0x28930a34b38c0820c31041451c6347308 z260 (by decide +kernel)) (bc (Yv 0x2c628530738828440a3c944b4cc z262 (by decide +kernel)) (bc (Yv 0x2ca28930b34c1861851c730840e3cd44f490 z266 (by decide +kernel)) (bc (Yv 0x2c628c34938318428a3472814053cb4884c2 z100 (by decide +kernel)) (bc (Yv 0x2c630c34938304438a04710140544b4884c2 z100 (by decide +kernel)) (bc (Yv 0x2c630c3493831841ca3471c140544b4884c2 z100 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4079:root 4079:=extension 4079 6 us4079 (fun w:Nat=>if w=63 then qn30 else if w=4032 then qn31 else if w=258048 then qn32 else if w=16515072 then qn33 else if w=qn16 then qn35 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(1443780263976,68853825536,7),(1443310387212,275012124676,7),(1443511762968,344000036880,7),(1924724826112,1099512291328,7),(3861380071424,1662287609856,7),(1924452130816,1374662696960,7),(1512633994240,137707520000,7),(3389064740884,3303098286100,7),(1924827086848,549890162688,7),(1924332826624,1649402454016,8),(1924844130304,1924279959552,8),(3625757900800,2199291822080,7),(3948642828317,14366801940,10)]) (by decide +kernel) (bc (Yv 0xa067456c4903a026c19894483c7 z11 (by decide +kernel)) (bc (Yv 0xa066856c49833823c19099886c7 z11 (by decide +kernel)) (bc (Yv 0xa026c37019883c94079050c6904 z83 (by decide +kernel)) (bc (Yv 0xa037416429c65c44c5989447348 z4 (by decide +kernel)) (bc (Yv 0xa096886c79c3502541a46805844 z19 (by decide +kernel)) (bc (Yv 0xa096487079833424019c64c5584 z19 (by decide +kernel)) (bc (Yv 0xa067457049432c2281989448407 z11 (by decide +kernel)) (bc (Yv 0xa09688707a43802881906a45a44 z19 (by decide +kernel)) (bc (Yv 0xa067456c49c35c25419894483c7 z11 (by decide +kernel)) (bc (Yv 0xa0b6026456c898c3033463c99ca4814c4547 z126 (by decide +kernel)) (bc (Yv 0xa0960674c6c398730444a3c19c84855cb542 z26 (by decide +kernel)) (bc (Yv 0xa06745704a438c2881989448407 z11 (by decide +kernel)) (bc (Yv 0xa0c60b68d6ce70f9029c748650854958aa51790812853894 z271 (by decide +kernel)) Nz))))))))))))))
abbrev us4087:List Nat:=[qn30,qn31,qn32,qn34,qn35,qn22,qn23,qn24,qn25,qn26,qn5]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z286:V 63 30 [56,9,18] 4:=ePV (Q:=30) (M:=63) (A:=[56,9,18]) (K:=4) (Tz:=30) (Uz:=33) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z291:V 4095 877 qa45 8:=ePV (Q:=877) (M:=4095) (A:=qa45) (K:=8) (Tz:=877) (Uz:=3218) (mQ:=qn2) (Gz:=qn1) (Iz:=8788259) (Lz:=[(238,5),(2570,4),(3003,7),(3822,7)]) (by decide +kernel) (bc (Yv 0xc30410c21c61c4185 z286 (by decide +kernel)) (bc (Yv 0xc20c12c4243 z0 (by decide +kernel)) (bc (Yv 0xc60490031c41c71012c5248 z94 (by decide +kernel)) (bc (Yv 0xc60492c42472811c52c8242 z94 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z294:V 511 382 qa24 5:=ePV (Q:=382) (M:=511) (A:=qa24) (K:=5) (Tz:=382) (Uz:=129) (mQ:=16383) (Gz:=32) (Iz:=32) (Lz:=[(455,5)]) (by decide +kernel) (bc (Yv 0x860042051831c1 z17 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z299:V 4095 2797 qa45 7:=ePV (Q:=2797) (M:=4095) (A:=qa45) (K:=7) (Tz:=2797) (Uz:=1298) (mQ:=qn14) (Gz:=133152) (Iz:=141474) (Lz:=[(187,5),(2827,5),(3598,5)]) (by decide +kernel) (bc (Yv 0xc60440021c50031c1 z17 (by decide +kernel)) (bc (Yv 0xc60440022c5243201 z17 (by decide +kernel)) (bc (Yv 0xc60440822c5243281 z17 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z302:V 511 425 qa19 6:=ePV (Q:=425) (M:=511) (A:=qa19) (K:=6) (Tz:=425) (Uz:=86) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(365,5)]) (by decide +kernel) (bc (Yv 0x84202085003181 z17 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z307:V 4095 2489 qa5 7:=ePV (Q:=2489) (M:=4095) (A:=qa5) (K:=7) (Tz:=2489) (Uz:=1606) (mQ:=qn2) (Gz:=2080) (Iz:=2210) (Lz:=[(365,5),(2605,5)]) (by decide +kernel) (bc (Yv 0x84202085003181 z17 (by decide +kernel)) (bc (Yv 0x842c2085003241 z17 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z309:V 65535 44753 qa2 9:=ePV (Q:=44753) (M:=65535) (A:=qa2) (K:=9) (Tz:=44753) (Uz:=20782) (mQ:=qn4) (Gz:=qn7) (Iz:=562702435) (Lz:=[(61152,6),(65520,8),(3003,7),(45243,7),(56797,8)]) (by decide +kernel) (bc (Yv 0x1c33c92c61823882852c1347244 z294 (by decide +kernel)) (bc (Yv 0x1c41421011833cc34a30938b3c8346305387 z299 (by decide +kernel)) (bc (Yv 0x1c61c51c41c32c92482c7 z302 (by decide +kernel)) (bc (Yv 0x1c61c51c41c33c9348307 z302 (by decide +kernel)) (bc (Yv 0x1c60c33cc3c91850c238b38818430a3c7 z307 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z317:V 4095 1138 qa31 6:=ePV (Q:=1138) (M:=4095) (A:=qa31) (K:=6) (Tz:=1138) (Uz:=2957) (mQ:=qn2) (Gz:=133152) (Iz:=137313) (Lz:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc (Yv 0x1c51422c62430072c1 z147 (by decide +kernel)) (bc (Yv 0x1c51820c60092c4007281 z147 (by decide +kernel)) (bc (Yv 0x1c51881420871412c6289243 z140 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z321:V 65535 5234 qa2 8:=ePV (Q:=5234) (M:=65535) (A:=qa2) (K:=8) (Tz:=5234) (Uz:=60301) (mQ:=qn12) (Gz:=qn5) (Iz:=35995916385) (Lz:=[(48059,7),(56797,7),(61166,7),(4095,7),(61695,7),(65520,7)]) (by decide +kernel) (bc (Yv 0x1c52c80c63c72c12042c230324c34b z161 (by decide +kernel)) (bc (Yv 0x1c50c82c63c70c12023033c930c28a38b z161 (by decide +kernel)) (bc (Yv 0x1c53c82c60c72c134424224334938c28a z161 (by decide +kernel)) (bc (Yv 0x0 z317 (by decide +kernel)) (bc (Yv 0x1850813cc38930b34a z317 (by decide +kernel)) (bc (Yv 0x1451472c42412032823cc34930b38a z317 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z331:V 32767 12642 qa46 8:=ePV (Q:=12642) (M:=32767) (A:=qa46) (K:=8) (Tz:=12642) (Uz:=20125) (mQ:=qn36) (Gz:=qn1) (Iz:=8788065) (Lz:=[(31710,7),(24311,7),(28539,7),(30653,7)]) (by decide +kernel) (bc (Yv 0x24824520218b2490860c324c387304341 z142 (by decide +kernel)) (bc (Yv 0x2471c414110808514214b389306303 z155 (by decide +kernel)) (bc (Yv 0x24814520720620420338c28934b38a z317 (by decide +kernel)) (bc (Yv 0x24824514b20224908600c0c338730430a341 z149 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z334:V qn0 176482 qa6 10:=ePV (Q:=176482) (M:=qn0) (A:=qa6) (K:=10) (Tz:=176482) (Uz:=872093) (mQ:=qn27) (Gz:=qn11) (Iz:=2303755692257) (Lz:=[(913275,9),(913248,7),(980896,8),(1014720,8),(777952,8),(32767,9),(1016831,9)]) (by decide +kernel) (bc (Yv 0x24814520720620420338c28934b38a4d04cd48f40e z321 (by decide +kernel)) (bc (Yv 0x2481851472063842c12833424cc4093cb48a z317 (by decide +kernel)) (bc (Yv 0x2461cc24924338430a2873414c544b3c8482 z100 (by decide +kernel)) (bc (Yv 0x2461cc1891834c444a40748138530b342 z102 (by decide +kernel)) (bc (Yv 0x2461cc18924338430a1c72814c544b4083c2 z102 (by decide +kernel)) (bc (Yv 0x0 z331 (by decide +kernel)) (bc (Yv 0x2060c14cf44d48b3ce40c z331 (by decide +kernel)) Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4087:root 4087:=extension 4087 6 us4087 (fun w:Nat=>if w=63 then qn30 else if w=4032 then qn31 else if w=258048 then qn32 else if w=qn15 then qn34 else if w=qn16 then qn35 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(962085456896,137443278848,7),(1924349870080,275013173248,7),(1924247609344,1374391115776,7),(3861380071424,1662287609856,7),(3874469445632,2757775851520,7),(1924758913024,1099512807424,7),(3083801427968,3032251236352,8),(4007545275648,691763412992,8),(3075209363456,2199027580928,7),(4141711953920,825980354560,8),(3197612206208,2748779733120,8),(893361983521,68719869952,7),(3128892727330,2748779732994,8),(3878832570368,563048611840,8),(4151529021440,3857288011776,9),(4015180744384,10071310464,10)]) (by decide +kernel) (bc (Yv 0x9c65c55849432c2281989448407 z11 (by decide +kernel)) (bc (Yv 0x9c65455049833c2381a096c8687 z11 (by decide +kernel)) (bc (Yv 0x9c25034c1a08689647985386344 z83 (by decide +kernel)) (bc (Yv 0x9c9548507a036c2681a46845804 z19 (by decide +kernel)) (bc (Yv 0x9c9548587a43842881a066c5704 z19 (by decide +kernel)) (bc (Yv 0x9c65c5504a03742681989448387 z11 (by decide +kernel)) (bc (Yv 0x9c95465cc5839873c444a401a488458cb882 z26 (by decide +kernel)) (bc (Yv 0x9c9a06a4c94350768480a9c158870588b882 z26 (by decide +kernel)) (bc (Yv 0x9c65c5584a438c2881989448407 z11 (by decide +kernel)) (bc (Yv 0x9c9a06a4c98348760478a30158870588b402 z26 (by decide +kernel)) (bc (Yv 0x9cb942985a485cc5c34468c94caa413447c7 z126 (by decide +kernel)) (bc (Yv 0x9c65c54849039c2989448307 z11 (by decide +kernel)) (bc (Yv 0x9cb902985a485cc1434468c94ca9013447c7 z126 (by decide +kernel)) (bc (Yv 0x9c4542501583a086c6685707a4c84a80988b z291 (by decide +kernel)) (bc (Yv 0x9c85465874c59843c2403341a5084e88f7cda0c6ca70b649 z309 (by decide +kernel)) (bc (Yv 0x9ca5484865894c79459c34c1284542a0f6cd60b70e64ca548527908937d1 z334 (by decide +kernel)) Nz)))))))))))))))))
abbrev us4091:List Nat:=[qn30,qn31,qn33,qn34,qn35,qn22,qn23,qn24,qn25,qn26,qn5]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4091:root 4091:=extension 4091 6 us4091 (fun w:Nat=>if w=63 then qn30 else if w=4032 then qn31 else if w=16515072 then qn33 else if w=qn15 then qn34 else if w=qn16 then qn35 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(2585570476072,77309542400,7),(1443444637716,275146342420,7),(1924452130816,1374662696960,7),(481036536880,137439084560,7),(1924844130304,1924279959552,8),(2579128000546,2267742871554,7),(1443981639732,343865950228,8),(2594160443440,2199023386640,7),(3066617298944,558345879552,7),(4188615720960,13292929024,10),(3612671623168,1103806726144,7)]) (by decide +kernel) (bc (Yv 0x9863c5444903442981a498488c7 z11 (by decide +kernel)) (bc (Yv 0x983381402a06684705909987708 z4 (by decide +kernel)) (bc (Yv 0x989408347a037026419c65854c4 z19 (by decide +kernel)) (bc (Yv 0x9864054449432822c1909408987 z11 (by decide +kernel)) (bc (Yv 0x9893c630c4439c754448a5c1a086c560b742 z26 (by decide +kernel)) (bc (Yv 0x982443341a488c97c7905984 z83 (by decide +kernel)) (bc (Yv 0x98b382405448a0c68370674990a681404707 z126 (by decide +kernel)) (bc (Yv 0x986405444a438828c1909408987 z11 (by decide +kernel)) (bc (Yv 0x9863c54449c35425c1a498488c7 z11 (by decide +kernel)) (bc (Yv 0x98438c4144489c154d5095915c5a026ce68a712746a4384f80b8938c7 z65 (by decide +kernel)) (bc (Yv 0x986385444a03682741a498088c7 z11 (by decide +kernel)) Nz))))))))))))
abbrev us4093:List Nat:=[qn30,qn32,qn33,qn34,qn35,qn22,qn23,qn24,qn25,qn26,qn5]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z361:V 32767 22722 qa28 8:=ePV (Q:=22722) (M:=32767) (A:=qa28) (K:=8) (Tz:=22722) (Uz:=10045) (mQ:=qn36) (Gz:=32) (Iz:=32) (Lz:=[(29183,8)]) (by decide +kernel) (bc (Yv 0x10634c0491c310438a1c704130b048 z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z364:V 65535 38694 qa17 8:=ePV (Q:=38694) (M:=65535) (A:=qa17) (K:=8) (Tz:=38694) (Uz:=26841) (mQ:=qn8) (Gz:=32) (Iz:=32) (Lz:=[(56797,8)]) (by decide +kernel) (bc (Yv 0x18638c0892831c43ca1c738130b388302 z102 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z366:V 511 267 qa20 5:=ePV (Q:=267) (M:=511) (A:=qa20) (K:=5) (Tz:=267) (Uz:=244) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z368:V 28791 16403 qa3 5:=Yv 0x145186184348389307 z366 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z371:V 65535 19483 qa3 8:=ePV (Q:=19483) (M:=65535) (A:=qa3) (K:=8) (Tz:=19483) (Uz:=46052) (mQ:=qn4) (Gz:=qn1) (Iz:=8788130) (Lz:=[(1911,6),(28791,6),(61166,7),(56784,7)]) (by decide +kernel) (bc (Yv 0x145186184248289287 z366 (by decide +kernel)) (bc z368 (bc (Yv 0x3452470483c12c3389 z262 (by decide +kernel)) (bc (Yv 0x1c91861033c73843012c82852c2 z49 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z372:V 1044735 311323 qa16 8:=Yv 0x44e4d048f40d44a4cc48b409 z371 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z373:V qn0 314139 qa16 9:=ePV (Q:=314139) (M:=qn0) (A:=qa16) (K:=9) (Tz:=314139) (Uz:=734436) (mQ:=qn29) (Gz:=32) (Iz:=32) (Lz:=[(1044735,9)]) (by decide +kernel) (bc z372 Nz) (by decide +kernel)
lemma z375:V 57582 32806 qa17 5:=Yv 0x1851c61c43883c9347082383381 z366 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z378:V 65535 34598 qa17 8:=ePV (Q:=34598) (M:=65535) (A:=qa17) (K:=8) (Tz:=34598) (Uz:=30937) (mQ:=qn4) (Gz:=133152) (Iz:=137378) (Lz:=[(57582,6),(61152,6),(56797,7)]) (by decide +kernel) (bc z375 (bc (Yv 0x1851c61c43883c93472822c3241 z366 (by decide +kernel)) (bc (Yv 0x38408128a10830508220b3093c6383 z155 (by decide +kernel)) Nz))) (by decide +kernel)
lemma z379:V 507375 269382 qa18 8:=Yv 0x1c744f30b1453cd3c93c849034c48640e40a z378 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z380:V qn0 810070 qa18 9:=ePV (Q:=810070) (M:=qn0) (A:=qa18) (K:=9) (Tz:=810070) (Uz:=238505) (mQ:=qn29) (Gz:=32) (Iz:=32) (Lz:=[(507375,9)]) (by decide +kernel) (bc z379 Nz) (by decide +kernel)
lemma z382:V 3647 534 qa5 5:=Yv 0x1450c62c8249287082003 z366 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z383:V 4095 534 qa5 6:=ePV (Q:=534) (M:=4095) (A:=qa5) (K:=6) (Tz:=534) (Uz:=3561) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(3647,6)]) (by decide +kernel) (bc z382 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z386:V 4095 2818 qa32 6:=ePV (Q:=2818) (M:=4095) (A:=qa32) (K:=6) (Tz:=2818) (Uz:=1277) (mQ:=qn14) (Gz:=32) (Iz:=31) (Lz:=[(4039,7)]) (by decide +kernel) (bc (Yv 0x1c92860432442c5 z49 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z390:V 65535 38950 qa17 8:=ePV (Q:=38950) (M:=65535) (A:=qa17) (K:=8) (Tz:=38950) (Uz:=26585) (mQ:=qn12) (Gz:=qn7) (Iz:=579213409) (Lz:=[(30583,7),(56797,7),(4095,7),(65520,7),(57582,6)]) (by decide +kernel) (bc (Yv 0x18628938c10428730a28530834b z383 (by decide +kernel)) (bc (Yv 0x18528838b08218420730a3862c93cc3c3 z386 (by decide +kernel)) (bc (Yv 0x1861091cc1832841071ca1c1 z383 (by decide +kernel)) (bc (Yv 0x18518818b1421842072ca2c13863093cc343 z386 (by decide +kernel)) (bc z375 Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z392:V qn0 319574 qa18 9:=ePV (Q:=319574) (M:=qn0) (A:=qa18) (K:=9) (Tz:=319574) (Uz:=729001) (mQ:=qn27) (Gz:=32) (Iz:=32) (Lz:=[(507375,9)]) (by decide +kernel) (bc (Yv 0x1c714520820630b30934c34a44f3cd49040e z390 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z395:V qn0 320226 qa47 9:=ePV (Q:=320226) (M:=qn0) (A:=qa47) (K:=9) (Tz:=320226) (Uz:=728349) (mQ:=qn10) (Gz:=32) (Iz:=32) (Lz:=[(507375,9)]) (by decide +kernel) (bc (Yv 0x860080c704530e29030f2cd44a28c48b409002084403401 z371 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z397:V 4095 982 qa5 6:=ePV (Q:=982) (M:=4095) (A:=qa5) (K:=6) (Tz:=982) (Uz:=3113) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(3647,6)]) (by decide +kernel) (bc z382 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z400:V 65535 5926 qa17 8:=ePV (Q:=5926) (M:=65535) (A:=qa17) (K:=8) (Tz:=5926) (Uz:=59609) (mQ:=qn4) (Gz:=2080) (Iz:=2145) (Lz:=[(30583,7),(61695,7)]) (by decide +kernel) (bc (Yv 0x18638c28910430a28728534b308 z397 (by decide +kernel)) (bc (Yv 0x1861c910c1833843c730a3413c538834b z383 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z402:V qn0 67366 qa48 9:=ePV (Q:=67366) (M:=qn0) (A:=qa48) (K:=9) (Tz:=67366) (Uz:=981209) (mQ:=qn42) (Gz:=32) (Iz:=32) (Lz:=[(987135,9)]) (by decide +kernel) (bc (Yv 0x48f4d040d44e z400 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z404:V qn0 269382 qa18 9:=ePV (Q:=269382) (M:=qn0) (A:=qa18) (K:=9) (Tz:=269382) (Uz:=779193) (mQ:=qn42) (Gz:=32) (Iz:=32) (Lz:=[(507375,9)]) (by decide +kernel) (bc z379 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z407:V 4095 2251 qa32 6:=ePV (Q:=2251) (M:=4095) (A:=qa32) (K:=6) (Tz:=2251) (Uz:=1844) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(3647,6)]) (by decide +kernel) (bc (Yv 0x2882c9247 z366 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z410:V 65535 21506 qa3 7:=ePV (Q:=21506) (M:=65535) (A:=qa3) (K:=7) (Tz:=21506) (Uz:=44029) (mQ:=281474976710655) (Gz:=32) (Iz:=32) (Lz:=[(30583,7)]) (by decide +kernel) (bc (Yv 0x14524834b14420730a20634938c z386 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z413:V 65535 21552 qa29 7:=ePV (Q:=21552) (M:=65535) (A:=qa29) (K:=7) (Tz:=21552) (Uz:=43983) (mQ:=qn39) (Gz:=32) (Iz:=32) (Lz:=[(30583,7)]) (by decide +kernel) (bc (Yv 0x4624534704800220130324430a28938b34c z262 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z416:V qn6 157380758 qa61 12:=ePV (Q:=157380758) (M:=qn6) (A:=qa61) (K:=12) (Tz:=157380758) (Uz:=916361065) (mQ:=105312291668557186697918027683670432318895095400549111254310977535) (Gz:=2398662340505216616480) (Iz:=2698495405607631857891) (Lz:=[(221565773,9),(251720655,9),(511305630,10),(8255455,10),(528222175,10),(528349120,10),(664697319,10),(12516335,10),(234939278,7),(766774125,8),(766958400,8),(1022365500,8)]) (by decide +kernel) (bc (Yv 0x20550b68e08238818448a60d60748654c6cf6033c9 z361 (by decide +kernel)) (bc (Yv 0x20768f68b2486d06cc20560d60924664e64a z364 (by decide +kernel)) (bc (Yv 0x20669250e08238a3876d354f0c33cb1c56514cd0c15093c871459058464c z373 (by decide +kernel)) (bc (Yv 0x20818624928a28751249055359459138d38b54e58f54c z380 (by decide +kernel)) (bc (Yv 0x20818628a28928750d48b58f54e4cc6926107146d3651 z392 (by decide +kernel)) (bc (Yv 0x2031812852441c250d48b58f54e4cc6926107146d365158850664a609547 z395 (by decide +kernel)) (bc (Yv 0x20750f69350b2c85d075414444c20568d61168944674e65274a z402 (by decide +kernel)) (bc (Yv 0x2082ca1862c92c75125d44905535d12c538d50f50b54e54c z404 (by decide +kernel)) (bc (Yv 0x20568b0823882466cc0c33c938464a381347 z407 (by decide +kernel)) (bc (Yv 0x20650a68e0822c85cc75020418548960d50754b6cf483 z410 (by decide +kernel)) (bc (Yv 0x20250a68e3862c45cc75044818148960d60550354b6cf747 z413 (by decide +kernel)) (bc (Yv 0x20268a50e0862c474c5d008828170958d6836cb54f747 z413 (by decide +kernel)) Nz)))))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z422:V 65535 6322 [240,3840,61440,4369,8738,34952] 8:=ePV (Q:=6322) (M:=65535) (A:=[240,3840,61440,4369,8738,34952]) (K:=8) (Tz:=6322) (Uz:=59213) (mQ:=qn12) (Gz:=133152) (Iz:=137313) (Lz:=[(65295,7),(4095,7),(61695,7)]) (by decide +kernel) (bc (Yv 0xc0c90462810ca28738230b3c8345 z40 (by decide +kernel)) (bc (Yv 0x8b0050c808c20608924318a004007 z177 (by decide +kernel)) (bc (Yv 0x8b0c500838c3c630934318a0040073c1 z177 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z424:V qn0 101166 qa48 9:=ePV (Q:=101166) (M:=qn0) (A:=qa48) (K:=9) (Tz:=101166) (Uz:=947409) (mQ:=qn10) (Gz:=32) (Iz:=32) (Lz:=[(1048560,9)]) (by decide +kernel) (bc (Yv 0x1831011c414238b3093cc34a48f40d4d044e4874054c8446 z422 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z427:V qn0 379146 qa16 9:=ePV (Q:=379146) (M:=qn0) (A:=qa16) (K:=9) (Tz:=379146) (Uz:=669429) (mQ:=qn27) (Gz:=32) (Iz:=32) (Lz:=[(65535,9)]) (by decide +kernel) (bc (Yv 0x14334124410b30930c34a18f18d11014e1c7 z422 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z429:V qn0 313627 qa16 9:=ePV (Q:=313627) (M:=qn0) (A:=qa16) (K:=9) (Tz:=313627) (Uz:=734948) (mQ:=qn10) (Gz:=32) (Iz:=32) (Lz:=[(1044735,9)]) (by decide +kernel) (bc z372 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z437:V 65535 18715 qa3 7:=ePV (Q:=18715) (M:=65535) (A:=qa3) (K:=7) (Tz:=18715) (Uz:=46820) (mQ:=qn4) (Gz:=32) (Iz:=33) (Lz:=[(28791,6)]) (by decide +kernel) (bc z368 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z439:V qn3 10243158 qa62 11:=ePV (Q:=10243158) (M:=qn3) (A:=qa62) (K:=11) (Tz:=10243158) (Uz:=23311273) (mQ:=qn40) (Gz:=37479099070394009632) (Iz:=41011051546016094305) (Lz:=[(16236015,10),(24895223,10),(31389629,10),(32472030,10),(qn0,10),(32538623,10),(33522687,10),(33554400,10),(7569639,7),(492015,7),(31488990,8)]) (by decide +kernel) (bc (Yv 0x44630a58908744d3cb3cf50e00c5924905145d30d10c10c5544 z392 (by decide +kernel)) (bc (Yv 0x1c744f59330b1453cd5113c91c650e5522ca2c84d061454c544 z424 (by decide +kernel)) (bc (Yv 0x1c644e30a5920821c53cd28951128748f58b5d30c33c84d05cc614604 z427 (by decide +kernel)) (bc (Yv 0x1c630a59258e08220758b5d35cf0c32052c955154d0c15485cc6146105c4 z429 (by decide +kernel)) (bc (Yv 0x1c714f21324b1c34453cd2114c94c11c64ce0d20ca3c80d00cc z424 (by decide +kernel)) (bc (Yv 0x1c62121ce18258760b5d350f5435455490d100d58158850c594610504 z429 (by decide +kernel)) (bc (Yv 0x44d3cb4cf48e40c5925106145d3551 z392 (by decide +kernel)) (bc (Yv 0x1c61ce2121822053cd4c949148158750f60b5d35433c861050c614504 z427 (by decide +kernel)) (bc (Yv 0x1c644958c1c43c750a3c540854b z383 (by decide +kernel)) (bc (Yv 0x1c61c91cc1834443c748a4013c540844b z383 (by decide +kernel)) (bc (Yv 0x1c624820720558e6105cf54d54a5cc58b5c90825c45c35c1 z437 (by decide +kernel)) Nz))))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z446:V 511 198 qa8 4:=ePV (Q:=198) (M:=511) (A:=qa8) (K:=4) (Tz:=198) (Uz:=313) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z448:V 4095 1798 qa9 6:=ePV (Q:=1798) (M:=4095) (A:=qa9) (K:=6) (Tz:=1798) (Uz:=2297) (mQ:=qn2) (Gz:=32) (Iz:=33) (Lz:=[(3647,5)]) (by decide +kernel) (bc (Yv 0x2472c9288 z446 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z450:V 65535 13318 qa2 6:=ePV (Q:=13318) (M:=65535) (A:=qa2) (K:=6) (Tz:=13318) (Uz:=52217) (mQ:=qn39) (Gz:=32) (Iz:=31) (Lz:=[(30583,7)]) (by decide +kernel) (bc (Yv 0x10420730a14530834b20634938c z448 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z452:V 511 194 qa19 3:=ePV (Q:=194) (M:=511) (A:=qa19) (K:=3) (Tz:=194) (Uz:=317) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z453:V 511 194 qa5 3:=Yv 0x0 z452 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z454:V 4095 1730 qa5 4:=ePV (Q:=1730) (M:=4095) (A:=qa5) (K:=4) (Tz:=1730) (Uz:=2365) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc z453 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z462:V 65535 18182 qa2 6:=ePV (Q:=18182) (M:=65535) (A:=qa2) (K:=6) (Tz:=18182) (Uz:=47353) (mQ:=qn12) (Gz:=qn1) (Iz:=9054370) (Lz:=[(3003,4),(3549,4),(56784,4),(57582,4)]) (by decide +kernel) (bc (Yv 0x1c61041c51c32c92c7248 z452 (by decide +kernel)) (bc (Yv 0x1c61041851831822c92c7288 z452 (by decide +kernel)) (bc (Yv 0x1c61041853c33013822c92c7288 z452 (by decide +kernel)) (bc (Yv 0x1c61c41853c33413821c93873c8 z452 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z465:V 4095 706 qa5 4:=ePV (Q:=706) (M:=4095) (A:=qa5) (K:=4) (Tz:=706) (Uz:=3389) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc z453 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z471:V 65535 14086 qa2 6:=ePV (Q:=14086) (M:=65535) (A:=qa2) (K:=6) (Tz:=14086) (Uz:=51449) (mQ:=qn4) (Gz:=qn5) (Iz:=35995916385) (Lz:=[(48059,5),(56797,5),(61166,5),(4095,5),(61695,5),(65520,5)]) (by decide +kernel) (bc (Yv 0x1c60c32c93cc1043c730a1c530834b z454 (by decide +kernel)) (bc (Yv 0x1c60c33cc3c910430a3c73c53c238b388 z465 (by decide +kernel)) (bc (Yv 0x1c63c30c91843813c728a1c5342348 z454 (by decide +kernel)) (bc (Yv 0x1c61031c918c04710a0451c2 z454 (by decide +kernel)) (bc (Yv 0x1c610318c1c910a0473c530238b348 z465 (by decide +kernel)) (bc (Yv 0x1c61831091cc3c438130734a1c528234b z454 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z473:V qn0 214790 qa33 8:=ePV (Q:=214790) (M:=qn0) (A:=qa33) (K:=8) (Tz:=214790) (Uz:=833785) (mQ:=qn27) (Gz:=qn5) (Iz:=35996715233) (Lz:=[(1044735,7),(723899,5),(855504,4),(921312,4),(65535,7),(987135,7)]) (by decide +kernel) (bc (Yv 0x3cc30934a38b4d040d44e48f z450 (by decide +kernel)) (bc (Yv 0x1c60c32c94cc1044c740a1c540844b z454 (by decide +kernel)) (bc (Yv 0x1c61844c34814022c92872c8 z452 (by decide +kernel)) (bc (Yv 0x1c61841c54c34814422c9287248 z452 (by decide +kernel)) (bc (Yv 0x0 z462 (by decide +kernel)) (bc (Yv 0x4d040d48f44e z471 (by decide +kernel)) Nz)))))) (by decide +kernel)
lemma z476:V 754423 163910 qa6 6:=Yv 0x2462451c72422444ca3c944b40c z262 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z479:V qn0 179278 qa6 9:=ePV (Q:=179278) (M:=qn0) (A:=qa6) (K:=9) (Tz:=179278) (Uz:=869297) (mQ:=qn29) (Gz:=qn1) (Iz:=9054370) (Lz:=[(980925,7),(754423,7),(913248,7),(984030,7)]) (by decide +kernel) (bc (Yv 0x2481452072462442432424d04cd48f44e48c28944b4ca z471 (by decide +kernel)) (bc z476 (bc (Yv 0x24b2051481824cc4863c940338a3443874c1 z177 (by decide +kernel)) (bc (Yv 0x24b2051824cc48644940344a407401 z177 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z482:V 4095 1830 qa31 4:=ePV (Q:=1830) (M:=4095) (A:=qa31) (K:=4) (Tz:=1830) (Uz:=2265) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(3549,4)]) (by decide +kernel) (bc (Yv 0x1c61041851831822c92c7288 z452 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z484:V 65535 1830 qa2 6:=ePV (Q:=1830) (M:=65535) (A:=qa2) (K:=6) (Tz:=1830) (Uz:=63705) (mQ:=qn12) (Gz:=32) (Iz:=33) (Lz:=[(4095,5)]) (by decide +kernel) (bc (Yv 0x0 z482 (by decide +kernel)) Nz) (by decide +kernel)
def tc488:TreeB:=(.bZ 240 (.bZ 120 (.bZ 40 (.leaf (21637,3,[5,1025,4228,21504])) (.bZ 80 (.leaf (21668,3,[1060,4228,21504])) (.leaf (812288,3,[24832,25600,270592,787456])))) (.bZ 160 (.leaf (25865,3,[9,1025,8456,25600])) (.bZ 200 (.leaf (328000,3,[65600,327680])) (.leaf (152709,5,[1025,21504,131072,131077,135300]))))) (.bZ 360 (.bZ 280 (.leaf (913248,6,[27648,67648,270592,884736,885792])) (.bZ 320 (.leaf (328026,5,[26,65602,65618,327680])) (.leaf (710325,5,[21,33825,135300,688128,709632])))) (.bZ 440 (.bZ 400 (.leaf (328000,3,[262400,327680])) (.leaf (815360,3,[16384,28672,270592,790528]))) (.bZ 480 (.leaf (354584,5,[67608,92160,270600,327680])) (.leaf (354560,4,[92160,270592,327680,329728]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc488:Xq12 qn0 277582 tc488=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z488:V qn0 277582 qa6 9:=ePX (Q:=277582) (M:=qn0) (A:=qa6) (K:=9) (Tz:=277582) (Uz:=770993) (mQ:=qn10) (Gz:=133152) (Iz:=141474) (Lz:=[(777975,7),(913248,7),(984030,7)]) (Xq10 (Xq11 tc488) oc488) (by decide +kernel) (bc (Yv 0x2481452472464d04cd44f40e24444c2894cb44a z484 (by decide +kernel)) (bc (Yv 0x24b1452081824cc3c648940338a3843474c1 z177 (by decide +kernel)) (bc (Yv 0x24b1c52081824cc44648940348a404407401 z177 (by decide +kernel)) Nz))) (by decide +kernel)
def tc490:TreeB:=(.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (6291648,3,[2097216,6291456])) (.bZ 80 (.leaf (3145824,3,[2097216,3145728])) (.leaf (20971676,4,[28,148,4194436])))) (.bZ 160 (.leaf (328000,3,[262400,327680])) (.bZ 200 (.leaf (328000,3,[65600,327680])) (.leaf (17851424,3,[16384,25600,1049632,17833984]))))) (.bZ 360 (.bZ 280 (.leaf (3145824,3,[1048608,3145728])) (.bZ 320 (.leaf (6291648,3,[4194432,6291456])) (.leaf (20565600,6,[1672224,2164800,2182208,19922944])))) (.bZ 400 (.leaf (777975,6,[23,23552,67650,135300,754721])) (.bZ 440 (.leaf (23812800,6,[2164800,2185280,4919424,23068672])) (.leaf (777975,6,[23,23552,33825,67650,757892])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (24118007,6,[2097218,3145847,4194436,24117248])) (.bZ 560 (.leaf (28115802,6,[26,590418,851968,2162754])) (.leaf (2097240,3,[2097160,2097216])))) (.bZ 640 (.leaf (913248,6,[27648,270592,338240,885792])) (.bZ 680 (.leaf (29197152,7,[884736,2162752,8651008,9732384,28311552])) (.leaf (21495836,3,[16,28,4718596,20971528]))))) (.bZ 840 (.bZ 760 (.leaf (23790294,6,[2162754,2162774,4915332,23068672])) (.bZ 800 (.leaf (152708,4,[21504,132096,132100,135300])) (.leaf (24871671,6,[23,1802273,2162754,5996709,24117248])))) (.bZ 920 (.bZ 880 (.leaf (6291670,5,[22,2097218,2097234,6291456])) (.leaf (31458270,6,[30,2097218,4194436,31457544]))) (.bZ 960 (.leaf (32441280,7,[983040,2162752,6488256,8651008,31457280])) (.leaf (24117461,6,[1048577,2097216,2097237,4194436,24117248])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc490:Xq12 qn3 5520462 tc490=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z490:V qn3 5520462 qa34 11:=ePX (Q:=5520462) (M:=qn3) (A:=qa34) (K:=11) (Tz:=5520462) (Uz:=28033969) (mQ:=qn40) (Gz:=qn28) (Iz:=147440364300580) (Lz:=[(28340064,7),(31458270,7),(29224800,9),(32441310,9),(32472000,9),(31389629,9),(32538623,10),(qn0,10)]) (Xq10 (Xq11 tc490) oc490) (by decide +kernel) (bc (Yv 0x24b20514818260c5c650954338a344387601 z177 (by decide +kernel)) (bc (Yv 0x24b20518260c5c658954358a547541 z177 (by decide +kernel)) (bc (Yv 0x2431412041824cb3c948c40a60f50d5d054e6074c5548486 z422 (by decide +kernel)) (bc (Yv 0x2431c12041824cb44948c40a60f58d5d054e107405448406 z422 (by decide +kernel)) (bc (Yv 0x2431c12041824cb44948c40a60f58d5d054e607585548486 z422 (by decide +kernel)) (bc (Yv 0x2484d010461438c14560d51128924644e08259260a28748f6035d358b z473 (by decide +kernel)) (bc (Yv 0x6145d3510592551 z479 (by decide +kernel)) (bc (Yv 0x0 z488 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z499:V 65535 27411 qa2 8:=ePV (Q:=27411) (M:=65535) (A:=qa2) (K:=8) (Tz:=27411) (Uz:=38124) (mQ:=qn8) (Gz:=133152) (Iz:=137314) (Lz:=[(56784,6),(61695,7),(61166,7)]) (by decide +kernel) (bc (Yv 0x1c51861c43c83893072c2283381 z366 (by decide +kernel)) (bc (Yv 0x1c61851c70c20810c33ca38934b30c z262 (by decide +kernel)) (bc (Yv 0x1cb0c53c82c218c0863893c33ca1843473c1 z177 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z505:V 32767 13382 qa46 7:=ePV (Q:=13382) (M:=32767) (A:=qa46) (K:=7) (Tz:=13382) (Uz:=19385) (mQ:=qn36) (Gz:=32) (Iz:=32) (Lz:=[(24311,7)]) (by decide +kernel) (bc (Yv 0x2462451c724224438a28930b z262 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z507:V qn0 434246 qa6 9:=ePV (Q:=434246) (M:=qn0) (A:=qa6) (K:=9) (Tz:=434246) (Uz:=614329) (mQ:=qn42) (Gz:=qn1) (Iz:=8792225) (Lz:=[(777975,8),(913248,7),(1014720,7),(1016831,8)]) (by decide +kernel) (bc (Yv 0x24214a1ce18638428c31028810110908d1854c34cb44f407 z413 (by decide +kernel)) (bc (Yv 0x24514820b18238420734a2c14c63c948c403 z386 (by decide +kernel)) (bc (Yv 0x24520b18238430734a2c14c644948c403 z386 (by decide +kernel)) (bc (Yv 0x4cf3cb48e44d40c z505 (by decide +kernel)) Nz)))) (by decide +kernel)
def tc511:TreeB:=(.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (720931,3,[3,65537,131106,720896])) (.leaf (720946,3,[65554,131106,720896]))) (.bZ 120 (.leaf (917602,3,[32,131106,262210,917504])) (.leaf (52224,3,[3072,17408])))) (.bZ 240 (.bZ 200 (.leaf (966720,3,[32768,180224,278592,917504])) (.leaf (917602,3,[131106,262210,655392,917504]))) (.bZ 280 (.leaf (921326,5,[131618,263236,263246,265806,917504])) (.leaf (920608,3,[2080,131104,265216,917504]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (978656,6,[3584,188960,279616,917504])) (.leaf (921120,5,[3584,3616,131616,263168]))) (.bZ 440 (.leaf (901184,3,[32768,114688,278592,851968])) (.leaf (945248,6,[3072,24576,142368,279616,917504])))) (.bZ 560 (.bZ 520 (.leaf (789504,3,[263168,524288,786432])) (.leaf (872512,3,[20480,69632,278592,851968]))) (.bZ 600 (.leaf (875600,6,[3072,20480,72720,279616,851968])) (.leaf (921134,6,[14,3584,131618,657962,917504]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc511:Xq12 qn0 477954 tc511=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z511:V qn0 477954 qa33 9:=ePX (Q:=477954) (M:=qn0) (A:=qa33) (K:=9) (Tz:=477954) (Uz:=570621) (mQ:=qn27) (Gz:=2080) (Iz:=2210) (Lz:=[(908752,7),(921326,7)]) (Xq10 (Xq11 tc511) oc511) (by decide +kernel) (bc (Yv 0x1c63c54c72c83c23014032044ca38948b48c z262 (by decide +kernel)) (bc (Yv 0x1cb0c54c82c218c0864894c34ca1844474c1 z177 (by decide +kernel)) Nz)) (by decide +kernel)
def tc513:TreeB:=(.bZ 720 (.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (328000,3,[262400,327680])) (.leaf (25190400,3,[8396800,25165824]))) (.bZ 120 (.leaf (879424,5,[67648,270592,289024,851968])) (.leaf (3145824,3,[2097216,3145728])))) (.bZ 240 (.bZ 200 (.leaf (879424,5,[26624,27456,67648,270592])) (.leaf (30146816,3,[4980736,8651008,29360128]))) (.bZ 280 (.leaf (984030,6,[30,65602,262408,393612,983040])) (.bZ 320 (.leaf (6291648,3,[4194432,6291456])) (.leaf (811584,3,[16960,24576,270336,786496])))))) (.bZ 520 (.bZ 440 (.bZ 400 (.leaf (879424,5,[26624,67648,608832,851968])) (.leaf (6295680,3,[2101248,6291456]))) (.bZ 480 (.leaf (27060000,6,[819200,8659200,9741600,26214400,26240000])) (.leaf (30307228,4,[21140,4329604,8659228,29388800,30277632])))) (.bZ 600 (.bZ 560 (.leaf (28340064,6,[2124864,3173472,8397056,28311552])) (.leaf (879424,5,[26624,270592,811776,851968]))) (.bZ 640 (.leaf (30277916,3,[4325380,8651036,29360128,30277632])) (.bZ 680 (.leaf (1014720,6,[30720,67648,270592,987264])) (.leaf (10493970,4,[2105346,8396800,10485760]))))))) (.bZ 1080 (.bZ 880 (.bZ 800 (.bZ 760 (.leaf (352832,3,[16960,65600,286720,327680])) (.leaf (879424,4,[27456,92224,270592]))) (.bZ 840 (.leaf (811008,3,[270336,786432])) (.leaf (23790272,4,[2162752,4915328,23068672])))) (.bZ 960 (.bZ 920 (.leaf (24118007,6,[1048631,2097218,4194436,24117248])) (.leaf (879424,5,[26624,270592,851968,854080]))) (.bZ 1000 (.leaf (28142400,6,[851968,879424,2189376,8659200])) (.bZ 1040 (.leaf (24871671,7,[23,1081377,2162754,4948100,24117248])) (.leaf (31359933,4,[1082037,4325508,8651037,30408704,31358976])))))) (.bZ 1280 (.bZ 1160 (.bZ 1120 (.leaf (29389724,6,[4198532,8397064,8397084,29360128,29388800])) (.leaf (30307228,7,[28,4329604,8659208,29388800,30277632]))) (.bZ 1200 (.leaf (31488960,6,[2127936,6322368,8397056,31457280])) (.bZ 1240 (.leaf (29224800,7,[884736,2190400,8659200,9741600,28311552])) (.leaf (20513349,6,[5,589828,1638405,2162752,19922944]))))) (.bZ 1360 (.bZ 1320 (.leaf (32441280,6,[5177472,7274688,8651008,31457280])) (.leaf (31458270,7,[30,4194436,8388872,10486090,31457280]))) (.bZ 1400 (.leaf (23790272,5,[720896,721600,2162752,4325504])) (.bZ 1440 (.leaf (879450,6,[26624,67650,270618,851968])) (.leaf (913248,6,[27648,67648,270592,885792]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc513:Xq12 qn3 13917254 tc513=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z513:V qn3 13917254 qa34 11:=ePX (Q:=13917254) (M:=qn3) (A:=qa34) (K:=11) (Tz:=13917254) (Uz:=19637177) (mQ:=qn40) (Gz:=qn11) (Iz:=2303755700581) (Lz:=[(879424,6),(27290432,6),(24118007,7),(29224800,9),(31488990,9),(33522687,10),(31389629,10)]) (Xq10 (Xq11 tc513) oc513) (by decide +kernel) (bc (Yv 0x2452061844c84894073823432c1 z366 (by decide +kernel)) (bc (Yv 0x2452061846085c95473823432c1 z366 (by decide +kernel)) (bc (Yv 0x2462451c724224460a50958b54c z262 (by decide +kernel)) (bc (Yv 0x2462482072054ce48f40d60a50c5cb5494825c44c3501 z371 (by decide +kernel)) (bc (Yv 0x2482072462052042032022016105cf58e54d5cc58b54a5c9 z499 (by decide +kernel)) (bc (Yv 0x4cf3cb44d48e40c6145105925d3551 z507 (by decide +kernel)) (bc (Yv 0x2481044d061438c14560d51128928714348f5d334b24624244e59260a z511 (by decide +kernel)) Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4093:root 4093:=extension 4093 6 us4093 (fun w:Nat=>if w=63 then qn30 else if w=258048 then qn32 else if w=16515072 then qn33 else if w=qn15 then qn34 else if w=qn16 then qn35 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(2907698103552,141739163648,7),(3442516951424,1103806595200,7),(3455603180672,2199291691136,7),(2892662047104,2340758749312,7),(3459965257088,3303098286208,8),(3449060066048,150458073088,7),(1305972049042,1237219016850,7),(3451241104256,2349481328768,8),(4291149547264,288170704896,10),(3998819025664,1799726563328,8),(3459965257088,3440537239680,8),(3810105870108,288165462036,10),(3243777512269,907313152004,10),(4118805221115,628546601106,12),(4083900221147,78790787218,11),(4079537096151,5643174038,11),(4070810846159,563850510470,11)]) (by decide +kernel) (bc (Yv 0x943281202a468848059c9587508 z4 (by decide +kernel)) (bc (Yv 0x9462051c4a03682641a498087c7 z11 (by decide +kernel)) (bc (Yv 0x9462851c4a438827c1a09708647 z11 (by decide +kernel)) (bc (Yv 0x949948947a438027c19c65054c4 z19 (by decide +kernel)) (bc (Yv 0x94c2831c6a0a687701644a4b8088827c5 z38 (by decide +kernel)) (bc (Yv 0x943201242a066846c5a49807848 z4 (by decide +kernel)) (bc (Yv 0x949288287a03702641906704 z19 (by decide +kernel)) (bc (Yv 0x94b202245a0c6836c6649a4a8018447c7 z126 (by decide +kernel)) (bc (Yv 0x944a109cca5498820168d5098113852426ce54a852a0628370f58b893807 z65 (by decide +kernel)) (bc (Yv 0x944a42a019c320880668550724c84a6c954b z291 (by decide +kernel)) (bc (Yv 0x94994628c1c3a0768470a641a4880588b7c2 z26 (by decide +kernel)) (bc (Yv 0x944a1090ca5498820168d0898113852426ce94a852a0628370f70b893807 z65 (by decide +kernel)) (bc (Yv 0x946a5298a9029ce9888543cc55018579130948d48781338b50f z218 (by decide +kernel)) (bc (Yv 0x949a157586137176d6654a5b8de79989d85c7da9039cf8d278d8918507ce z416 (by decide +kernel)) (bc (Yv 0x94818628a289947a126107146d3651a577958998587d69039cd6cba4f7ce70c z439 (by decide +kernel)) (bc (Yv 0x94a186208289287a14610692713651a597958178987d69059049cf70b78d80ea0c z490 (by decide +kernel)) (bc (Yv 0x94a186208949947a146106926d3651905a597958178587d69cf6cb78d7cea0c z513 (by decide +kernel)) Nz))))))))))))))))))
abbrev us4094:List Nat:=[qn31,qn32,qn33,qn34,qn35,qn22,qn23,qn24,qn25,qn26,qn5]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z530:V 4095 1683 [240,3840,273,1092,2184] 8:=ePV (Q:=1683) (M:=4095) (A:=[240,3840,273,1092,2184]) (K:=8) (Tz:=1683) (Uz:=2412) (mQ:=qn9) (Gz:=133152) (Iz:=137316) (Lz:=[(170,4),(3003,7),(1911,7)]) (by decide +kernel) (bc (Yv 0xc11441c3 z0 (by decide +kernel)) (bc (Yv 0x481422450c91432c6007241 z123 (by decide +kernel)) (bc (Yv 0x46085004043182181249288247 z302 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4094:root 4094:=extension 4094 6 us4094 (fun w:Nat=>if w=4032 then qn31 else if w=258048 then qn32 else if w=16515072 then qn33 else if w=qn15 then qn34 else if w=qn16 then qn35 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(481036536880,137439084560,7),(1443310387212,275012124676,7),(3397788893212,82007031828,8),(3380340588556,1181250224132,7),(1443209699334,1374389542918,7),(3393426817048,2276735320080,7),(1443713138724,1099511758852,7),(2602750410808,2551210704912,8),(3674847961118,13287563286,10),(2594160443440,2199023386640,7),(2835756613649,2268820930576,7),(3533046810266,3376246947986,9),(1443813826602,1168365461506,8)]) (by decide +kernel) (bc (Yv 0x9069059049432c2281989448407 z11 (by decide +kernel)) (bc (Yv 0x9060c50849833c2381a096c8687 z11 (by decide +kernel)) (bc (Yv 0x904902081103a086c6685707a4c84a80988b z291 (by decide +kernel)) (bc (Yv 0x9090c8087a036c2681a46845804 z19 (by decide +kernel)) (bc (Yv 0x902901a08689647985386344 z83 (by decide +kernel)) (bc (Yv 0x9090c8107a43842881a066c5704 z19 (by decide +kernel)) (bc (Yv 0x906905084a03742681989448387 z11 (by decide +kernel)) (bc (Yv 0x9090c60cc1039873c444a401a488458cb882 z26 (by decide +kernel)) (bc (Yv 0x90a0c80861090479853c3381404342a0f6cd68b70e64ca548528108937d1 z334 (by decide +kernel)) (bc (Yv 0x906905904a438c2881989448407 z11 (by decide +kernel)) (bc (Yv 0x909008107a437828819c6485584 z19 (by decide +kernel)) (bc (Yv 0x9080c6107045944242283901a5084e88f7cda0c6ca70b649 z309 (by decide +kernel)) (bc (Yv 0x902144143901a0a74c6cb6499864483c7345 z530 (by decide +kernel)) Nz))))))))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z535:V qn0 176498 qa47 11:=ePV (Q:=176498) (M:=qn0) (A:=qa47) (K:=11) (Tz:=176498) (Uz:=872077) (mQ:=qn10) (Gz:=133152) (Iz:=141539) (Lz:=[(918428,8),(22197,8),(506895,9)]) (by decide +kernel) (bc (Yv 0x860c54434824c11c9247 z11 (by decide +kernel)) (bc (Yv 0x860050043032823811c9308247 z11 (by decide +kernel)) (bc (Yv 0x8c0090c304630a28734144b3c8482405 z38 (by decide +kernel)) Nz))) (by decide +kernel)
lemma z536:V qn37 10071449600 (inpA 3579) 11:=Yv 0x3c33014044453426cd60b70e74f64c8527908938d47d15488865895ca8c7 z535 (by decide +kernel)
lemma sol3579:root 3579:=killP (Ms:=qn37) (Ks:=11) (by decide +kernel) z536
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z541:V 65535 13446 [15,240,3840,4369,8738,34952] 10:=ePV (Q:=13446) (M:=65535) (A:=[15,240,3840,4369,8738,34952]) (K:=10) (Tz:=13446) (Uz:=52089) (mQ:=qn12) (Gz:=qn1) (Iz:=9054370) (Lz:=[(30471,8),(61152,8),(56784,8),(53469,8)]) (by decide +kernel) (bc (Yv 0x382303341288247305346384 z83 (by decide +kernel)) (bc (Yv 0x3863c53442832c2241189387 z11 (by decide +kernel)) (bc (Yv 0x3863c53042832c22011893c7 z11 (by decide +kernel)) (bc (Yv 0x3863c53043021893c7 z11 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z542:V 57797726261 5637275668 (inpA 3039) 10:=Yv 0x88f8d078d80e70b74c60968a407448785886783884782 z541 (by decide +kernel)
lemma sol3039:root 3039:=killP (Ms:=57797726261) (Ks:=10) (by decide +kernel) z542
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z546:V 63 12 [56,9,18] 4:=ePV (Q:=12) (M:=63) (A:=[56,9,18]) (K:=4) (Tz:=12) (Uz:=51) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(45,4)]) (by decide +kernel) (bc (Yv 0x82144143 z0 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z550:V 4095 1422 qa31 8:=ePV (Q:=1422) (M:=4095) (A:=qa31) (K:=8) (Tz:=1422) (Uz:=2673) (mQ:=qn9) (Gz:=133152) (Iz:=137507) (Lz:=[(2992,5),(3264,4),(3549,7)]) (by decide +kernel) (bc (Yv 0x1c31421012c6245204 z546 (by decide +kernel)) (bc (Yv 0x1c21812c4283 z0 (by decide +kernel)) (bc (Yv 0x1c62c90c31042c72c52882c2 z94 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z555:V 4095 3258 qa38 8:=ePV (Q:=3258) (M:=4095) (A:=qa38) (K:=8) (Tz:=3258) (Uz:=837) (mQ:=qn2) (Gz:=133152) (Iz:=145635) (Lz:=[(3536,5),(3598,5),(3808,5)]) (by decide +kernel) (bc (Yv 0x2c62042821c51c3181 z17 (by decide +kernel)) (bc (Yv 0x2c6244282245283281 z17 (by decide +kernel)) (bc (Yv 0x2c62442821c52c3181 z17 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z557:V qn0 451318 qa63 11:=ePV (Q:=451318) (M:=qn0) (A:=qa63) (K:=11) (Tz:=451318) (Uz:=597257) (mQ:=qn27) (Gz:=qn1) (Iz:=9054435) (Lz:=[(947072,8),(845600,8),(777239,9),(30653,9)]) (by decide +kernel) (bc (Yv 0x3893083472433023814c6445484 z19 (by decide +kernel)) (bc (Yv 0x3892883472431423814c63c5484 z19 (by decide +kernel)) (bc (Yv 0x3882c62853074cc40a3c944b444 z550 (by decide +kernel)) (bc (Yv 0x38c28930a34b104082103308145306347 z555 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z558:V 33814216735 14367326230 (inpA 3055) 11:=Yv 0x70f60b64c68d6ce8947907d181285358a846887508549 z557 (by decide +kernel)
lemma sol3055:root 3055:=killP (Ms:=33814216735) (Ks:=11) (by decide +kernel) z558
lemma z559:V 55616679987 1342316562 (inpA 3067) 10:=Yv 0x40f31044d70b60c74964a8877888c57c68c30047c1 z541 (by decide +kernel)
lemma sol3067:root 3067:=killP (Ms:=55616679987) (Ks:=10) (by decide +kernel) z559
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z561:V 4095 1713 [15,240,273,546,2184] 8:=ePV (Q:=1713) (M:=4095) (A:=[15,240,273,546,2184]) (K:=8) (Tz:=1713) (Uz:=2382) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(3549,8)]) (by decide +kernel) (bc (Yv 0x2832c12022862c51891c72c8 z4 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z565:V 4095 1964 qa26 8:=ePV (Q:=1964) (M:=4095) (A:=qa26) (K:=8) (Tz:=1964) (Uz:=2131) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(4088,8)]) (by decide +kernel) (bc (Yv 0x2892c82472c3282241106 z19 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z568:V 65535 55414 [15,240,3840,4369,8738,17476] 9:=ePV (Q:=55414) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (Tz:=55414) (Uz:=10121) (mQ:=qn4) (Gz:=32) (Iz:=32) (Lz:=[(56797,9)]) (by decide +kernel) (bc (Yv 0x3cc0c91ca3cb3041023033883051863c7 z555 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z570:V qn3 14441558 qa64 12:=ePV (Q:=14441558) (M:=qn3) (A:=qa64) (K:=12) (Tz:=14441558) (Uz:=19112873) (mQ:=qn43) (Gz:=qn1) (Iz:=9058531) (Lz:=[(31488960,9),(31458270,9),(27059225,9),(16235535,10)]) (by decide +kernel) (bc (Yv 0x5cb60c54958a5435841811c2347388605306 z561 (by decide +kernel)) (bc (Yv 0x5cb60c54958a5435841811c2587108546 z561 (by decide +kernel)) (bc (Yv 0x5cb0c234548850a5c43c760c3433864c9 z565 (by decide +kernel)) (bc (Yv 0x5d054e50d58f48c40a5c944b548486445507 z568 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z571:V 33814218719 14367326358 (inpA 3551) 12:=Yv 0x8588997d679581724928a1c71c62886d37146518906927ce80f70c6cb78d z570 (by decide +kernel)
lemma sol3551:root 3551:=killP (Ms:=33814218719) (Ks:=12) (by decide +kernel) z571
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z576:V 65535 31930 [15,240,61440,4369,8738,34952] 10:=ePV (Q:=31930) (M:=65535) (A:=[15,240,61440,4369,8738,34952]) (K:=10) (Tz:=31930) (Uz:=33605) (mQ:=qn12) (Gz:=qn1) (Iz:=9054370) (Lz:=[(1911,8),(61152,8),(60942,8),(56784,8)]) (by decide +kernel) (bc (Yv 0x283201242286204245189247288 z4 (by decide +kernel)) (bc (Yv 0x2892482c73833423c12c62c5244 z19 (by decide +kernel)) (bc (Yv 0x2892482c73833423c1386345 z19 (by decide +kernel)) (bc (Yv 0x2892882c73833023c12c6284 z19 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z577:V 31632654365 14366801940 (inpA 3567) 10:=Yv 0x6cb60968a70c0c30c210484f78d80e890547485506588 z576 (by decide +kernel)
lemma sol3567:root 3567:=killP (Ms:=31632654365) (Ks:=10) (by decide +kernel) z577
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z579:V 4095 872 [240,3840,546,1092,2184] 8:=ePV (Q:=872) (M:=4095) (A:=[240,3840,546,1092,2184]) (K:=8) (Tz:=872) (Uz:=3223) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(3549,8)]) (by decide +kernel) (bc (Yv 0x60852032822c1188 z11 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z583:V 4095 663 qa12 8:=ePV (Q:=663) (M:=4095) (A:=qa12) (K:=8) (Tz:=663) (Uz:=3432) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(3003,8)]) (by decide +kernel) (bc (Yv 0x1421c31012482c92c71450c6 z83 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z586:V 4095 1067 qa32 8:=ePV (Q:=1067) (M:=4095) (A:=qa32) (K:=8) (Tz:=1067) (Uz:=3028) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(3647,8)]) (by decide +kernel) (bc (Yv 0x1021430c12882c9247 z83 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z589:V qn0 209451 qa35 11:=ePV (Q:=209451) (M:=qn0) (A:=qa35) (K:=11) (Tz:=209451) (Uz:=839124) (mQ:=qn10) (Gz:=qn7) (Iz:=579479714) (Lz:=[(1014720,9),(31710,9),(885627,9),(642675,9),(507360,9)]) (by decide +kernel) (bc (Yv 0x1812031c224440948b44a4cc4c5347306388 z579 (by decide +kernel)) (bc (Yv 0x1811c32022441cb10c307346388 z579 (by decide +kernel)) (bc (Yv 0x18620724820540a48b4cc3c90c33c4 z583 (by decide +kernel)) (bc (Yv 0x1852c840b2463894cc1832444073ca z586 (by decide +kernel)) (bc (Yv 0x1812031c214440948b44a3cc3c5347306488 z579 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z590:V 67612434494 13287694358 (inpA 3835) 11:=Yv 0x3874093c844a3468118938528d47d068c70e6cd74f64b082104103705701 z589 (by decide +kernel)
lemma sol3835:root 3835:=killP (Ms:=67612434494) (Ks:=11) (by decide +kernel) z590
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z594:V 63 46 [7,9,36] 4:=ePV (Q:=46) (M:=63) (A:=[7,9,36]) (K:=4) (Tz:=46) (Uz:=17) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(27,4)]) (by decide +kernel) (bc (Yv 0x104103 z9 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z598:V 4095 3462 [15,240,273,1092,2184] 8:=ePV (Q:=3462) (M:=4095) (A:=[15,240,273,1092,2184]) (K:=8) (Tz:=3462) (Uz:=633) (mQ:=qn9) (Gz:=133152) (Iz:=137507) (Lz:=[(1799,5),(2570,4),(3003,7)]) (by decide +kernel) (bc (Yv 0x245204286 z594 (by decide +kernel)) (bc (Yv 0x2442c3241 z9 (by decide +kernel)) (bc (Yv 0x2492482c7046005043002241 z35 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z600:V qn0 450646 qa65 11:=ePV (Q:=450646) (M:=qn0) (A:=qa65) (K:=11) (Tz:=450646) (Uz:=597929) (mQ:=qn10) (Gz:=133152) (Iz:=141539) (Lz:=[(459214,8),(642656,8),(506895,9)]) (by decide +kernel) (bc (Yv 0x4024834411884050c6484 z83 (by decide +kernel)) (bc (Yv 0x4064c53c41832424012c9388287 z11 (by decide +kernel)) (bc (Yv 0x40a3c944b48c486445307348 z598 (by decide +kernel)) Nz))) (by decide +kernel)
lemma z601:V 33806092255 14361297046 (inpA 3935) 11:=Yv 0x7d18947908128531c728a1c620828964c70f60b68d6ce z600 (by decide +kernel)
lemma sol3935:root 3935:=killP (Ms:=33806092255) (Ks:=11) (by decide +kernel) z601
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z606:V qn0 179790 qa35 11:=ePV (Q:=179790) (M:=qn0) (A:=qa35) (K:=11) (Tz:=179790) (Uz:=868785) (mQ:=qn10) (Gz:=qn1) (Iz:=9054370) (Lz:=[(492015,9),(913248,9),(1014720,9),(24311,9)]) (by decide +kernel) (bc (Yv 0x18820620540c48a3c944b044 z550 (by decide +kernel)) (bc (Yv 0x18b20214524840c4833c64c940a341184387 z126 (by decide +kernel)) (bc (Yv 0x18b2021c524840c4834464c940a341304387 z126 (by decide +kernel)) (bc (Yv 0x18c1491ca1cb044082103188185306387 z555 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z607:V 59070443575 5374877718 (inpA 3963) 11:=Yv 0x34740930638844a7d18937908128d41043058cc58e88b50d5cf z606 (by decide +kernel)
lemma sol3963:root 3963:=killP (Ms:=59070443575) (Ks:=11) (by decide +kernel) z607
lemma z608:V qn37 10071449600 (inpA 4027) 11:=Yv 0x3074093c844a3467918938528d47d060c70e6cd74f64b8825845435c58c1 z589 (by decide +kernel)
lemma sol4027:root 4027:=killP (Ms:=qn37) (Ks:=11) (by decide +kernel) z608
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z613:V 65535 14214 qa2 10:=ePV (Q:=14214) (M:=65535) (A:=qa2) (K:=10) (Tz:=14214) (Uz:=51321) (mQ:=qn8) (Gz:=qn1) (Iz:=9054370) (Lz:=[(3003,8),(57582,8),(61152,8),(56784,8)]) (by decide +kernel) (bc (Yv 0x1c31011420c61042c92c7248 z4 (by decide +kernel)) (bc (Yv 0x1c31811423c63843453891c73c8 z4 (by decide +kernel)) (bc (Yv 0x1c31811423c63843452c9287248 z4 (by decide +kernel)) (bc (Yv 0x1c31811023c63843052c92872c8 z4 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z614:V 56922427445 5374345236 (inpA 2043) 10:=Yv 0x4483054073863843033028d078d88f80e5cc48958b50a z613 (by decide +kernel)
lemma sol2043:root 2043:=killP (Ms:=56922427445) (Ks:=10) (by decide +kernel) z614
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z620:V 511 141 qa20 6:=ePV (Q:=141) (M:=511) (A:=qa20) (K:=6) (Tz:=141) (Uz:=370) (mQ:=qn0) (Gz:=32) (Iz:=34) (Lz:=[(216,4)]) (by decide +kernel) (bc (Yv 0x1041031c2181 z9 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z622:V 4095 1625 qa12 8:=ePV (Q:=1625) (M:=4095) (A:=qa12) (K:=8) (Tz:=1625) (Uz:=2470) (mQ:=qn9) (Gz:=133152) (Iz:=137380) (Lz:=[(816,4),(3822,6),(3003,7)]) (by decide +kernel) (bc (Yv 0x144103242201 z9 (by decide +kernel)) (bc (Yv 0x1451c61840481890872422c3281 z366 (by decide +kernel)) (bc (Yv 0x1452482460c32c92442c7 z620 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z625:V qn0 176498 qa18 11:=ePV (Q:=176498) (M:=qn0) (A:=qa18) (K:=11) (Tz:=176498) (Uz:=872077) (mQ:=qn10) (Gz:=qn1) (Iz:=9054435) (Lz:=[(473536,8),(918428,8),(31710,9),(754423,9)]) (by decide +kernel) (bc (Yv 0x1c21832014484094873052c6344 z83 (by decide +kernel)) (bc (Yv 0x1c62452044434c2481449248447 z11 (by decide +kernel)) (bc (Yv 0x1c624818520730a38c38934b082384081383 z622 (by decide +kernel)) (bc (Yv 0x1c624818524744a4cc4093cb082444081 z622 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z626:V qn37 10071449600 (inpA 3575) 11:=Yv 0x5485ca4c74865896cd74f64c60b70e8528d47d17908937838457026c17c4 z625 (by decide +kernel)
lemma sol3575:root 3575:=killP (Ms:=qn37) (Ks:=11) (by decide +kernel) z626
lemma z627:V 67612434494 13287694358 (inpA 3582) 11:=Yv 0xc814a0470861096cd74f64c68b70e8528d47d18108938038457027417c4 z625 (by decide +kernel)
lemma sol3582:root 3582:=killP (Ms:=67612434494) (Ks:=11) (by decide +kernel) z627
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z632:V qn0 379690 qa66 11:=ePV (Q:=379690) (M:=qn0) (A:=qa66) (K:=11) (Tz:=379690) (Uz:=668885) (mQ:=qn29) (Gz:=qn1) (Iz:=9058532) (Lz:=[(855309,7),(721083,8),(908544,8),(489223,9)]) (by decide +kernel) (bc (Yv 0x4084c24850090c30c60072c1284 z123 (by decide +kernel)) (bc (Yv 0x4034c14421061c44c91c7448 z4 (by decide +kernel)) (bc (Yv 0x4094c84874032c22813063c5384 z19 (by decide +kernel)) (bc (Yv 0x40200430320148a30c38b389446408347485 z530 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z633:V 29451093723 10071310482 (inpA 3999) 11:=Yv 0x79118560d4898532470c36cf54b89454824471058c7d254664e88a z632 (by decide +kernel)
lemma sol3999:root 3999:=killP (Ms:=29451093723) (Ks:=11) (by decide +kernel) z633
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z640:V qn0 222596 qa67 11:=ePV (Q:=222596) (M:=qn0) (A:=qa67) (K:=11) (Tz:=222596) (Uz:=825979) (mQ:=qn27) (Gz:=qn5) (Iz:=37103745251) (Lz:=[(1048320,8),(1044495,8),(986895,8),(921312,8),(852189,8),(768944,9)]) (by decide +kernel) (bc (Yv 0x4c648c44940348428a2874413c538b348302 z100 (by decide +kernel)) (bc (Yv 0x4c648c40944344a0070413c538b308342 z102 (by decide +kernel)) (bc (Yv 0x4c648c44940340a047485408442 z102 (by decide +kernel)) (bc (Yv 0x4c64854441c31824c12c9288247 z11 (by decide +kernel)) (bc (Yv 0x4c64854041c3182481409487 z11 (by decide +kernel)) (bc (Yv 0x4cc3c94c31c640a3073c110444b348402345 z38 (by decide +kernel)) Nz)))))) (by decide +kernel)
lemma z641:V 62174761017 10070917136 (inpA 2015) 11:=Yv 0x8d41447505cc44879160d4896058521426ce54a74689360370f58b787 z640 (by decide +kernel)
lemma sol2015:root 2015:=killP (Ms:=62174761017) (Ks:=11) (by decide +kernel) z641
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z645:V 65535 34598 qa3 8:=ePV (Q:=34598) (M:=65535) (A:=qa3) (K:=8) (Tz:=34598) (Uz:=30937) (mQ:=qn4) (Gz:=133152) (Iz:=149604) (Lz:=[(41120,4),(4095,7),(119,4)]) (by decide +kernel) (bc (Yv 0x1421c13443c3 z0 (by decide +kernel)) (bc (Yv 0x14c1cb10918a044043188147 z90 (by decide +kernel)) (bc (Yv 0x184043002 z87 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z652:V qn3 14441558 qa68 12:=ePV (Q:=14441558) (M:=qn3) (A:=qa68) (K:=12) (Tz:=14441558) (Uz:=19112873) (mQ:=qn43) (Gz:=qn5) (Iz:=38177487139) (Lz:=[(507375,9),(15139264,8),(24118007,9),(31488960,9),(28340064,9),(984030,9)]) (by decide +kernel) (bc (Yv 0x18640e2ca1853cd28928849040c28744f48b z645 (by decide +kernel)) (bc (Yv 0x1831c12024064444855495875c8 z4 (by decide +kernel)) (bc (Yv 0x18824624554c60a50958b044602 z550 (by decide +kernel)) (bc (Yv 0x18824620554c60a5c958b544382341303 z550 (by decide +kernel)) (bc (Yv 0x18824620524754c60a5c950b544382341503 z550 (by decide +kernel)) (bc (Yv 0x18818620524740c44a4894cb044082081483 z550 (by decide +kernel)) Nz)))))) (by decide +kernel)
lemma z653:V 33814218719 14367326358 (inpA 3965) 12:=Yv 0x1c76517d64cc1c661079548b2496d38587ce24869281778d6ca71489980f z652 (by decide +kernel)
lemma sol3965:root 3965:=killP (Ms:=33814218719) (Ks:=12) (by decide +kernel) z653
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z660:V qn0 450646 qa44 11:=ePV (Q:=450646) (M:=qn0) (A:=qa44) (K:=11) (Tz:=450646) (Uz:=597929) (mQ:=qn10) (Gz:=qn5) (Iz:=37103745316) (Lz:=[(473536,7),(372064,7),(27482,8),(236775,8),(642656,8),(912411,9)]) (by decide +kernel) (bc (Yv 0x2c5402188306443189344481 z620 (by decide +kernel)) (bc (Yv 0x2c54021882863c3289344481287 z620 (by decide +kernel)) (bc (Yv 0x2c23433811882472c50c62c4 z83 (by decide +kernel)) (bc (Yv 0x2c640c1890432843ca40730544b z102 (by decide +kernel)) (bc (Yv 0x2c62853841832c22414093c84c7 z11 (by decide +kernel)) (bc (Yv 0x2c628834538704a00c0c934b4023c44814c3 z622 (by decide +kernel)) Nz)))))) (by decide +kernel)
lemma z661:V 33806092255 14361297046 (inpA 3951) 11:=Yv 0x64c60b68d6ce70f1c71c620824960a7d1790812853894 z660 (by decide +kernel)
lemma sol3951:root 3951:=killP (Ms:=33806092255) (Ks:=11) (by decide +kernel) z661
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z664:V 511 197 [7,56,146,292] 5:=ePV (Q:=197) (M:=511) (A:=[7,56,146,292]) (K:=5) (Tz:=197) (Uz:=314) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(455,5)]) (by decide +kernel) (bc (Yv 0x1862041c20051c1 z17 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z666:V 63 25 [3,12,42] 3:=ePV (Q:=25) (M:=63) (A:=[3,12,42]) (K:=3) (Tz:=25) (Uz:=38) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z668:V 511 225 [7,56,146,292] 5:=ePV (Q:=225) (M:=511) (A:=[7,56,146,292]) (K:=5) (Tz:=225) (Uz:=286) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(365,4)]) (by decide +kernel) (bc (Yv 0x1850c3206204202 z666 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z672:V 255 53 [15,34,68,136] 5:=ePV (Q:=53) (M:=255) (A:=[15,34,68,136]) (K:=5) (Tz:=53) (Uz:=202) (mQ:=65535) (Gz:=32) (Iz:=32) (Lz:=[(119,5)]) (by decide +kernel) (bc (Yv 0x106184102005 z17 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z674:V 4095 901 [15,240,546,1092,2184] 7:=ePV (Q:=901) (M:=4095) (A:=[15,240,546,1092,2184]) (K:=7) (Tz:=901) (Uz:=3194) (mQ:=qn2) (Gz:=qn1) (Iz:=8792161) (Lz:=[(1911,6),(3003,6),(3536,5),(3855,6)]) (by decide +kernel) (bc (Yv 0x207289248104286285 z664 (by decide +kernel)) (bc (Yv 0x2072c92480c3104246245 z668 (by decide +kernel)) (bc (Yv 0x2032822c11061851c4 z546 (by decide +kernel)) (bc (Yv 0x2052c8287246 z672 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z681:V qn3 6702123 qa69 12:=ePV (Q:=6702123) (M:=qn3) (A:=qa69) (K:=12) (Tz:=6702123) (Uz:=26852308) (mQ:=qn44) (Gz:=qn11) (Iz:=2443359439143) (Lz:=[(14680078,5),(31488030,8),(19943008,8),(15138830,8),(7576583,9),(7569639,9),(15744015,9)]) (by decide +kernel) (bc (Yv 0x5465c45825855c35c1 z17 (by decide +kernel)) (bc (Yv 0x5495cb60c58a6053473883060410c3604602 z674 (by decide +kernel)) (bc (Yv 0x5436015021862441852c9387288 z4 (by decide +kernel)) (bc (Yv 0x5495c85870430c20c1406485444 z19 (by decide +kernel)) (bc (Yv 0x5422c440354158a30c44b4095064483c7545 z530 (by decide +kernel)) (bc (Yv 0x54218440354158a1cc44b4095065083c7545 z530 (by decide +kernel)) (bc (Yv 0x54b5c25055883435463095ca0c1347 z126 (by decide +kernel)) Nz))))))) (by decide +kernel)
lemma z682:V 67612438462 13287694486 (inpA 3807) 12:=Yv 0x8168d98987d58572072ca2891c62c86917547136506d238c6cf68e68b64d0826c56c40816c3 z681 (by decide +kernel)
lemma sol3807:root 3807:=killP (Ms:=67612438462) (Ks:=12) (by decide +kernel) z682
def tc691:TreeB:=(.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (1542,3,[6,514])) (.bZ 80 (.leaf (37008,3,[144,32896])) (.leaf (3264,3,[192,2176])))) (.bZ 160 (.leaf (12291,3,[3,8194])) (.bZ 200 (.leaf (1632,3,[96,1088])) (.leaf (12336,3,[8224,12288]))))) (.bZ 360 (.bZ 280 (.leaf (3264,3,[192,1088])) (.bZ 320 (.leaf (12291,3,[8194,12288])) (.leaf (56784,5,[208,17616,34944,53248])))) (.bZ 400 (.leaf (2738,3,[176,546,2178])) (.bZ 440 (.leaf (4086,6,[240,546,1092,1638,2182])) (.leaf (30471,5,[7,17412,21765,28672])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (30576,4,[112,816,8736])) (.bZ 560 (.leaf (30471,5,[7,8706,17412,29186])) (.leaf (30576,5,[112,1904,8736,17472])))) (.bZ 640 (.leaf (30576,5,[112,8736,13104,28672])) (.bZ 680 (.leaf (30471,6,[7,17412,26118,28672])) (.leaf (48059,6,[176,8738,34955,45056,45067]))))) (.bZ 840 (.bZ 760 (.leaf (48059,6,[176,8738,13104,45056])) (.bZ 800 (.leaf (40400,6,[208,1088,3536,34944,34944])) (.leaf (4095,6,[240,546,2191,3279])))) (.bZ 920 (.bZ 880 (.leaf (48059,6,[187,8738,34952,45056,45067])) (.leaf (4095,6,[240,546,1268,2191]))) (.bZ 960 (.leaf (4095,6,[15,240,1092,2730,3276])) (.leaf (56784,4,[208,2448,34944])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc691:Xq12 65535 21666 tc691=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z691:V 65535 21666 qa42 9:=ePX (Q:=21666) (M:=65535) (A:=qa42) (K:=9) (Tz:=21666) (Uz:=43869) (mQ:=qn12) (Gz:=qn1) (Iz:=9058531) (Lz:=[(30471,6),(30576,6),(56784,6),(45243,7)]) (Xq10 (Xq11 tc691) oc691) (by decide +kernel) (bc (Yv 0x205246284008049087302343381 z366 (by decide +kernel)) (bc (Yv 0x205246284208249302343381 z366 (by decide +kernel)) (bc (Yv 0x2052c62842083023c3381 z366 (by decide +kernel)) (bc (Yv 0x91063030c71c43c1048342 z49 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z693:V qn3 5647946 qa70 12:=ePV (Q:=5647946) (M:=qn3) (A:=qa70) (K:=12) (Tz:=5647946) (Uz:=27906485) (mQ:=qn40) (Gz:=qn7) (Iz:=579750181) (Lz:=[(885627,7),(710304,8),(11895136,8),(7576583,9),(24871671,10)]) (by decide +kernel) (bc (Yv 0x3c64c54074880024c14c33ca3c940b3cc z262 (by decide +kernel)) (bc (Yv 0x3c64c54442833823013c9248247 z11 (by decide +kernel)) (bc (Yv 0x3c64054845035425c13c91883c7 z11 (by decide +kernel)) (bc (Yv 0x3c600828550744a08c30958b402404081543 z622 (by decide +kernel)) (bc (Yv 0x3c94cc40a44b10450d61054e58f145408186407 z691 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z694:V 64356331579 10071449618 (inpA 4015) 12:=Yv 0x61030648b79575430544a5cf8d96d20c38c854d85771354440984e89865184774c7d6 z693 (by decide +kernel)
lemma sol4015:root 4015:=killP (Ms:=64356331579) (Ks:=12) (by decide +kernel) z694
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z703:V qn0 176498 qa35 11:=ePV (Q:=176498) (M:=qn0) (A:=qa35) (K:=11) (Tz:=176498) (Uz:=872077) (mQ:=qn10) (Gz:=qn28) (Iz:=151907130821095) (Lz:=[(196800,4),(6336,4),(14798,7),(229607,7),(31710,9),(754423,9),(507360,9),(372075,9)]) (by decide +kernel) (bc (Yv 0x1821c1404443 z0 (by decide +kernel)) (bc (Yv 0x1821c12c4303 z0 (by decide +kernel)) (bc (Yv 0x1882c22c5189303306341 z123 (by decide +kernel)) (bc (Yv 0x1884024051894434464473c13c4 z123 (by decide +kernel)) (bc (Yv 0x1821c424320118a18c10b1c9186308387345 z530 (by decide +kernel)) (bc (Yv 0x1821c424314118a18c10b1494064484c73c5 z530 (by decide +kernel)) (bc (Yv 0x1841c21412032c830628534740c44a3c948b z291 (by decide +kernel)) (bc (Yv 0x1892c640c0434072843ca40834548b482 z26 (by decide +kernel)) Nz)))))))) (by decide +kernel)
lemma z704:V qn37 10071449600 (inpA 3959) 11:=Yv 0x4c75485ca4865893423c344530140464c6cd74f60b70e7d18528d4790893 z703 (by decide +kernel)
lemma sol3959:root 3959:=killP (Ms:=qn37) (Ks:=11) (by decide +kernel) z704
lemma z705:V 67612434494 13287694358 (inpA 3966) 11:=Yv 0x470c814a0861093423c344538140464c6cd74f68b70e7d18528d4810893 z703 (by decide +kernel)
lemma sol3966:root 3966:=killP (Ms:=67612434494) (Ks:=11) (by decide +kernel) z705
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z710:V 65535 13912 qa39 10:=ePV (Q:=13912) (M:=65535) (A:=qa39) (K:=10) (Tz:=13912) (Uz:=51623) (mQ:=qn4) (Gz:=qn1) (Iz:=8792226) (Lz:=[(65520,8),(56589,8),(3003,8),(61166,9)]) (by decide +kernel) (bc (Yv 0x2c620c2492831c410a1071013c530b348382 z100 (by decide +kernel)) (bc (Yv 0x2c62052842830022813c9308387 z11 (by decide +kernel)) (bc (Yv 0x2c62052442430021c92c7 z11 (by decide +kernel)) (bc (Yv 0x1c93c30c60c73410440483823c5 z38 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z711:V 62174760960 10070917120 (inpA 2031) 10:=Yv 0x74c6096ca70b4443013c24035c84855465878d078d84e88f z710 (by decide +kernel)
lemma sol2031:root 2031:=killP (Ms:=62174760960) (Ks:=10) (by decide +kernel) z711
lemma z712:V 62174760960 10070917120 (inpA 2039) 10:=Yv 0x5cc54948a58b4443c13024037486c56067078d084d78e88f z710 (by decide +kernel)
lemma sol2039:root 2039:=killP (Ms:=62174760960) (Ks:=10) (by decide +kernel) z712
lemma z713:V 65431388220 13287686164 (inpA 2046) 10:=Yv 0x14c0c908a10b4443c13824037486c56867078d084d80e88f z710 (by decide +kernel)
lemma sol2046:root 2046:=killP (Ms:=65431388220) (Ks:=10) (by decide +kernel) z713
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z719:V qn0 172622 qa71 11:=ePV (Q:=172622) (M:=qn0) (A:=qa71) (K:=11) (Tz:=172622) (Uz:=875953) (mQ:=qn27) (Gz:=qn7) (Iz:=579479780) (Lz:=[(28539,7),(820025,8),(506895,9),(492015,9),(754423,9)]) (by decide +kernel) (bc (Yv 0x80cb0c93862c334c387244381 z142 (by decide +kernel)) (bc (Yv 0x63c34c2481489248487 z11 (by decide +kernel)) (bc (Yv 0xa04908b0cc0860c53073483c2401443484 z598 (by decide +kernel)) (bc (Yv 0xa0c908b04c0c51c73c2481443404 z598 (by decide +kernel)) (bc (Yv 0x61080450873ca4cc40944b0023c4081 z622 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z720:V 59978772535 5637283862 (inpA 4030) 11:=Yv 0x14514460b74f64c68d70e7908d47d181289368680a7077487c9 z719 (by decide +kernel)
lemma sol4030:root 4030:=killP (Ms:=59978772535) (Ks:=11) (by decide +kernel) z720
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z722:V 4095 1713 [240,3840,273,546,2184] 7:=ePV (Q:=1713) (M:=4095) (A:=[240,3840,273,546,2184]) (K:=7) (Tz:=1713) (Uz:=2382) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(3549,7)]) (by decide +kernel) (bc (Yv 0x851822880c62832c90042812c7 z620 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z724:V 32767 6497 [992,31744,1057,2114,8456,16912] 8:=ePV (Q:=6497) (M:=32767) (A:=[992,31744,1057,2114,8456,16912]) (K:=8) (Tz:=6497) (Uz:=26270) (mQ:=qn36) (Gz:=32) (Iz:=32) (Lz:=[(15855,8)]) (by decide +kernel) (bc (Yv 0x30b34c34a3091c7308306305 z722 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z727:V 63 37 [12,48,21] 3:=ePV (Q:=37) (M:=63) (A:=[12,48,21]) (K:=3) (Tz:=37) (Uz:=26) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z729:V 511 346 qa24 5:=ePV (Q:=346) (M:=511) (A:=qa24) (K:=5) (Tz:=346) (Uz:=165) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(438,4)]) (by decide +kernel) (bc (Yv 0x821442060811031c5 z727 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z732:V 65535 55078 qa2 8:=ePV (Q:=55078) (M:=65535) (A:=qa2) (K:=8) (Tz:=55078) (Uz:=10457) (mQ:=qn4) (Gz:=2080) (Iz:=2210) (Lz:=[(48048,6),(57582,6)]) (by decide +kernel) (bc (Yv 0x1c31011423c93073482c63c4245 z729 (by decide +kernel)) (bc (Yv 0x1c31811423c93873480c6344345 z729 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z739:V 65535 34598 qa2 9:=ePV (Q:=34598) (M:=65535) (A:=qa2) (K:=9) (Tz:=34598) (Uz:=30937) (mQ:=qn4) (Gz:=qn1) (Iz:=9054370) (Lz:=[(48048,7),(57582,7),(61152,7),(56589,7)]) (by decide +kernel) (bc (Yv 0x1c52c23c83c62033093c4241347 z620 (by decide +kernel)) (bc (Yv 0x1c50c23c8186389184181347 z620 (by decide +kernel)) (bc (Yv 0x1c52c23c8186283389184241347 z620 (by decide +kernel)) (bc (Yv 0xc92c63c30073013c8285382 z49 (by decide +kernel)) Nz)))) (by decide +kernel)
def tc744:TreeB:=(.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (28192,4,[3584,17408,19456,24576])) (.bZ 80 (.leaf (24582,3,[2,6,16388])) (.leaf (771,3,[3,257])))) (.bZ 160 (.leaf (47648,4,[2560,6656,38912,45056])) (.bZ 200 (.leaf (24582,3,[16388,24576])) (.leaf (771,3,[257,768]))))) (.bZ 360 (.bZ 280 (.leaf (26214,5,[6,17476,24576,24678])) (.bZ 320 (.leaf (1357,3,[13,257,1092,1280])) (.leaf (2849,4,[257,2049,2816])))) (.bZ 400 (.leaf (45856,4,[4352,4864,32768,45056])) (.bZ 440 (.leaf (10784,3,[2048,2560,2592])) (.leaf (44576,4,[3584,35840,40960,41984])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (30576,5,[1792,4368,21840,28672])) (.bZ 560 (.leaf (25958,6,[6,256,1280,17732,24576])) (.leaf (30583,7,[7,1792,17476,21845,28672])))) (.bZ 640 (.leaf (30464,4,[4352,17408,28672])) (.bZ 680 (.leaf (45081,3,[9,4113,8201,45056])) (.leaf (61166,6,[14,3584,17476,34958,57344]))))) (.bZ 840 (.bZ 760 (.leaf (30583,7,[7,1792,1911,4369,17476])) (.bZ 800 (.leaf (30464,4,[1792,4352,17408])) (.leaf (48059,6,[11,2816,34952,45056,45329])))) (.bZ 920 (.bZ 880 (.leaf (57582,4,[16452,32910,57344])) (.leaf (28192,4,[2048,3584,17408,25600]))) (.bZ 960 (.leaf (30583,7,[7,1799,4369,17476,28672])) (.leaf (30496,5,[5888,17408,21760,28672])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc744:Xq12 65535 13829 tc744=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z744:V 65535 13829 qa3 9:=ePX (Q:=13829) (M:=65535) (A:=qa3) (K:=9) (Tz:=13829) (Uz:=51706) (mQ:=qn12) (Gz:=133152) (Iz:=137378) (Lz:=[(48059,7),(61166,7),(30583,8)]) (Xq10 (Xq11 tc744) oc744) (by decide +kernel) (bc (Yv 0x14804524b3421490c63c334700400a301 z149 (by decide +kernel)) (bc (Yv 0x14804534b2421490c63cc3c33c438a341 z149 (by decide +kernel)) (bc (Yv 0x4c24934310400a00730130534b348382 z100 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z746:V qn6 224489622 qa72 13:=ePV (Q:=224489622) (M:=qn6) (A:=qa72) (K:=13) (Tz:=224489622) (Uz:=849252201) (mQ:=qn41) (Gz:=qn5) (Iz:=38177753380) (Lz:=[(1040445312,9),(1040191422,9),(251720655,9),(460064448,9),(3994575,10),(1022365500,10)]) (by decide +kernel) (bc (Yv 0x2432c52842021c16cd74f70e68c64b3c844a409747706 z724 (by decide +kernel)) (bc (Yv 0x2432c52842021c16cd74f70e68c64b64814a689147686 z724 (by decide +kernel)) (bc (Yv 0x2481852072466d060d68f64e6cc60968b64a z732 (by decide +kernel)) (bc (Yv 0x24c1892831c654a4875814c46cb608702645 z38 (by decide +kernel)) (bc (Yv 0x2483cc55018530948d48738b50f24634a4ce z739 (by decide +kernel)) (bc (Yv 0x2460c254a6ce2c85445cc75020508150968d28750358b70f z744 (by decide +kernel)) Nz)))))) (by decide +kernel)
lemma z747:V 68719218687 14367326358 (inpA 3581) 13:=Yv 0x6d675861369571765485c8de79981b89d7da8508d278d80f8917ce z746 (by decide +kernel)
lemma sol3581:root 3581:=killP (Ms:=68719218687) (Ks:=13) (by decide +kernel) z747
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z749:V 4095 1281 [7,56,448,1170,2340] 8:=ePV (Q:=1281) (M:=4095) (A:=[7,56,448,1170,2340]) (K:=8) (Tz:=1281) (Uz:=2814) (mQ:=134217727) (Gz:=32) (Iz:=32) (Lz:=[(4039,8)]) (by decide +kernel) (bc (Yv 0x2462c5284003002189188 z11 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z752:V 4095 1729 qa12 8:=ePV (Q:=1729) (M:=4095) (A:=qa12) (K:=8) (Tz:=1729) (Uz:=2366) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(3003,8)]) (by decide +kernel) (bc (Yv 0x1c42432022c12c82c7 z11 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z756:V 4095 1289 qa27 8:=ePV (Q:=1289) (M:=4095) (A:=qa27) (K:=8) (Tz:=1289) (Uz:=2806) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(4039,8)]) (by decide +kernel) (bc (Yv 0x1c61852042832422c12492c8287 z11 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z759:V 4095 1355 qa49 7:=ePV (Q:=1355) (M:=4095) (A:=qa49) (K:=7) (Tz:=1355) (Uz:=2740) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(4088,7)]) (by decide +kernel) (bc (Yv 0x2c92462832471012c82452c2 z49 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z762:V 4095 1609 qa12 6:=ePV (Q:=1609) (M:=4095) (A:=qa12) (K:=6) (Tz:=1609) (Uz:=2486) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(1911,6)]) (by decide +kernel) (bc (Yv 0x145184048009087242003281 z366 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z767:V qn3 6702123 qa73 12:=ePV (Q:=6702123) (M:=qn3) (A:=qa73) (K:=12) (Tz:=6702123) (Uz:=26852308) (mQ:=qn44) (Gz:=9150170671482912) (Iz:=10579884821592291) (Lz:=[(744150,9),(16235520,9),(16220640,9),(11906400,9),(845625,8),(24894464,7),(24871648,7),(23812800,7),(7576800,7)]) (by decide +kernel) (bc (Yv 0x40a1842c704144b1c53080824cc406389303 z749 (by decide +kernel)) (bc (Yv 0x4063c54884472c228134430354a5095cc58b z752 (by decide +kernel)) (bc (Yv 0x4063c548844744240120448354a5095cc58b z752 (by decide +kernel)) (bc (Yv 0x4081822c554b4894833465cc3c734154450a z756 (by decide +kernel)) (bc (Yv 0x4cc24610338948b3850c23483ca3c4487 z759 (by decide +kernel)) (bc (Yv 0x4063c54c844754a50960c58b602581384303 z762 (by decide +kernel)) (bc (Yv 0x4064c93cc44318424740a1c154560850b582 z383 (by decide +kernel)) (bc (Yv 0x4061895434c424738a60144530b582 z383 (by decide +kernel)) (bc (Yv 0x4061852c854744a2c930c58b3c2401584503 z762 (by decide +kernel)) Nz))))))))) (by decide +kernel)
lemma z768:V 67612438462 13287694486 (inpA 3823) 12:=Yv 0x6917546507136d22072ca1c62892c88168d97d589885738c6cf34b68e64d0826c50816c46c3 z767 (by decide +kernel)
lemma sol3823:root 3823:=killP (Ms:=67612438462) (Ks:=12) (by decide +kernel) z768
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z770:V 255 91 [240,34,68,136] 5:=ePV (Q:=91) (M:=255) (A:=[240,34,68,136]) (K:=5) (Tz:=91) (Uz:=164) (mQ:=32767) (Gz:=32) (Iz:=32) (Lz:=[(119,5)]) (by decide +kernel) (bc (Yv 0x6084183 z17 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z773:V 4095 3258 qa41 6:=ePV (Q:=3258) (M:=4095) (A:=qa41) (K:=6) (Tz:=3258) (Uz:=837) (mQ:=qn2) (Gz:=32) (Iz:=33) (Lz:=[(1365,5)]) (by decide +kernel) (bc (Yv 0x103002201186284 z546 (by decide +kernel)) Nz) (by decide +kernel)
def tc779:TreeB:=(.bZ 240 (.bZ 120 (.bZ 40 (.leaf (36873,3,[32776,36864])) (.bZ 80 (.leaf (39168,3,[2304,34816])) (.leaf (39168,3,[34816,36864])))) (.bZ 160 (.leaf (12291,3,[3,8194])) (.bZ 200 (.leaf (12339,4,[3,8226,12288])) (.leaf (12307,5,[8194,12288,12291]))))) (.bZ 360 (.bZ 280 (.leaf (1360,3,[80,1088])) (.bZ 320 (.leaf (56784,6,[2448,3328,34944,53248])) (.leaf (39321,5,[153,34952,36873])))) (.bZ 440 (.bZ 400 (.leaf (56784,6,[208,3328,17472,34944])) (.leaf (40413,6,[1101,3328,34952,36864]))) (.bZ 480 (.leaf (1911,6,[546,1092,1792,1799])) (.leaf (1360,3,[272,1280]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc779:Xq12 65535 23738 tc779=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z779:V 65535 23738 [15,3840,61440,8738,17476,34952] 10:=ePX (Q:=23738) (M:=65535) (A:=[15,3840,61440,8738,17476,34952]) (K:=10) (Tz:=23738) (Uz:=41797) (mQ:=qn4) (Gz:=qn5) (Iz:=35996186852) (Lz:=[(61680,6),(4095,7),(53469,7),(56784,8),(30583,9),(48059,9)]) (Xq10 (Xq11 tc779) oc779) (by decide +kernel) (bc (Yv 0x1011831421c43053873463c8 z770 (by decide +kernel)) (bc (Yv 0x0 z773 (by decide +kernel)) (bc (Yv 0x1061851c40030021c13093883c7 z302 (by decide +kernel)) (bc (Yv 0x1091883033823c11062852c4 z19 (by decide +kernel)) (bc (Yv 0x10220400330114a14c10b349186108307385 z530 (by decide +kernel)) (bc (Yv 0x10c00a30b1443433c7 z555 (by decide +kernel)) Nz)))))) (by decide +kernel)
lemma z780:V 29451091995 10071310354 (inpA 4023) 10:=Yv 0x4855474c658878d84f7ce8900c34846096cb64a70c z779 (by decide +kernel)
lemma sol4023:root 4023:=killP (Ms:=29451091995) (Ks:=10) (by decide +kernel) z780
def tc786:TreeB:=(.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (43520,3,[2560,34816])) (.leaf (43520,3,[34816,40960]))) (.bZ 120 (.leaf (12291,3,[4097,12288])) (.leaf (1632,3,[96,1088])))) (.bZ 240 (.bZ 200 (.leaf (12291,3,[3,4097])) (.leaf (12323,5,[4097,12288,12291]))) (.bZ 280 (.leaf (12339,4,[3,4113,12288])) (.leaf (12835,5,[35,4097,12291]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (61152,6,[2720,3584,34944,57344])) (.leaf (30320,5,[112,5648,17472,28672]))) (.bZ 440 (.leaf (49288,3,[16392,49152])) (.leaf (1632,3,[1088,1536])))) (.bZ 560 (.bZ 520 (.leaf (14199,6,[1095,1792,4369,12288])) (.leaf (1911,6,[273,1092,1792,1799]))) (.bZ 600 (.leaf (61695,6,[4113,16463,49359,61440])) (.leaf (1632,3,[544,1536]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc786:Xq12 65535 27825 tc786=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z786:V 65535 27825 qa3 10:=ePX (Q:=27825) (M:=65535) (A:=qa3) (K:=10) (Tz:=27825) (Uz:=37710) (mQ:=qn8) (Gz:=qn7) (Iz:=562440421) (Lz:=[(57568,5),(28791,7),(61152,8),(30583,9),(48059,9)]) (Xq10 (Xq11 tc786) oc786) (by decide +kernel) (bc (Yv 0x1841c23453833c1 z17 (by decide +kernel)) (bc (Yv 0x185184043349388307 z302 (by decide +kernel)) (bc (Yv 0x1491883433823c12462852c4 z19 (by decide +kernel)) (bc (Yv 0x14224414334110a20c34b309186348385 z530 (by decide +kernel)) (bc (Yv 0x14924604c34310724400a30104530b3c2 z26 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z787:V 32723437440 13293322368 (inpA 3831) 10:=Yv 0x5065475884c520224328458180e84f8907cd68a6cb70c649 z786 (by decide +kernel)
lemma sol3831:root 3831:=killP (Ms:=32723437440) (Ks:=10) (by decide +kernel) z787
lemma z788:V 32715694110 13287563286 (inpA 3838) 10:=Yv 0x860c71080453823c340434180e84f8907cd68a6cb70c649 z786 (by decide +kernel)
lemma sol3838:root 3838:=killP (Ms:=32715694110) (Ks:=10) (by decide +kernel) z788
lemma z789:V 29451093696 10071310464 (inpA 3063) 10:=Yv 0x5865474884c528224354448170e6cf61064d88a84b78c7c9 z786 (by decide +kernel)
lemma sol3063:root 3063:=killP (Ms:=29451093696) (Ks:=10) (by decide +kernel) z789
lemma z790:V 32715694110 13287563286 (inpA 3070) 10:=Yv 0x1060c70880454023c338434170e6cf69064d88a84b80c7c9 z786 (by decide +kernel)
lemma sol3070:root 3070:=killP (Ms:=32715694110) (Ks:=10) (by decide +kernel) z790
def tc796:TreeB:=(.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (574464,3,[17408,33792])) (.leaf (557073,3,[32769,557056]))) (.bZ 120 (.leaf (574464,3,[33792,557056])) (.leaf (786456,3,[24,262152])))) (.bZ 240 (.bZ 200 (.leaf (19008,3,[576,2112])) (.leaf (196740,3,[65540,196608]))) (.bZ 280 (.leaf (20032,5,[1024,17920,19456])) (.bZ 320 (.leaf (577120,6,[2112,19456,33824,557056])) (.leaf (688277,5,[21,149,32769,131204])))))) (.bZ 560 (.bZ 440 (.bZ 400 (.leaf (20083,5,[627,1057,2131])) (.leaf (26650,4,[2050,8200,26624]))) (.bZ 480 (.leaf (744128,6,[704,22528,67648,135296])) (.bZ 520 (.leaf (623219,4,[32801,557600,622592])) (.leaf (623219,4,[32801,65619,622592]))))) (.bZ 640 (.bZ 600 (.leaf (984030,6,[65630,196830,262408,983040])) (.leaf (27482,6,[2114,8456,26624,26650]))) (.bZ 680 (.leaf (20083,6,[19,627,1057,2114])) (.bZ 720 (.leaf (805696,6,[18432,280832,786432,788544])) (.leaf (1012702,7,[28672,65630,135300,270600,983040])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc796:Xq12 qn0 450646 tc796=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z796:V qn0 450646 qa6 11:=ePX (Q:=450646) (M:=qn0) (A:=qa6) (K:=11) (Tz:=450646) (Uz:=597929) (mQ:=qn10) (Gz:=qn7) (Iz:=562968869) (Lz:=[(623219,6),(30653,7),(744128,8),(642656,8),(980925,10)]) (Xq10 (Xq11 tc796) oc796) (by decide +kernel) (bc (Yv 0x2451844c83c9407242003241 z366 (by decide +kernel)) (bc (Yv 0x24514820620724124424238928c34a30b z161 (by decide +kernel)) (bc (Yv 0x2461c51843833022c14c9448407 z11 (by decide +kernel)) (bc (Yv 0x2462451843832822c14c93c8407 z11 (by decide +kernel)) (bc (Yv 0x2484d038c1041454cd28924644e4ca08228748f44b4c3 z105 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z797:V 33806092255 14361297046 (inpA 3069) 11:=Yv 0x28a18620828928770f60b68d6ce64c8947908128537d1 z796 (by decide +kernel)
lemma sol3069:root 3069:=killP (Ms:=33806092255) (Ks:=11) (by decide +kernel) z797
def tc803:TreeB:=(.bZ 640 (.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (43520,3,[34816,40960])) (.leaf (43520,3,[2560,34816]))) (.bZ 120 (.leaf (1632,3,[1088,1536])) (.leaf (2313,3,[257,2304])))) (.bZ 240 (.bZ 200 (.leaf (20485,3,[4097,20480])) (.leaf (44782,6,[224,1092,3584,34952,40960]))) (.bZ 280 (.leaf (1632,3,[96,1088])) (.leaf (57568,4,[16448,32896,57344]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (12291,3,[3,4097])) (.leaf (45059,5,[32768,40962,45056]))) (.bZ 440 (.leaf (47627,6,[2560,4097,34824,45056])) (.leaf (1911,6,[112,273,1365,1792])))) (.bZ 560 (.bZ 520 (.leaf (12386,5,[64,98,4192])) (.leaf (3816,5,[224,232,1088,2184]))) (.bZ 600 (.leaf (2313,3,[2056,2304])) (.leaf (61166,7,[3584,17476,34952,57344,57568])))))) (.bZ 960 (.bZ 800 (.bZ 720 (.bZ 680 (.leaf (47883,6,qa55)) (.leaf (4095,6,[273,497,1092,2553,3840]))) (.bZ 760 (.leaf (1392,5,[272,1280,1360])) (.leaf (52974,7,[224,3584,34952,49152,50244])))) (.bZ 880 (.bZ 840 (.leaf (1911,5,[112,1092,1792,1809])) (.leaf (65295,7,[2827,3840,4353,34824,61440]))) (.bZ 920 (.leaf (28791,6,[112,119,4113,16452])) (.leaf (47883,6,qa56))))) (.bZ 1120 (.bZ 1040 (.bZ 1000 (.leaf (43946,6,[416,2816,34952,40960])) (.leaf (28787,6,[4113,16448,28672,28784]))) (.bZ 1080 (.leaf (61166,7,[3584,3808,17476,34952,57344])) (.leaf (59116,6,[224,1536,17476,32904,57344])))) (.bZ 1200 (.bZ 1160 (.leaf (1911,4,[1092,1542,1792])) (.leaf (47873,5,[2816,4353,34816,45056]))) (.bZ 1240 (.leaf (22023,6,[1536,5633,20480,21508])) (.bZ 1280 (.leaf (47883,6,[4353,39177,45056,45067])) (.leaf (61166,7,[3584,17476,34952,57344,60942]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc803:Xq12 65535 27825 tc803=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z803:V 65535 27825 qa29 10:=ePX (Q:=27825) (M:=65535) (A:=qa29) (K:=10) (Tz:=27825) (Uz:=37710) (mQ:=qn8) (Gz:=qn7) (Iz:=562702630) (Lz:=[(12291,4),(1911,6),(61166,8),(47883,8),(30583,9)]) (Xq10 (Xq11 tc803) oc803) (by decide +kernel) (bc (Yv 0x44003342301 z9 (by decide +kernel)) (bc (Yv 0x45086004248289287082283281 z366 (by decide +kernel)) (bc (Yv 0x4624c04934334428a3813453c2 z100 (by decide +kernel)) (bc (Yv 0x460c50043433c23012492c8247 z11 (by decide +kernel)) (bc (Yv 0x4624834504700a20c30934b082344381 z622 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z804:V 32723437440 13293322368 (inpA 3837) 10:=Yv 0x20268a80e5061c16497cd4c528470c8905886836cb84f547 z803 (by decide +kernel)
lemma sol3837:root 3837:=killP (Ms:=32723437440) (Ks:=10) (by decide +kernel) z804
lemma z805:V 29451093696 10071310464 (inpA 4029) 10:=Yv 0x18260a78e4861c16497cd4c528470c8905886036cb84f547 z803 (by decide +kernel)
lemma sol4029:root 4029:=killP (Ms:=29451093696) (Ks:=10) (by decide +kernel) z805
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z809:V 65535 10129 [240,3840,61440,4369,8738,17476] 8:=ePV (Q:=10129) (M:=65535) (A:=[240,3840,61440,4369,8738,17476]) (K:=8) (Tz:=10129) (Uz:=55406) (mQ:=qn4) (Gz:=133152) (Iz:=137314) (Lz:=[(45243,6),(61152,7),(65295,7)]) (by decide +kernel) (bc (Yv 0xc50460043c83493073c23c3 z366 (by decide +kernel)) (bc (Yv 0x3c92c61c33872843813482452c2 z49 (by decide +kernel)) (bc (Yv 0xcb0850480023cc3863493033ca3c7341 z177 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z821:V 65535 29570 qa74 9:=ePV (Q:=29570) (M:=65535) (A:=qa74) (K:=9) (Tz:=29570) (Uz:=35965) (mQ:=qn4) (Gz:=qn5) (Iz:=37086701733) (Lz:=[(2720,4),(3003,7),(45243,7),(56784,7),(57582,7),(61152,7)]) (by decide +kernel) (bc (Yv 0x2c41c2243141 z45 (by decide +kernel)) (bc (Yv 0xc92c61c30071010482452c2 z49 (by decide +kernel)) (bc (Yv 0xc93c61c30073041010483453c2 z49 (by decide +kernel)) (bc (Yv 0x2c93c61c32873842812c8305302 z49 (by decide +kernel)) (bc (Yv 0xc93c61c31c73841c10483453c2 z49 (by decide +kernel)) (bc (Yv 0x2c93c61c32873842812483453c2 z49 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z826:V qn0 433222 qa6 9:=ePV (Q:=433222) (M:=qn0) (A:=qa6) (K:=9) (Tz:=433222) (Uz:=615353) (mQ:=qn10) (Gz:=qn1) (Iz:=9054370) (Lz:=[(754423,7),(913248,7),(984030,7),(980925,7)]) (by decide +kernel) (bc z476 (bc (Yv 0x2462052472483823412832c44ca4893cb40c z262 (by decide +kernel)) (bc (Yv 0x2462051c72020c12044ca48944b40c z262 (by decide +kernel)) (bc (Yv 0x2482052472100cd00e08f0842824cc48948a44b z462 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z828:V qn3 13879366 qa34 11:=ePV (Q:=13879366) (M:=qn3) (A:=qa34) (K:=11) (Tz:=13879366) (Uz:=19675065) (mQ:=qn40) (Gz:=qn5) (Iz:=35996182692) (Lz:=[(709653,7),(24141559,9),(29224800,9),(32472000,9),(31388701,10),(33522687,10)]) (by decide +kernel) (bc (Yv 0x1094c63830073c4281388445302 z49 (by decide +kernel)) (bc (Yv 0x24610860738524e01050f28d50a08c58b589602604543541 z371 (by decide +kernel)) (bc (Yv 0x2464c860738520e4905cf20d48c50b509602404543481 z371 (by decide +kernel)) (bc (Yv 0x2464c860738520e4905cf20d4ca44c58b602404543441 z371 (by decide +kernel)) (bc (Yv 0x1044cc61038810348b5cf34760950d48548244a58e506 z821 (by decide +kernel)) (bc (Yv 0x4cf48e3cb44d40c6145d3510592551 z826 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z833:V 65535 14342 qa2 8:=ePV (Q:=14342) (M:=65535) (A:=qa2) (K:=8) (Tz:=14342) (Uz:=51193) (mQ:=qn39) (Gz:=32) (Iz:=31) (Lz:=[(65295,9)]) (by decide +kernel) (bc (Yv 0x2c42022812432c82862452073cc30a38934b z61 (by decide +kernel)) Nz) (by decide +kernel)
def tc837:TreeB:=(.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (657920,3,[131584,655360])) (.leaf (43520,3,[2560,8704]))) (.bZ 120 (.leaf (2570,3,[10,514])) (.leaf (2570,3,[514,2560])))) (.bZ 240 (.bZ 200 (.leaf (657920,3,[2560,131584])) (.leaf (48059,6,[11,2816,4369,13107,45056]))) (.bZ 280 (.leaf (48042,6,[10,2816,4362,8738,45056])) (.bZ 320 (.leaf (978656,6,[3584,57344,279616,419424,917504])) (.leaf (48059,6,[11,2816,4369,8738,45067])))))) (.bZ 560 (.bZ 440 (.bZ 400 (.leaf (978656,6,[3584,57344,139808,917504,934976])) (.leaf (454304,6,[57344,139808,279552,282112,393216]))) (.bZ 480 (.leaf (921326,6,[3584,131618,263236,917504,917518])) (.bZ 520 (.leaf (978656,6,[57344,139808,279616,917504,975072])) (.leaf (48059,6,[11,4369,8738,45056,45243]))))) (.bZ 640 (.bZ 600 (.leaf (61152,5,[3584,8736,43680,57344])) (.leaf (52224,3,[17408,49152]))) (.bZ 680 (.leaf (978656,6,[3584,139808,279616,917504,974848])) (.bZ 720 (.leaf (978656,6,[3584,57344,61152,139808,279616])) (.leaf (723899,7,[2816,2827,65809,131618,720896])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc837:Xq12 qn0 227334 tc837=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z837:V qn0 227334 qa33 10:=ePX (Q:=227334) (M:=qn0) (A:=qa33) (K:=10) (Tz:=227334) (Uz:=821241) (mQ:=qn27) (Gz:=qn1) (Iz:=9320545) (Lz:=[(908765,9),(987135,9),(48059,7),(978656,7)]) (Xq10 (Xq11 tc837) oc837) (by decide +kernel) (bc (Yv 0x1c30cc4cf3c90c610110a40d4073c44021cb48e4c84c5 z52 (by decide +kernel)) (bc (Yv 0x4d040d48f44e z833 (by decide +kernel)) (bc (Yv 0x1c50c83cb2c200730a2012c934c303 z386 (by decide +kernel)) (bc (Yv 0x1c54c83cb2c218448738a3c144934c383 z386 (by decide +kernel)) Nz)))) (by decide +kernel)
def tc844:TreeB:=(.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (574464,3,[33792,557056])) (.bZ 80 (.leaf (196800,3,[131200,196608])) (.leaf (642656,5,[19456,20064,33824,67648])))) (.bZ 160 (.leaf (24600,3,[8200,24576])) (.bZ 200 (.leaf (20500,3,[20,4100])) (.leaf (655501,3,[13,131204,131205,655368]))))) (.bZ 360 (.bZ 280 (.leaf (26425,4,[1081,8456,25600])) (.bZ 320 (.leaf (574464,3,[17408,33792])) (.leaf (642656,5,[19456,33824,622592,624704])))) (.bZ 400 (.leaf (947100,6,[28,21140,28672,135300,917504])) (.bZ 440 (.leaf (710277,6,[5,21504,33793,135300,688128])) (.leaf (845625,6,[25600,33825,270600,819200,819225])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (98400,3,[32800,98304])) (.bZ 560 (.leaf (642656,5,[33824,67648,622592,623200])) (.leaf (642675,6,[19456,33843,67650,622592])))) (.bZ 640 (.leaf (984030,6,[30,131204,196806,983040,983304])) (.bZ 680 (.leaf (642656,4,[33824,557600,622592])) (.leaf (25898,5,[1066,8456,25600,25602]))))) (.bZ 840 (.bZ 760 (.leaf (845625,6,[25,25600,270600,811800,819200])) (.bZ 800 (.leaf (22197,4,[1077,4228,21504])) (.leaf (947100,6,[28,135300,917504,925960,946176])))) (.bZ 920 (.bZ 880 (.leaf (845625,7,[25600,33825,270600,819200,819225])) (.leaf (710325,6,[21504,135300,676480,688128]))) (.bZ 960 (.leaf (710325,7,[21504,21525,33825,135300,688128])) (.leaf (642656,4,[20064,33824,85056])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc844:Xq12 qn0 182350 tc844=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z844:V qn0 182350 qa6 10:=ePX (Q:=182350) (M:=qn0) (A:=qa6) (K:=10) (Tz:=182350) (Uz:=866225) (mQ:=qn27) (Gz:=qn7) (Iz:=562436388) (Lz:=[(642656,6),(744128,6),(777975,9),(1014750,9),(979997,9)]) (Xq10 (Xq11 tc844) oc844) (by decide +kernel) (bc (Yv 0x2451844c83c94073822832c1 z366 (by decide +kernel)) (bc (Yv 0x2451c61844c84494073823032c1 z366 (by decide +kernel)) (bc (Yv 0x2461084c738524e01000f28d00a08c44b4494c24c4403401 z371 (by decide +kernel)) (bc (Yv 0x2444d010c38820348f24b34748244e20a30644140d489 z809 (by decide +kernel)) (bc (Yv 0x3842823413031083463853074cc3ca48944b z61 (by decide +kernel)) Nz))))) (by decide +kernel)
def tc848:TreeB:=(.bZ 1280 (.bZ 640 (.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (8785920,3,[135168,266240])) (.leaf (9853189,6,[5,151552,266241,1065220,9699328]))) (.bZ 120 (.leaf (147492,3,[16388,147456])) (.leaf (147492,3,[36,16388])))) (.bZ 240 (.bZ 200 (.leaf (553783296,3,[16781312,553648128])) (.leaf (553783296,3,[135168,16781312]))) (.bZ 280 (.leaf (153957,4,[4197,16644,151552])) (.leaf (9853285,6,[37,266305,1065220,9699328,9701733]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (8785920,3,[266240,8650752])) (.leaf (9853285,6,[37,151552,153957,266305,1065220]))) (.bZ 440 (.leaf (9853285,6,[151552,266341,1065220,9699328])) (.leaf (11983725,7,[184320,266305,1065220,2130477,11796480])))) (.bZ 560 (.bZ 520 (.leaf (10141952,5,[180224,704512,1065216,9994240])) (.leaf (9853285,6,[151552,266305,1065220,9699328,9853248]))) (.bZ 600 (.leaf (9853285,6,[37,151552,266305,1065220,9699365])) (.leaf (9853285,7,[151552,151589,266305,1065220,9699328])))))) (.bZ 960 (.bZ 800 (.bZ 720 (.bZ 680 (.leaf (13844480,5,[212992,1064960,9584640])) (.leaf (11983725,6,qa75))) (.bZ 760 (.leaf (738378284,5,[180224,67125252,134251052,738197504])) (.leaf (9853285,6,[151552,266341,1065220,9850880])))) (.bZ 880 (.bZ 840 (.leaf (11983725,7,[45,184320,266305,1065220,11829768])) (.leaf (9584932,5,[147456,147492,1065220,9584640]))) (.bZ 920 (.leaf (566493248,4,[8650816,12845056,17039424])) (.leaf (9853285,7,[37,151552,266305,1065220,9850880]))))) (.bZ 1120 (.bZ 1040 (.bZ 1000 (.leaf (9853252,6,[151552,266308,1065220,9699328,9701700])) (.leaf (732695232,6,[2752,17039424,34078848,136315392,721420288]))) (.bZ 1080 (.leaf (738380044,6,[12,180224,67125508,134250504,738197504])) (.leaf (835132480,6,[200704,8788032,12845056,17043520,822284288])))) (.bZ 1200 (.bZ 1160 (.leaf (566696000,6,[200704,12845056,17043520,557907968,558043136])) (.leaf (191406,5,[2860,16644,33326,188416]))) (.bZ 1240 (.leaf (46661632,3,[34078720,37748736])) (.leaf (12249984,5,[188416,1065216,11537152,12091904]))))))) (.bZ 1920 (.bZ 1600 (.bZ 1440 (.bZ 1360 (.bZ 1320 (.leaf (637692288,5,[155648,33562752,67125504,637534208])) (.leaf (11983725,7,qa75))) (.bZ 1400 (.leaf (10918505,5,[167936,266305,2265641,10781225])) (.leaf (954437120,7,[229376,232960,136348160,272696320,939524096])))) (.bZ 1520 (.bZ 1480 (.leaf (11983725,7,[184320,266305,1065220,2130477,11829805])) (.leaf (699316928,6,[700544,11272192,17043520,136348160,687865856]))) (.bZ 1560 (.leaf (562436160,5,[8652864,8785920,17043520])) (.leaf (10385895,7,[159744,266343,684162,1065220,10223616]))))) (.bZ 1760 (.bZ 1680 (.bZ 1640 (.leaf (8854545,6,[66576,200704,266241,8650752,8650769])) (.leaf (715827840,5,[11012736,34250880,145261056,704643072]))) (.bZ 1720 (.leaf (11983725,7,[266305,1065220,2130477,11796480,11799405])) (.leaf (939757112,7,[229376,232960,134251016,268502032,939524096])))) (.bZ 1840 (.bZ 1800 (.leaf (11983725,7,[184320,266305,1065220,9853248,11796480])) (.leaf (698784320,7,[167936,17043520,136348160,687865856,687868480]))) (.bZ 1880 (.leaf (704817834,5,[2730,33726594,134251050,704643072])) (.leaf (13045809,6,[200704,200753,266241,4259856])))))) (.bZ 2240 (.bZ 2080 (.bZ 2000 (.bZ 1960 (.leaf (835132480,6,[200704,13045760,17043520,826344448])) (.leaf (822287473,6,[3185,200704,16781377,268502032,822083633]))) (.bZ 2040 (.leaf (818088960,5,[199680,272696320,805502976,817889280])) (.leaf (671252608,5,[163840,134250496,671252480])))) (.bZ 2160 (.bZ 2120 (.leaf (11983725,6,[184320,1065220,2282029,2396781,11796480])) (.leaf (33554482,3,[33554434,33554448]))) (.bZ 2200 (.leaf (604195124,6,[52,2340,212992,67125508,604045328])) (.leaf (872631604,7,[52,3380,67125508,268502032,872415232]))))) (.bZ 2400 (.bZ 2320 (.bZ 2280 (.leaf (9853285,7,[37,151589,266305,1065220,9699328])) (.leaf (886263040,7,[212992,13844480,68174080,272696320,872415232]))) (.bZ 2360 (.leaf (738380588,7,[180224,67125508,134251016,738197504,738200320])) (.leaf (834928689,5,[17039361,272629776,822083584,822083633])))) (.bZ 2480 (.bZ 2440 (.leaf (704817792,6,[2688,172032,33562752,134251008])) (.leaf (587348160,6,[16781376,33562752,587202560,587204800]))) (.bZ 2520 (.leaf (702978112,7,[167936,14942208,17043520,136347648,692060160])) (.leaf (13048945,7,[49,200704,266305,8788065,12845056]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc848:Xq12 qn6 224272534 tc848=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z848:V qn6 224272534 qa76 13:=ePX (Q:=224272534) (M:=qn6) (A:=qa76) (K:=13) (Tz:=224272534) (Uz:=849469289) (mQ:=qn41) (Gz:=qn11) (Iz:=2373548914788) (Lz:=[(920350080,9),(801045487,12),(937168375,10),(903306613,11),(922975735,11),(1005567680,11),(1056698240,11)]) (Xq10 (Xq11 tc848) oc848) (by decide +kernel) (bc (Yv 0x2c47505cc44828370f58b40720268e50a70644164d4c9685 z809 (by decide +kernel)) (bc (Yv 0x2ca1455d475944f2c95536d83ce18655075530b2c875269774d2c76d165664c z828 (by decide +kernel)) (bc (Yv 0x2ca2891862882877547136106926512852845cf58e70b50d74c z479 (by decide +kernel)) (bc (Yv 0x2c81447545d044c18561148d48928728371358f60b70660269250e58a z837 (by decide +kernel)) (bc (Yv 0x2ca28918628828744f40e30b44d40c754713610692651685684 z844 (by decide +kernel)) (bc (Yv 0x2ca2892c618844f40e3cb40c7547136d06126515c5584541703742 z844 (by decide +kernel)) (bc (Yv 0x2ca2892c628828744f40e3cb44d40c7547136d06926515c5584541503742 z844 (by decide +kernel)) Nz))))))) (by decide +kernel)
lemma z849:V 67662512127 13964812438 (inpA 2045) 13:=Yv 0x8de85c79989d81b7da z848 (by decide +kernel)
lemma sol2045:root 2045:=killP (Ms:=67662512127) (Ks:=13) (by decide +kernel) z849
abbrev us4095:List Nat:=[63,4032,258048,16515072,qn15,qn16,qn17,qn18,qn19,qn20,qn21,qn11]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z866:V 511 342 [7,56,73,146,292] 6:=ePV (Q:=342) (M:=511) (A:=[7,56,73,146,292]) (K:=6) (Tz:=342) (Uz:=169) (mQ:=qn0) (Gz:=133152) (Iz:=137378) (Lz:=[(216,4),(432,4),(455,5)]) (by decide +kernel) (bc (Yv 0x1c41821031c1 z45 (by decide +kernel)) (bc (Yv 0x1c4202103141 z45 (by decide +kernel)) (bc (Yv 0x1c4185206041 z256 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z872:V 4095 1318 qa30 7:=ePV (Q:=1318) (M:=4095) (A:=qa30) (K:=7) (Tz:=1318) (Uz:=2777) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(1911,7)]) (by decide +kernel) (bc (Yv 0x248207289145144286 z866 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z874:V 65535 23078 qa50 9:=ePV (Q:=23078) (M:=65535) (A:=qa50) (K:=9) (Tz:=23078) (Uz:=42457) (mQ:=qn4) (Gz:=qn28) (Iz:=147509083789669) (Lz:=[(12336,4),(39168,4),(52224,4),(30471,7),(47883,7),(48048,7),(61152,7),(61695,8)]) (by decide +kernel) (bc (Yv 0x344302143101 z45 (by decide +kernel)) (bc (Yv 0x3c43022c3201 z45 (by decide +kernel)) (bc (Yv 0x3c43822c3281 z45 (by decide +kernel)) (bc (Yv 0x348307389245384286 z866 (by decide +kernel)) (bc (Yv 0x3c93463030c70442c82453c2 z49 (by decide +kernel)) (bc (Yv 0x3c93463031c73441012c82453c2 z49 (by decide +kernel)) (bc (Yv 0x3c93463831c73441c12c8245282 z49 (by decide +kernel)) (bc (Yv 0x3cc34a30938b z872 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z882:V 4095 1964 qa49 8:=ePV (Q:=1964) (M:=4095) (A:=qa49) (K:=8) (Tz:=1964) (Uz:=2131) (mQ:=qn2) (Gz:=qn7) (Iz:=562448676) (Lz:=[(2880,4),(3078,4),(3120,4),(3647,7),(4039,7)]) (by decide +kernel) (bc (Yv 0x2c4242203181 z45 (by decide +kernel)) (bc (Yv 0x2c4282281 z45 (by decide +kernel)) (bc (Yv 0x2c4282143101 z45 (by decide +kernel)) (bc (Yv 0x2c8287249085044006002081 z866 (by decide +kernel)) (bc (Yv 0x2c82472890850040462822412c3 z866 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z885:V 15 9 qa22 3:=Yv 0x44002003 z45 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z886:V 63 9 qa22 4:=ePV (Q:=9) (M:=63) (A:=qa22) (K:=4) (Tz:=9) (Uz:=54) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc z885 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z888:V 63 25 qa22 3:=ePV (Q:=25) (M:=63) (A:=qa22) (K:=3) (Tz:=25) (Uz:=38) (mQ:=511) (Gz:=32) (Iz:=31) (Lz:=[(15,4)]) (by decide +kernel) (bc z885 Nz) (by decide +kernel)
lemma z889:V 365 97 qa7 3:=Yv 0x82206204185203 z888 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z890:V 511 99 qa7 5:=ePV (Q:=99) (M:=511) (A:=qa7) (K:=5) (Tz:=99) (Uz:=412) (mQ:=qn0) (Gz:=2080) (Iz:=2144) (Lz:=[(438,5),(365,4)]) (by decide +kernel) (bc (Yv 0x411c51c31c2206204 z886 (by decide +kernel)) (bc z889 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z892:V 63 57 qa22 4:=ePV (Q:=57) (M:=63) (A:=qa22) (K:=4) (Tz:=57) (Uz:=6) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc z885 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z894:V 511 241 qa7 5:=ePV (Q:=241) (M:=511) (A:=qa7) (K:=5) (Tz:=241) (Uz:=270) (mQ:=qn0) (Gz:=2080) (Iz:=2144) (Lz:=[(219,5),(365,4)]) (by decide +kernel) (bc (Yv 0xc31851841c6 z892 (by decide +kernel)) (bc z889 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z903:V 511 204 qa8 5:=ePV (Q:=204) (M:=511) (A:=qa8) (K:=5) (Tz:=204) (Uz:=307) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(45,4)]) (by decide +kernel) (bc (Yv 0x144142 z45 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z908:V 4095 1338 qa11 7:=ePV (Q:=1338) (M:=4095) (A:=qa11) (K:=7) (Tz:=1338) (Uz:=2757) (mQ:=qn9) (Gz:=qn1) (Iz:=9054305) (Lz:=[(3549,6),(3822,6),(1904,5),(187,5)]) (by decide +kernel) (bc (Yv 0x1851c61840821832882c92c7 z903 (by decide +kernel)) (bc (Yv 0x1c51861842c22832411882892c7 z903 (by decide +kernel)) (bc (Yv 0x184145281242203 z256 (by decide +kernel)) (bc (Yv 0x1c41c11c21c3 z256 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z910:V 65535 23610 qa0 9:=ePV (Q:=23610) (M:=65535) (A:=qa0) (K:=9) (Tz:=23610) (Uz:=41925) (mQ:=qn8) (Gz:=9150170671482912) (Iz:=9440581362530531) (Lz:=[(48048,6),(56784,6),(3822,6),(1360,4),(30576,7),(3003,7),(3549,7),(61152,7),(61695,8)]) (by decide +kernel) (bc (Yv 0x1c31421013c93483072c62453c4 z890 (by decide +kernel)) (bc (Yv 0x1c31821013c93883072c62853c4 z894 (by decide +kernel)) (bc (Yv 0x1831c21411890c80c72862c5244 z894 (by decide +kernel)) (bc (Yv 0x184102283201 z45 (by decide +kernel)) (bc (Yv 0x188147109285244286382341303 z866 (by decide +kernel)) (bc (Yv 0x1071492c5144246242243 z866 (by decide +kernel)) (bc (Yv 0x1891c61031072882c52c2 z49 (by decide +kernel)) (bc (Yv 0x1c91861833c73843412c8285242 z49 (by decide +kernel)) (bc (Yv 0x38b3cc30934a z908 (by decide +kernel)) Nz))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z912:V 4095 1703 qa13 6:=ePV (Q:=1703) (M:=4095) (A:=qa13) (K:=6) (Tz:=1703) (Uz:=2392) (mQ:=qn2) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z915:V 511 279 qa7 4:=ePV (Q:=279) (M:=511) (A:=qa7) (K:=4) (Tz:=279) (Uz:=232) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z917:V 4095 2238 qa9 6:=ePV (Q:=2238) (M:=4095) (A:=qa9) (K:=6) (Tz:=2238) (Uz:=1857) (mQ:=qn2) (Gz:=32) (Iz:=33) (Lz:=[(4088,5)]) (by decide +kernel) (bc (Yv 0xc11431021842061c52472c9288 z915 (by decide +kernel)) Nz) (by decide +kernel)
lemma z918:V 372075 264554 qa10 6:=Yv 0x1443ca28728540b2c820648c349343 z917 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z919:V 511 252 qa8 4:=ePV (Q:=252) (M:=511) (A:=qa8) (K:=4) (Tz:=252) (Uz:=259) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z921:V 4095 1980 qa9 6:=ePV (Q:=1980) (M:=4095) (A:=qa9) (K:=6) (Tz:=1980) (Uz:=2115) (mQ:=qn14) (Gz:=32) (Iz:=33) (Lz:=[(3647,5)]) (by decide +kernel) (bc (Yv 0x2472882c9 z919 (by decide +kernel)) Nz) (by decide +kernel)
lemma z922:V 14057901 5636520 qa10 6:=Yv 0x1443c750a1c508244858b2062034895cc z921 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z931:V 511 58 qa8 3:=ePV (Q:=58) (M:=511) (A:=qa8) (K:=3) (Tz:=58) (Uz:=453) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z933:V 4095 570 qa9 6:=ePV (Q:=570) (M:=4095) (A:=qa9) (K:=6) (Tz:=570) (Uz:=3525) (mQ:=qn2) (Gz:=2080) (Iz:=2209) (Lz:=[(3647,5),(511,4)]) (by decide +kernel) (bc (Yv 0x1410c31022c7249288 z915 (by decide +kernel)) (bc (Yv 0x0 z931 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z936:V qn0 346866 qa14 9:=ePV (Q:=346866) (M:=qn0) (A:=qa14) (K:=9) (Tz:=346866) (Uz:=701709) (mQ:=qn29) (Gz:=qn28) (Iz:=151907130288290) (Lz:=[(487543,7),(489328,7),(723899,7),(908752,7),(61166,7),(921326,7),(766139,7),(56797,7)]) (by decide +kernel) (bc (Yv 0x10130710440a14334904644c30238830548b z912 (by decide +kernel)) (bc (Yv 0x10130720440a14334940644c30238828548b z912 (by decide +kernel)) (bc (Yv 0x1c10c74c42ca1031c94061cc40240844540b z912 (by decide +kernel)) (bc (Yv 0x10130720440a1c33c92c64cc30238828548b z912 (by decide +kernel)) (bc (Yv 0x1c10c73c42ca3c33c938628c382388345 z912 (by decide +kernel)) (bc (Yv 0x1c10c74c42ca4c34c948628c482488445 z912 (by decide +kernel)) (bc (Yv 0x1c63c90c34cc10430740a1c534844b z933 (by decide +kernel)) (bc (Yv 0x10600900330c18400728138a1c52883023cb z933 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z940:V 65535 49914 qa0 7:=ePV (Q:=49914) (M:=65535) (A:=qa0) (K:=7) (Tz:=49914) (Uz:=15621) (mQ:=qn4) (Gz:=2080) (Iz:=2080) (Lz:=[(48059,7),(61166,7)]) (by decide +kernel) (bc (Yv 0x10430a20714534b3083063cc3c9303 z917 (by decide +kernel)) (bc (Yv 0x18428108738a1c52c20883cb3832c934c z921 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z944:V 65535 19186 qa0 7:=ePV (Q:=19186) (M:=65535) (A:=qa0) (K:=7) (Tz:=19186) (Uz:=46349) (mQ:=qn8) (Gz:=2080) (Iz:=2080) (Lz:=[(61166,7),(56797,7)]) (by decide +kernel) (bc (Yv 0x1c10c73c42ca3c33c938628c382388345 z912 (by decide +kernel)) (bc (Yv 0x10600900330c18400728138a1c52883023cb z933 (by decide +kernel)) Nz)) (by decide +kernel)
lemma z953:V 30583 24949 qa0 6:=Yv 0x14424104734a04528208838b38620334930c z921 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z955:V 65535 27125 qa0 8:=ePV (Q:=27125) (M:=65535) (A:=qa0) (K:=8) (Tz:=27125) (Uz:=38410) (mQ:=qn12) (Gz:=qn1) (Iz:=8788065) (Lz:=[(48059,7),(61166,7),(30583,7),(56797,7)]) (by decide +kernel) (bc (Yv 0x1c10c73c42ca14304934610230530b z912 (by decide +kernel)) (bc (Yv 0x14104724434a1c33492c63cc28538b z912 (by decide +kernel)) (bc z953 (bc (Yv 0x1c43c11c72ca3023c820b3c638338938c z921 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z957:V qn0 412650 qa15 9:=ePV (Q:=412650) (M:=qn0) (A:=qa15) (K:=9) (Tz:=412650) (Uz:=635925) (mQ:=qn10) (Gz:=qn28) (Iz:=143250656991329) (Lz:=[(507375,8),(777975,8),(913275,8),(980925,8),(229607,5),(236768,5),(26425,5),(1014750,9)]) (by decide +kernel) (bc (Yv 0x1451c720820628930b34c34a3cd44f49040e z940 (by decide +kernel)) (bc (Yv 0x1452482472462443cd4d044f40e28944c4cb44a z944 (by decide +kernel)) (bc (Yv 0x1452472482063c94cb40c48a3c30444cd410 z940 (by decide +kernel)) (bc (Yv 0x14524720608420320228d29028944c4cb48a z944 (by decide +kernel)) (bc (Yv 0x1411c31821441c61853c7449408 z915 (by decide +kernel)) (bc (Yv 0x1411c31822843062c53c7449408 z915 (by decide +kernel)) (bc (Yv 0x141243202144106287389348 z915 (by decide +kernel)) (bc (Yv 0x1c624820720508220420320130a38c34b38944e4d048f40d z955 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z960:V 4095 791 qa13 7:=ePV (Q:=791) (M:=4095) (A:=qa13) (K:=7) (Tz:=791) (Uz:=3304) (mQ:=qn9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z966:V 65535 6902 qa0 8:=ePV (Q:=6902) (M:=65535) (A:=qa0) (K:=8) (Tz:=6902) (Uz:=58633) (mQ:=qn4) (Gz:=133152) (Iz:=133217) (Lz:=[(30583,7),(48059,7),(56797,8)]) (by decide +kernel) (bc (Yv 0x18128738408a10330628c30210834530b z912 (by decide +kernel)) (bc (Yv 0x1c10c73c42ca1031c93061cc30230834530b z912 (by decide +kernel)) (bc (Yv 0x10120710430a20228808538b3832c93863cc z960 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z971:V qn3 5655530 qa10 11:=ePV (Q:=5655530) (M:=qn3) (A:=qa10) (K:=11) (Tz:=5655530) (Uz:=27898901) (mQ:=qn43) (Gz:=qn38) (Iz:=10438978524170108395473188) (Lz:=[(22730400,7),(23091926,7),(372075,7),(14057901,7),(879450,7),(24895223,10),(qn0,10),(33522687,10),(11906400,8),(29389724,8),(28340091,9),(31389600,9),(16220655,9),(1014750,9)]) (by decide +kernel) (bc (Yv 0x1413c728450a5034c938660c1c244830558b z912 (by decide +kernel)) (bc (Yv 0x24110760438a1c31c958630c10210854530b z912 (by decide +kernel)) (bc z918 (bc z922 (bc (Yv 0x2444c110738a4024082cb20648338934c z921 (by decide +kernel)) (bc (Yv 0x1453cd2895112481444d038c61424744f60b59324650e44a552 z936 (by decide +kernel)) (bc (Yv 0x0 z957 (by decide +kernel)) (bc (Yv 0x24624818a1894c13c340544448240b4cd48f3ce44c6105125545935d1 z957 (by decide +kernel)) (bc (Yv 0x1413c728450a3c24082c554b2034893465cc z960 (by decide +kernel)) (bc (Yv 0x1c130708458a2023480855cb58338958660c z960 (by decide +kernel)) (bc (Yv 0x2482072062056105cf54e50d2042035cc54b5ca549 z966 (by decide +kernel)) (bc (Yv 0x14820724529034f30e2844834424c150c5cb58a609 z966 (by decide +kernel)) (bc (Yv 0x1882053c240444348148a3cc44b40950e55058f5cd z955 (by decide +kernel)) (bc (Yv 0x1c624820720508220420320130a38c34b38944e4d048f40d z955 (by decide +kernel)) Nz)))))))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z982:V 4095 818 qa9 7:=ePV (Q:=818) (M:=4095) (A:=qa9) (K:=7) (Tz:=818) (Uz:=3277) (mQ:=qn2) (Gz:=qn1) (Iz:=8788130) (Lz:=[(1752,5),(2605,5),(3647,6),(4088,6)]) (by decide +kernel) (bc (Yv 0x1011c52830c2186244 z886 (by decide +kernel)) (bc (Yv 0x1410852c30c2244 z886 (by decide +kernel)) (bc (Yv 0xc31421011090c81472462c5284 z890 (by decide +kernel)) (bc (Yv 0xc31021411892462852c4 z890 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z988:V 65535 22756 qa0 8:=ePV (Q:=22756) (M:=65535) (A:=qa0) (K:=8) (Tz:=22756) (Uz:=42779) (mQ:=qn4) (Gz:=qn1) (Iz:=9324835) (Lz:=[(3822,5),(12336,4),(37008,4),(28784,5)]) (by decide +kernel) (bc (Yv 0x1411c31821841861c52472c9288 z915 (by decide +kernel)) (bc (Yv 0x104142303341 z45 (by decide +kernel)) (bc (Yv 0x1041c23033c1 z45 (by decide +kernel)) (bc (Yv 0x104145186301342383 z256 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z992:V qn0 219364 qa14 10:=ePV (Q:=219364) (M:=qn0) (A:=qa14) (K:=10) (Tz:=219364) (Uz:=829211) (mQ:=qn10) (Gz:=9150170671482912) (Iz:=9721987636029862) (Lz:=[(12336,4),(327760,4),(37008,4),(766128,7),(905424,7),(855517,8),(65535,9),(921326,8),(978656,8)]) (by decide +kernel) (bc (Yv 0x104142303341 z45 (by decide +kernel)) (bc (Yv 0x104182403481 z45 (by decide +kernel)) (bc (Yv 0x1041c23033c1 z45 (by decide +kernel)) (bc (Yv 0x1081071493053c43464024c1443 z866 (by decide +kernel)) (bc (Yv 0x1081071094054c44863023c1383 z866 (by decide +kernel)) (bc (Yv 0x10420740a20528808248b4862c92c34cc z982 (by decide +kernel)) (bc (Yv 0x0 z988 (by decide +kernel)) (bc (Yv 0x14124704444a44228808548b4832c94464cc z960 (by decide +kernel)) (bc (Yv 0x14124734444a44228838548b4832c93c64cc z960 (by decide +kernel)) Nz))))))))) (by decide +kernel)
lemma z1000:V 3822 1668 qa1 5:=Yv 0x450c60840821c31812482c9287 z903 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1003:V 65535 13957 qa1 8:=ePV (Q:=13957) (M:=65535) (A:=qa1) (K:=8) (Tz:=13957) (Uz:=51578) (mQ:=qn4) (Gz:=qn1) (Iz:=8534178) (Lz:=[(45243,6),(3822,6),(1799,5),(56797,8)]) (by decide +kernel) (bc (Yv 0x450c60040021c33483c9307 z903 (by decide +kernel)) (bc z1000 (bc (Yv 0x44005086241202283 z256 (by decide +kernel)) (bc (Yv 0x2c73c11ca3c52083023cb0863c9383 z982 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1011:V qn0 176715 qa51 10:=ePV (Q:=176715) (M:=qn0) (A:=qa51) (K:=10) (Tz:=176715) (Uz:=871860) (mQ:=qn10) (Gz:=37479099070394009632) (Iz:=39821542763351398757) (Lz:=[(13325,5),(425997,5),(627,5),(858,5),(980925,9),(236551,7),(754423,8),(31710,8),(845625,8),(1013790,8),(372075,8)]) (by decide +kernel) (bc (Yv 0x84005086301282343 z256 (by decide +kernel)) (bc (Yv 0x840850064414823c3 z256 (by decide +kernel)) (bc (Yv 0x104005046241183 z256 (by decide +kernel)) (bc (Yv 0x104046241202183 z256 (by decide +kernel)) (bc (Yv 0x821041031c624824520730a38c28934b44e4d04cd48f z1003 (by decide +kernel)) (bc (Yv 0x880470093052c42864424013c3 z866 (by decide +kernel)) (bc (Yv 0x8710800504600324404144b4cc3c940a z908 (by decide +kernel)) (bc (Yv 0x871080c50460c324420124230b38c34938a z908 (by decide +kernel)) (bc (Yv 0x1043874c14c52883c214b4c634948334c z982 (by decide +kernel)) (bc (Yv 0x10c08a0490cb4c8446405487384302401343 z872 (by decide +kernel)) (bc (Yv 0x2871443ca2c828540b14334934648c z960 (by decide +kernel)) Nz))))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1018:V 65535 21242 qa0 7:=ePV (Q:=21242) (M:=65535) (A:=qa0) (K:=7) (Tz:=21242) (Uz:=44293) (mQ:=qn4) (Gz:=qn1) (Iz:=8521890) (Lz:=[(30576,5),(53469,5),(48059,7),(61166,7)]) (by decide +kernel) (bc (Yv 0x104185201282243307388349 z919 (by decide +kernel)) (bc (Yv 0x1041851c60821833073883c9 z919 (by decide +kernel)) (bc (Yv 0x1c12c73c43ca1033061cc3023c834530b z912 (by decide +kernel)) (bc (Yv 0x1c12c73c43ca2c32893863823c834538b z912 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1027:V 4095 1447 qa4 6:=ePV (Q:=1447) (M:=4095) (A:=qa4) (K:=6) (Tz:=1447) (Uz:=2648) (mQ:=qn2) (Gz:=133152) (Iz:=137314) (Lz:=[(153,4),(238,5),(1911,5)]) (by decide +kernel) (bc (Yv 0x21c3101 z45 (by decide +kernel)) (bc (Yv 0x850461c1182183 z256 (by decide +kernel)) (bc (Yv 0x4085046081182183207288249 z919 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1032:V 511 345 qa8 5:=ePV (Q:=345) (M:=511) (A:=qa8) (K:=5) (Tz:=345) (Uz:=166) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(504,5)]) (by decide +kernel) (bc (Yv 0x1442011c2183 z256 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1035:V 511 43 qa7 5:=ePV (Q:=43) (M:=511) (A:=qa7) (K:=5) (Tz:=43) (Uz:=468) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(63,5)]) (by decide +kernel) (bc (Yv 0x84045006 z256 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1039:V 65535 10613 qa0 8:=ePV (Q:=10613) (M:=65535) (A:=qa0) (K:=8) (Tz:=10613) (Uz:=54922) (mQ:=qn8) (Gz:=qn1) (Iz:=8525986) (Lz:=[(3003,6),(56784,6),(30583,7),(61166,8)]) (by decide +kernel) (bc (Yv 0x1c61c51c41c32c92482c7 z1032 (by decide +kernel)) (bc (Yv 0x1c31821013c93883072c62853c4 z1035 (by decide +kernel)) (bc (Yv 0x18128738408a14314934604c102348305 z912 (by decide +kernel)) (bc (Yv 0x1c41c73c12ca1450483422cb346089383 z982 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1042:V qn0 182762 qa15 9:=ePV (Q:=182762) (M:=qn0) (A:=qa15) (K:=9) (Tz:=182762) (Uz:=865813) (mQ:=qn29) (Gz:=qn5) (Iz:=35979151524) (Lz:=[(23232,5),(777952,7),(229607,5),(507375,8),(1014750,9),(845625,8)]) (by decide +kernel) (bc (Yv 0x2441c51863813022c3 z256 (by decide +kernel)) (bc (Yv 0x2441821411c34cc40a3c944b3884c6445307 z1027 (by decide +kernel)) (bc (Yv 0x1441c51860823c7448409 z919 (by decide +kernel)) (bc (Yv 0x1451c720820628930b34c34a3cd44f49040e z1018 (by decide +kernel)) (bc (Yv 0x2482072052464d048f40d44e20420304120248c44b48940a z1039 (by decide +kernel)) (bc (Yv 0x2441074c138a1454c83c220638948334c z982 (by decide +kernel)) Nz)))))) (by decide +kernel)
lemma z1045:V 3264 2112 qa0 3:=Yv 0x1c41822c3281 z45 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1049:V 65535 19062 qa0 8:=ePV (Q:=19062) (M:=65535) (A:=qa0) (K:=8) (Tz:=19062) (Uz:=46473) (mQ:=qn8) (Gz:=qn7) (Iz:=562968868) (Lz:=[(2448,4),(3264,4),(2992,5),(3808,5),(30583,7)]) (by decide +kernel) (bc (Yv 0x1c41022c3201 z45 (by decide +kernel)) (bc z1045 (bc (Yv 0x1c42c1202243 z256 (by decide +kernel)) (bc (Yv 0x1c41852c1282243 z256 (by decide +kernel)) (bc (Yv 0x10430a20714534b30820638c349 z917 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z1052:V 204 132 qa1 3:=Yv 0x821c3181 z45 (by decide +kernel)
lemma z1054:V 238 166 qa1 4:=Yv 0x850461c1182183 z256 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1056:V 65535 21671 qa1 8:=ePV (Q:=21671) (M:=65535) (A:=qa1) (K:=8) (Tz:=21671) (Uz:=43864) (mQ:=qn8) (Gz:=qn7) (Iz:=562968868) (Lz:=[(153,4),(204,4),(187,5),(238,5),(30583,7)]) (by decide +kernel) (bc (Yv 0x21c3101 z45 (by decide +kernel)) (bc z1052 (bc (Yv 0x50461c11c21c3 z256 (by decide +kernel)) (bc z1054 (bc (Yv 0x20710430a04330934c28830538b z912 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1059:V 4095 327 qa4 5:=ePV (Q:=327) (M:=4095) (A:=qa4) (K:=5) (Tz:=327) (Uz:=3768) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(1911,5)]) (by decide +kernel) (bc (Yv 0x41043144106185247288 z915 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1061:V 511 90 qa8 4:=ePV (Q:=90) (M:=511) (A:=qa8) (K:=4) (Tz:=90) (Uz:=421) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1064:V 4095 884 qa11 5:=ePV (Q:=884) (M:=4095) (A:=qa11) (K:=5) (Tz:=884) (Uz:=3211) (mQ:=qn9) (Gz:=2080) (Iz:=2080) (Lz:=[(3549,5),(1911,5)]) (by decide +kernel) (bc (Yv 0x1c61041851831822c92c7288 z1061 (by decide +kernel)) (bc (Yv 0x104145186207248289 z919 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1066:V 4095 3322 qa11 5:=ePV (Q:=3322) (M:=4095) (A:=qa11) (K:=5) (Tz:=3322) (Uz:=773) (mQ:=qn14) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1068:V 32767 12778 qa77 6:=ePV (Q:=12778) (M:=32767) (A:=qa77) (K:=6) (Tz:=12778) (Uz:=19989) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(15855,6)]) (by decide +kernel) (bc (Yv 0x1451c71c620828930b2ca34c z1066 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1073:V 65535 21618 qa0 7:=ePV (Q:=21618) (M:=65535) (A:=qa0) (K:=7) (Tz:=21618) (Uz:=43917) (mQ:=qn4) (Gz:=133152) (Iz:=133282) (Lz:=[(45243,5),(3822,5),(30583,7)]) (by decide +kernel) (bc (Yv 0x1c61041c51c33c9307348 z1061 (by decide +kernel)) (bc (Yv 0x1c61841c51831812c9287248 z1061 (by decide +kernel)) (bc (Yv 0x10120710430a14330904634c30228830538b z912 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1079:V 65535 13940 qa0 7:=ePV (Q:=13940) (M:=65535) (A:=qa0) (K:=7) (Tz:=13940) (Uz:=51595) (mQ:=qn8) (Gz:=133152) (Iz:=133282) (Lz:=[(56784,5),(57582,5),(30583,7)]) (by decide +kernel) (bc (Yv 0x1c61041852c32012823c9307388 z1061 (by decide +kernel)) (bc (Yv 0x1c61c41851c30411c23c9347388 z1061 (by decide +kernel)) (bc (Yv 0x10420730a14530834b20634938c z921 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1083:V qn0 176618 qa15 9:=ePV (Q:=176618) (M:=qn0) (A:=qa15) (K:=9) (Tz:=176618) (Uz:=871957) (mQ:=qn29) (Gz:=qn28) (Iz:=143041227008227) (Lz:=[(913248,6),(951229,6),(32767,7),(777975,8),(913275,8),(980925,8),(1014750,8),(507375,9)]) (by decide +kernel) (bc (Yv 0x2441821412033882c62853474cc40a3c948b z1059 (by decide +kernel)) (bc (Yv 0x2481452462072440822434cc3c944a48b z1064 (by decide +kernel)) (bc (Yv 0x0 z1068 (by decide +kernel)) (bc (Yv 0x24814518624738c28938a30b3844d04cd40e44f z1073 (by decide +kernel)) (bc (Yv 0x24818520738c38928a34b4c44013c248339038d40e4cf z1073 (by decide +kernel)) (bc (Yv 0x24814524620724408224338c28930a34b4d04cd44e48f z1079 (by decide +kernel)) (bc (Yv 0x2481852062474c440148244338c38934a30b35048d4ce44f z1079 (by decide +kernel)) (bc (Yv 0x1882052822c430334134a28c30b3093ce41044f48d z955 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1089:V 65535 26997 qa0 8:=ePV (Q:=26997) (M:=65535) (A:=qa0) (K:=8) (Tz:=26997) (Uz:=38538) (mQ:=qn4) (Gz:=qn5) (Iz:=35996449060) (Lz:=[(2720,4),(3264,4),(2992,5),(3536,5),(65520,7),(30583,7)]) (by decide +kernel) (bc (Yv 0x1c41422c3241 z45 (by decide +kernel)) (bc z1045 (bc (Yv 0x1c41452c1242203 z256 (by decide +kernel)) (bc (Yv 0x1c41851862c1282203 z256 (by decide +kernel)) (bc (Yv 0x1c41021411833cc30a34938b3c8346305387 z1027 (by decide +kernel)) (bc z953 Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1092:V qn3 5655018 qa10 11:=ePV (Q:=5655018) (M:=qn3) (A:=qa10) (K:=11) (Tz:=5655018) (Uz:=27899413) (mQ:=qn43) (Gz:=2398662340505216616480) (Iz:=2548560722320654485795) (Lz:=[(15744495,8),(372075,7),(14057901,7),(26240825,8),(27060000,8),(29389724,8),(32538623,10),(913275,9),(24895200,9),(33522687,10),(1014750,9),(16236000,9)]) (by decide +kernel) (bc (Yv 0x1451c720820628930b34c34a50d58f5d054e z1018 (by decide +kernel)) (bc z918 (bc z922 (bc (Yv 0x24410760138a1456085022063895c334c z982 (by decide +kernel)) (bc (Yv 0x2444c760138a1453c85022064895c334c z982 (by decide +kernel)) (bc (Yv 0x24410760138a1c508858230b2063895c334c z982 (by decide +kernel)) (bc (Yv 0x6145105925d3551 z1042 (by decide +kernel)) (bc (Yv 0x2481451862074d04cd40e48f20420348c28948a40b z1049 (by decide +kernel)) (bc (Yv 0x2441821411c34cc40a3c944b61054e50d58f5884c6445507 z1056 (by decide +kernel)) (bc (Yv 0x4cf3cb40c44d48e6145105515925d3 z1083 (by decide +kernel)) (bc (Yv 0x2482461852072040820812034d044e40d48f48c40a48944b z1089 (by decide +kernel)) (bc (Yv 0x14820720529034f30e2cd28448344240150c5cb58a549 z966 (by decide +kernel)) Nz)))))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1099:V 4095 1334 qa4 6:=ePV (Q:=1334) (M:=4095) (A:=qa4) (K:=6) (Tz:=1334) (Uz:=2761) (mQ:=qn9) (Gz:=2080) (Iz:=2145) (Lz:=[(819,5),(1365,5)]) (by decide +kernel) (bc (Yv 0x41243145204 z892 (by decide +kernel)) (bc (Yv 0x81183285182284206 z892 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1102:V 511 286 qa7 5:=ePV (Q:=286) (M:=511) (A:=qa7) (K:=5) (Tz:=286) (Uz:=225) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(63,5)]) (by decide +kernel) (bc (Yv 0x4085046 z256 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1105:V 4095 1078 qa4 6:=ePV (Q:=1078) (M:=4095) (A:=qa4) (K:=6) (Tz:=1078) (Uz:=3017) (mQ:=qn2) (Gz:=2080) (Iz:=2144) (Lz:=[(1911,6),(3822,5)]) (by decide +kernel) (bc (Yv 0x207248289104145286 z1102 (by decide +kernel)) (bc (Yv 0xc60840451c31811c22c9287248 z1061 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1109:V 4095 1286 qa4 6:=ePV (Q:=1286) (M:=4095) (A:=qa4) (K:=6) (Tz:=1286) (Uz:=2809) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(1911,6)]) (by decide +kernel) (bc (Yv 0x3109148106245284 z1035 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1113:V 511 382 qa7 5:=ePV (Q:=382) (M:=511) (A:=qa7) (K:=5) (Tz:=382) (Uz:=129) (mQ:=16383) (Gz:=32) (Iz:=32) (Lz:=[(455,5)]) (by decide +kernel) (bc (Yv 0x40450861811c2203 z256 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1120:V 65535 55422 qa1 8:=ePV (Q:=55422) (M:=65535) (A:=qa1) (K:=8) (Tz:=55422) (Uz:=10113) (mQ:=qn12) (Gz:=qn11) (Iz:=2304829696163) (Lz:=[(13059,5),(28791,6),(30471,6),(37017,5),(3003,6),(3549,6),(61166,7)]) (by decide +kernel) (bc (Yv 0x41245343206304 z886 (by decide +kernel)) (bc (Yv 0x307348389104145306 z1113 (by decide +kernel)) (bc (Yv 0x3248287306345384 z1035 (by decide +kernel)) (bc (Yv 0xc11c33c50c23c4306 z892 (by decide +kernel)) (bc (Yv 0xc32072482c9104145246 z1102 (by decide +kernel)) (bc (Yv 0x820c32072882c91042c5286 z1102 (by decide +kernel)) (bc (Yv 0x4424134714a08528238834b3462c33c938c z921 (by decide +kernel)) Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1122:V qn0 434414 qa51 9:=ePV (Q:=434414) (M:=qn0) (A:=qa51) (K:=9) (Tz:=434414) (Uz:=614161) (mQ:=qn29) (Gz:=qn7) (Iz:=545921186) (Lz:=[(885627,7),(30653,7),(1014750,8),(777239,7),(507375,9)]) (by decide +kernel) (bc (Yv 0x1041032481452072064cc3c948b40a z1099 (by decide +kernel)) (bc (Yv 0x10408210338c28930a34b308145306347 z1105 (by decide +kernel)) (bc (Yv 0x1080450860c73842c13023434cc40944a48b45038d38e40f z1079 (by decide +kernel)) (bc (Yv 0x1043882852c63074cc3c940a44b z1109 (by decide +kernel)) (bc (Yv 0x2892ca30b34c3cd40e44f4901451861c7488 z1120 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1125:V 4095 226 qa13 6:=ePV (Q:=226) (M:=4095) (A:=qa13) (K:=6) (Tz:=226) (Uz:=3869) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(511,6)]) (by decide +kernel) (bc (Yv 0x5086044188 z903 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1128:V 511 98 qa7 5:=ePV (Q:=98) (M:=511) (A:=qa7) (K:=5) (Tz:=98) (Uz:=413) (mQ:=262143) (Gz:=32) (Iz:=32) (Lz:=[(219,5)]) (by decide +kernel) (bc (Yv 0x411c30c6184 z886 (by decide +kernel)) Nz) (by decide +kernel)
lemma z1130:V 1799 774 qa1 4:=Yv 0x4085046201282243 z256 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1132:V 4095 1158 qa4 6:=ePV (Q:=1158) (M:=4095) (A:=qa4) (K:=6) (Tz:=1158) (Uz:=2937) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(3822,6)]) (by decide +kernel) (bc (Yv 0xc30c12c9248287246245284 z890 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1135:V 65535 17286 qa1 8:=ePV (Q:=17286) (M:=65535) (A:=qa1) (K:=8) (Tz:=17286) (Uz:=48249) (mQ:=qn12) (Gz:=qn7) (Iz:=545667233) (Lz:=[(48059,7),(3549,6),(1799,5),(61695,7),(61166,8)]) (by decide +kernel) (bc (Yv 0x30a1042071033cc1c63c934b1c5308 z1125 (by decide +kernel)) (bc (Yv 0xc30c21041c61852072c9288 z1128 (by decide +kernel)) (bc z1130 (bc (Yv 0x3093cc34a38b z1132 (by decide +kernel)) (bc (Yv 0x3c72c11ca04534834214b0863893cc z982 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1144:V 65535 17318 qa1 8:=ePV (Q:=17318) (M:=65535) (A:=qa1) (K:=8) (Tz:=17318) (Uz:=48217) (mQ:=qn4) (Gz:=qn5) (Iz:=35996449060) (Lz:=[(1285,4),(204,4),(1799,5),(238,5),(61695,7),(65295,7)]) (by decide +kernel) (bc (Yv 0x4082203281 z45 (by decide +kernel)) (bc z1052 (bc z1130 (bc z1054 (bc (Yv 0x430c3c934a38b108 z1105 (by decide +kernel)) (bc (Yv 0x3cc30934a38b3c8305346387 z1105 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1150:V 65535 34606 qa1 8:=ePV (Q:=34606) (M:=65535) (A:=qa1) (K:=8) (Tz:=34606) (Uz:=30929) (mQ:=qn8) (Gz:=133152) (Iz:=137443) (Lz:=[(2827,5),(3341,5),(61166,7)]) (by decide +kernel) (bc (Yv 0x40050462012c2243 z256 (by decide +kernel)) (bc (Yv 0x40050862012c2283 z256 (by decide +kernel)) (bc (Yv 0x8138428a3831c93c63c8345 z912 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1153:V qn3 13901390 qa52 11:=ePV (Q:=13901390) (M:=qn3) (A:=qa52) (K:=11) (Tz:=13901390) (Uz:=19653041) (mQ:=qn43) (Gz:=153514389792333863454752) (Iz:=163109039158822569400679) (Lz:=[(660,4),(22197,6),(22020789,6),(33553439,10),(980925,9),(32471070,8),(24118007,8),(28312443,8),(15744495,9),(913275,9),(31488990,9),(507375,9),(16220655,9)]) (by decide +kernel) (bc (Yv 0x1040822431c1 z45 (by decide +kernel)) (bc (Yv 0x50060840022431c1288389307 z903 (by decide +kernel)) (bc (Yv 0x50060840022431c1508609587 z903 (by decide +kernel)) (bc (Yv 0x4cf3cb40c44d48e6145105515925d360a5065475885c9 z1122 (by decide +kernel)) (bc (Yv 0x1040821033cd4d044e48f14524824620728948c4ca44b z1135 (by decide +kernel)) (bc (Yv 0x1080450860c74c440144248360c54958a5cb39060d60e60f z1079 (by decide +kernel)) (bc (Yv 0x710808504604324404150b60c58954a z908 (by decide +kernel)) (bc (Yv 0x71080c504604324420120250b60c5c954a z908 (by decide +kernel)) (bc (Yv 0xc214914a1cb18c1cd1cf1905055c6587548 z1120 (by decide +kernel)) (bc (Yv 0x1041033cd4d040e48f14524818620728948c48a40b z1144 (by decide +kernel)) (bc (Yv 0x1080c60450873843422c13036105ce54d58f24c20a5495cb z1089 (by decide +kernel)) (bc (Yv 0x1451c72082063cd44f49040e28948b40c40a z1150 (by decide +kernel)) (bc (Yv 0x443c544740848648d40f45020e50958b54c5ca z1150 (by decide +kernel)) Nz))))))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1166:V 65535 9238 qa1 8:=ePV (Q:=9238) (M:=65535) (A:=qa1) (K:=8) (Tz:=9238) (Uz:=56297) (mQ:=qn39) (Gz:=qn1) (Iz:=8525923) (Lz:=[(60942,5),(4095,7),(61695,7),(30583,8)]) (by decide +kernel) (bc (Yv 0xc60440852c32412823c9347388 z1061 (by decide +kernel)) (bc (Yv 0xc12c91c5 z1132 (by decide +kernel)) (bc (Yv 0xc10823c930c38a34b1c5186 z1132 (by decide +kernel)) (bc (Yv 0x420730110a04504834214b08608938338c z982 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1168:V qn0 149782 qa78 10:=ePV (Q:=149782) (M:=qn0) (A:=qa78) (K:=10) (Tz:=149782) (Uz:=898793) (mQ:=qn42) (Gz:=qn28) (Iz:=147509100833190) (Lz:=[(771,4),(85,4),(2570,4),(3003,7),(3549,7),(489223,8),(978446,8),(1044735,9)]) (by decide +kernel) (bc (Yv 0x4203241 z45 (by decide +kernel)) (bc (Yv 0x4082103181 z45 (by decide +kernel)) (bc (Yv 0x2c3241 z45 (by decide +kernel)) (bc (Yv 0xc90060431c71042c8242 z49 (by decide +kernel)) (bc (Yv 0xc90061c71041c12c8282 z49 (by decide +kernel)) (bc (Yv 0x430740120a04534844220b08638948338c z982 (by decide +kernel)) (bc (Yv 0x3c74c12ca0453484422cb086389483 z982 (by decide +kernel)) (bc (Yv 0x3cc30934a38b4d040d44e48f z1166 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1172:V 63 42 [56,9,18,36] 3:=ePV (Q:=42) (M:=63) (A:=[56,9,18,36]) (K:=3) (Tz:=42) (Uz:=21) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z1173:V 1799 1282 qa4 3:=Yv 0x204286245 z1172 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1174:V 4095 1410 qa4 6:=ePV (Q:=1410) (M:=4095) (A:=qa4) (K:=6) (Tz:=1410) (Uz:=2685) (mQ:=qn14) (Gz:=133152) (Iz:=141345) (Lz:=[(819,5),(3822,6),(1799,4)]) (by decide +kernel) (bc (Yv 0x41145243204 z886 (by decide +kernel)) (bc (Yv 0x810c31841c61c52872c9248 z1128 (by decide +kernel)) (bc z1173 Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1176:V 65535 22770 qa1 7:=ePV (Q:=22770) (M:=65535) (A:=qa1) (K:=7) (Tz:=22770) (Uz:=42765) (mQ:=qn8) (Gz:=32) (Iz:=32) (Lz:=[(65295,7)]) (by decide +kernel) (bc (Yv 0x2052872c824630938b3cc34a z1174 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1180:V 4095 1563 qa11 6:=ePV (Q:=1563) (M:=4095) (A:=qa11) (K:=6) (Tz:=1563) (Uz:=2532) (mQ:=qn9) (Gz:=2080) (Iz:=2081) (Lz:=[(819,5),(3549,6)]) (by decide +kernel) (bc (Yv 0x101203142244 z892 (by decide +kernel)) (bc (Yv 0x1c51861c42c2283201289287 z903 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1188:V 4095 1960 qa13 6:=ePV (Q:=1960) (M:=4095) (A:=qa13) (K:=6) (Tz:=1960) (Uz:=2135) (mQ:=qn9) (Gz:=133152) (Iz:=137313) (Lz:=[(511,5),(3647,5),(4039,5)]) (by decide +kernel) (bc (Yv 0x440060850810431c71c9 z446 (by decide +kernel)) (bc (Yv 0x440860052872c9248 z446 (by decide +kernel)) (bc (Yv 0x40860451812031c22472c9288 z446 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1193:V 511 194 qa8 3:=ePV (Q:=194) (M:=511) (A:=qa8) (K:=3) (Tz:=194) (Uz:=317) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1195:V 4095 2826 qa11 4:=ePV (Q:=2826) (M:=4095) (A:=qa11) (K:=4) (Tz:=2826) (Uz:=1269) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(1911,4)]) (by decide +kernel) (bc (Yv 0x186104185289287248 z1193 (by decide +kernel)) Nz) (by decide +kernel)
lemma z1199:V 56797 22792 qa0 6:=Yv 0x18408728138a28820230b3060892c33cc z448 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1200:V 65535 31498 qa0 7:=ePV (Q:=31498) (M:=65535) (A:=qa0) (K:=7) (Tz:=31498) (Uz:=34037) (mQ:=qn8) (Gz:=qn1) (Iz:=8530082) (Lz:=[(4095,5),(45243,5),(61152,5),(56797,7)]) (by decide +kernel) (bc (Yv 0x0 z1195 (by decide +kernel)) (bc (Yv 0x1041c61c51c33073c9348 z446 (by decide +kernel)) (bc (Yv 0x1841c61c52812c32423873c9348 z446 (by decide +kernel)) (bc z1199 Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1205:V 65535 23338 qa0 8:=ePV (Q:=23338) (M:=65535) (A:=qa0) (K:=8) (Tz:=23338) (Uz:=42197) (mQ:=qn8) (Gz:=qn1) (Iz:=8792226) (Lz:=[(30576,6),(45243,6),(61152,6),(56797,7)]) (by decide +kernel) (bc (Yv 0x183102141289288247386305344 z894 (by decide +kernel)) (bc (Yv 0x1c51c61c43c23033413493c7 z903 (by decide +kernel)) (bc (Yv 0x1c51861843c23833412c8289247 z903 (by decide +kernel)) (bc z1199 Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1207:V qn0 449622 qa15 9:=ePV (Q:=449622) (M:=qn0) (A:=qa15) (K:=9) (Tz:=449622) (Uz:=598953) (mQ:=qn10) (Gz:=133152) (Iz:=133221) (Lz:=[(196800,4),(980925,8),(913275,9)]) (by decide +kernel) (bc (Yv 0x1c4182443401 z45 (by decide +kernel)) (bc (Yv 0x2071452482460c324424234b34938c30a48f3cd4d044e z1200 (by decide +kernel)) (bc (Yv 0x2071452482060c320448f3cd4d040e40b40948c48a z1205 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1216:V 65535 22574 qa0 8:=ePV (Q:=22574) (M:=65535) (A:=qa0) (K:=8) (Tz:=22574) (Uz:=42961) (mQ:=qn4) (Gz:=qn11) (Iz:=2303772735715) (Lz:=[(13104,5),(24678,5),(26208,5),(2730,5),(43680,5),(61695,7),(56797,7)]) (by decide +kernel) (bc (Yv 0x141245343242206304 z886 (by decide +kernel)) (bc (Yv 0x141343045182384346 z892 (by decide +kernel)) (bc (Yv 0x141245343182286384 z886 (by decide +kernel)) (bc (Yv 0x1412430451c22c42c6 z892 (by decide +kernel)) (bc (Yv 0x1413452431c23c62c4 z886 (by decide +kernel)) (bc (Yv 0x1071063cc30b38a349003002 z1180 (by decide +kernel)) (bc (Yv 0x10420730a20528808238b3862c92c33cc z448 (by decide +kernel)) Nz))))))) (by decide +kernel)
lemma z1217:V 24871671 5767254 qa10 8:=Yv 0x1451c72482463c944b4cc40a50d58f61054e404 z1216 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1225:V 4095 3396 qa9 6:=ePV (Q:=3396) (M:=4095) (A:=qa9) (K:=6) (Tz:=3396) (Uz:=699) (mQ:=qn2) (Gz:=133152) (Iz:=137378) (Lz:=[(511,4),(3647,4),(4088,5)]) (by decide +kernel) (bc (Yv 0x1060431c9 z1193 (by decide +kernel)) (bc (Yv 0xc61040030412492872c8 z1193 (by decide +kernel)) (bc (Yv 0x1041061c11832022872492c8 z446 (by decide +kernel)) Nz))) (by decide +kernel)
lemma z1226:V 56797 51464 qa0 6:=Yv 0x10430a20720508238b3883862033cc3c9 z1225 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1227:V 65535 51978 qa0 7:=ePV (Q:=51978) (M:=65535) (A:=qa0) (K:=7) (Tz:=51978) (Uz:=13557) (mQ:=qn4) (Gz:=32) (Iz:=32) (Lz:=[(56797,7)]) (by decide +kernel) (bc z1226 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1232:V 4095 3114 qa11 6:=ePV (Q:=3114) (M:=4095) (A:=qa11) (K:=6) (Tz:=3114) (Uz:=981) (mQ:=qn2) (Gz:=32) (Iz:=32) (Lz:=[(3822,6)]) (by decide +kernel) (bc (Yv 0x1831c21411890c80c72862c5244 z894 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1234:V 65535 52010 qa0 8:=ePV (Q:=52010) (M:=65535) (A:=qa0) (K:=8) (Tz:=52010) (Uz:=13525) (mQ:=qn8) (Gz:=qn1) (Iz:=8788258) (Lz:=[(30576,6),(41120,4),(61695,7),(56797,7)]) (by decide +kernel) (bc (Yv 0x186184302383341208289247 z903 (by decide +kernel)) (bc (Yv 0x1c41423c3341 z45 (by decide +kernel)) (bc (Yv 0x30938b3cc34a z1232 (by decide +kernel)) (bc z1226 Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1236:V qn0 810070 qa15 9:=ePV (Q:=810070) (M:=qn0) (A:=qa15) (K:=9) (Tz:=810070) (Uz:=238505) (mQ:=qn29) (Gz:=qn1) (Iz:=8526051) (Lz:=[(459214,6),(473536,6),(980925,8),(913275,9)]) (by decide +kernel) (bc (Yv 0x1c5206184442483401488189447 z903 (by decide +kernel)) (bc (Yv 0x1c52061844424834013083492c7 z903 (by decide +kernel)) (bc (Yv 0x1452071c62480c30c22443cd48f44e4d028944b4ca48c z1227 (by decide +kernel)) (bc (Yv 0x1452072482060c32043cd48f4d040e28940b48c48a z1234 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1242:V 63 37 [3,12,48,21,42] 3:=ePV (Q:=37) (M:=63) (A:=[3,12,48,21,42]) (K:=3) (Tz:=37) (Uz:=26) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1244:V 511 282 qa21 5:=ePV (Q:=282) (M:=511) (A:=qa21) (K:=5) (Tz:=282) (Uz:=229) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(438,4)]) (by decide +kernel) (bc (Yv 0x821442060811031c5 z1242 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1247:V 65535 31920 qa1 7:=ePV (Q:=31920) (M:=65535) (A:=qa1) (K:=7) (Tz:=31920) (Uz:=33615) (mQ:=qn8) (Gz:=32) (Iz:=32) (Lz:=[(56797,7)]) (by decide +kernel) (bc (Yv 0x20710430a08228820538b2032c93863cc z1188 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1251:V qn0 510730 qa14 9:=ePV (Q:=510730) (M:=qn0) (A:=qa14) (K:=9) (Tz:=510730) (Uz:=537845) (mQ:=qn29) (Gz:=qn28) (Iz:=151906073323617) (Lz:=[(65535,8),(987135,8),(975086,7),(978656,7),(30471,6),(1048560,8),(855517,7),(766139,7)]) (by decide +kernel) (bc (Yv 0x0 z1227 (by decide +kernel)) (bc (Yv 0x48f40d4d044e z1200 (by decide +kernel)) (bc (Yv 0x14134704444a34238808548b3833c93464cc z1188 (by decide +kernel)) (bc (Yv 0x14134724444a34238828548b3833c92c64cc z1188 (by decide +kernel)) (bc (Yv 0x307389348384286245 z1244 (by decide +kernel)) (bc (Yv 0x1011421831c430934a38b3cc3053463873c840d44e48f4d0 z1247 (by decide +kernel)) (bc (Yv 0x18408728148a28820240b4060892c34cc z448 (by decide +kernel)) (bc (Yv 0x10430740a14534844b3463c93434cc z448 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1253:V qn3 14441558 qa10 11:=ePV (Q:=14441558) (M:=qn3) (A:=qa10) (K:=11) (Tz:=14441558) (Uz:=19112873) (mQ:=qn43) (Gz:=qn38) (Iz:=10132026990062645726562595) (Lz:=[(24895200,8),(31458270,7),(11895136,7),(15139264,7),(28115776,7),(27060000,7),(30278556,7),(30307200,7),(32538623,10),(24871671,9),(27034425,7),(28340091,9),(qn0,10),(31389629,10)]) (by decide +kernel) (bc (Yv 0x1411c32441823c944b4cc40a50d58f61054e4455075884c6 z1176 (by decide +kernel)) (bc (Yv 0x24820724620560c5cb58a549544543542541 z1180 (by decide +kernel)) (bc (Yv 0x1491833c74844015085c5542 z49 (by decide +kernel)) (bc (Yv 0x1c91c61834474844015885c5542 z49 (by decide +kernel)) (bc (Yv 0x2492461836075c45414c8485402 z49 (by decide +kernel)) (bc (Yv 0x1413c728450a2024883455cb5034c938660c z1188 (by decide +kernel)) (bc (Yv 0x1c144708458a2024880855cb5834c958660c z1188 (by decide +kernel)) (bc (Yv 0x1c144730458a2024883455cb5834c938660c z1188 (by decide +kernel)) (bc (Yv 0x5d3510614592551 z1207 (by decide +kernel)) (bc z1217 (bc (Yv 0x1440073c150a2051484825cb5064c360c z448 (by decide +kernel)) (bc (Yv 0x2071452482060c32045cf50d61054e54b5495cc5ca z1205 (by decide +kernel)) (bc (Yv 0x0 z1236 (by decide +kernel)) (bc (Yv 0x1453cd2895112870c348f34b5d31c60c244e3ca5923c83c44d05cc614 z1251 (by decide +kernel)) Nz)))))))))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1263:V 4095 1962 qa13 7:=ePV (Q:=1962) (M:=4095) (A:=qa13) (K:=7) (Tz:=1962) (Uz:=2133) (mQ:=qn2) (Gz:=qn1) (Iz:=8788130) (Lz:=[(1563,5),(438,5),(511,6),(3647,6)]) (by decide +kernel) (bc (Yv 0x41103285246 z892 (by decide +kernel)) (bc (Yv 0x411031c51c2144206 z892 (by decide +kernel)) (bc (Yv 0x30021891880c60c5 z894 (by decide +kernel)) (bc (Yv 0x22c92482870c5 z894 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1265:V 65535 27829 qa1 8:=ePV (Q:=27829) (M:=65535) (A:=qa1) (K:=8) (Tz:=27829) (Uz:=37706) (mQ:=qn4) (Gz:=qn1) (Iz:=8534244) (Lz:=[(2313,4),(119,5),(221,5),(61166,8)]) (by decide +kernel) (bc (Yv 0x22c3201 z45 (by decide +kernel)) (bc (Yv 0x44085006182 z256 (by decide +kernel)) (bc (Yv 0x850061c1182 z256 (by decide +kernel)) (bc (Yv 0x4124734a1441432c93cc1c61c228838b345 z1263 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1275:V 65535 31818 qa0 8:=ePV (Q:=31818) (M:=65535) (A:=qa0) (K:=8) (Tz:=31818) (Uz:=33717) (mQ:=qn8) (Gz:=qn1) (Iz:=8783970) (Lz:=[(53469,6),(4095,7),(61166,8),(48059,7)]) (by decide +kernel) (bc (Yv 0x1c61840021831813083c9387 z903 (by decide +kernel)) (bc (Yv 0x1472012432c4282 z1232 (by decide +kernel)) (bc (Yv 0x14124734a0441c32c93cc04634228838b385 z1263 (by decide +kernel)) (bc (Yv 0x10420730a14530834b3062c93033cc z448 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1277:V qn3 14441814 qa10 11:=ePV (Q:=14441814) (M:=qn3) (A:=qa10) (K:=11) (Tz:=14441814) (Uz:=19112617) (mQ:=qn40) (Gz:=qn28) (Iz:=151976923773095) (Lz:=[(6291648,4),(32472000,9),(15855,8),(28539,8),(24871671,9),(27060000,8),(30307200,8),(31359933,9)]) (by decide +kernel) (bc (Yv 0x1c4182583541 z45 (by decide +kernel)) (bc (Yv 0x1c224418120344a4cc40948b58e61054d5cf5465c84c5587 z1265 (by decide +kernel)) (bc (Yv 0x1491ca14b18c0820c3145306347348 z260 (by decide +kernel)) (bc (Yv 0x14914b18c1020c3104145386347348 z260 (by decide +kernel)) (bc z1217 (bc (Yv 0x1413c750a2845034c960c3864c24885cb345 z1263 (by decide +kernel)) (bc (Yv 0x1c144758a3045834c960c3864c24885cb345 z1263 (by decide +kernel)) (bc (Yv 0x1451c62482073c944a4cc48b08244444350d58e6105cf z1275 (by decide +kernel)) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1282:V 4095 1322 qa4 6:=ePV (Q:=1322) (M:=4095) (A:=qa4) (K:=6) (Tz:=1322) (Uz:=2773) (mQ:=qn2) (Gz:=133152) (Iz:=141408) (Lz:=[(3003,6),(3276,5),(1799,4)]) (by decide +kernel) (bc (Yv 0x30c20c11091471062c5244 z890 (by decide +kernel)) (bc (Yv 0xc11c52c32c2186284 z886 (by decide +kernel)) (bc z1173 Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1287:V 4095 1442 qa4 6:=ePV (Q:=1442) (M:=4095) (A:=qa4) (K:=6) (Tz:=1442) (Uz:=2653) (mQ:=qn2) (Gz:=2080) (Iz:=2082) (Lz:=[(1542,4),(3003,6)]) (by decide +kernel) (bc (Yv 0x84283241 z45 (by decide +kernel)) (bc (Yv 0xc50060442c22032412c9247 z903 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1296:V 65535 21666 qa1 8:=ePV (Q:=21666) (M:=65535) (A:=qa1) (K:=8) (Tz:=21666) (Uz:=43869) (mQ:=qn12) (Gz:=qn1) (Iz:=8792226) (Lz:=[(45243,6),(3822,6),(57582,6),(30471,7)]) (by decide +kernel) (bc (Yv 0xc50060443c23033413c9347 z903 (by decide +kernel)) (bc (Yv 0xc50860442c2283241189287 z903 (by decide +kernel)) (bc (Yv 0xc50860443c2383341189387 z903 (by decide +kernel)) (bc (Yv 0x9086043007284241308385342 z49 (by decide +kernel)) Nz)))) (by decide +kernel)
lemma z1299:V 20485 4100 qa1 3:=Yv 0x4082303381 z45 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1304:V 65535 6694 qa1 8:=ePV (Q:=6694) (M:=65535) (A:=qa1) (K:=8) (Tz:=6694) (Uz:=58841) (mQ:=qn12) (Gz:=qn5) (Iz:=36030261540) (Lz:=[(12291,4),(20485,4),(47883,6),(3084,4),(3598,5),(61695,7)]) (by decide +kernel) (bc (Yv 0x4303341 z45 (by decide +kernel)) (bc z1299 (bc (Yv 0xc50060443c23033412c8247 z903 (by decide +kernel)) (bc (Yv 0x822c3281 z45 (by decide +kernel)) (bc (Yv 0x850462c1282243 z256 (by decide +kernel)) (bc (Yv 0xc10821c910c18a14b3c5308386347 z1132 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1311:V 65535 13956 qa1 8:=ePV (Q:=13956) (M:=65535) (A:=qa1) (K:=8) (Tz:=13956) (Uz:=51579) (mQ:=qn12) (Gz:=qn7) (Iz:=562710820) (Lz:=[(20485,4),(24582,4),(204,4),(3822,6),(61695,7)]) (by decide +kernel) (bc z1299 (bc (Yv 0x44082343381 z45 (by decide +kernel)) (bc z1052 (bc z1000 (bc (Yv 0x4314730934b3cc38a z1174 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1316:V 32767 12874 qa79 8:=ePV (Q:=12874) (M:=32767) (A:=qa79) (K:=8) (Tz:=12874) (Uz:=19893) (mQ:=qn36) (Gz:=133152) (Iz:=133217) (Lz:=[(15855,7),(28539,7),(31710,8)]) (by decide +kernel) (bc (Yv 0x408108214c1c91ca18b188305346347 z1105 (by decide +kernel)) (bc (Yv 0x410110328c38928a34b148345186387 z1105 (by decide +kernel)) (bc (Yv 0x871080c50460c324420124230b38c34938a z908 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1318:V qn3 5654602 qa52 11:=ePV (Q:=5654602) (M:=qn3) (A:=qa52) (K:=11) (Tz:=5654602) (Uz:=27899829) (mQ:=22300745198530623141535718272648361505980415) (Gz:=qn38) (Iz:=10438979658800346942286116) (Lz:=[(506895,7),(15744015,7),(29223963,9),(24140823,7),(15138830,7),(31359005,7),(7569415,7),(24894487,9),(28340091,9),(31488990,9),(32440350,8),(29197179,9),(31388701,9),(1047583,9)]) (by decide +kernel) (bc (Yv 0x408108228c30934a3c8445486407 z1105 (by decide +kernel)) (bc (Yv 0x2853073482c650958b5cc54a z1282 (by decide +kernel)) (bc (Yv 0x1011041034cd40e48f6055085465c748928c28a40b z1135 (by decide +kernel)) (bc (Yv 0x1042853073882c650958b60c54a z1287 (by decide +kernel)) (bc (Yv 0x880470c95855445c6442401483 z866 (by decide +kernel)) (bc (Yv 0x70880c64c13c344448260950b58c5ca z1232 (by decide +kernel)) (bc (Yv 0x90860433c7444401508585542 z49 (by decide +kernel)) (bc (Yv 0x1043c94cc44b40a4453883074c650d61058f54e z1296 (by decide +kernel)) (bc (Yv 0x10410324814520720661050d5cf54e5cc28954b5ca z1304 (by decide +kernel)) (bc (Yv 0x10408110324824520720661058d5cf54e5cc58954b5ca z1304 (by decide +kernel)) (bc (Yv 0x10c08a0490cb6085865455c74c4442401483 z872 (by decide +kernel)) (bc (Yv 0x10410210324c14914a18b4d04cd48e40f6085055c6547 z1166 (by decide +kernel)) (bc (Yv 0x821041032853063883473c944a4cc48b50d58e6105cf z1311 (by decide +kernel)) (bc (Yv 0x28630838a3492c73cb44d4cf48e40c z1316 (by decide +kernel)) Nz)))))))))))))) (by decide +kernel)
def tc1324:TreeB:=(.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (816,3,[48,272])) (.bZ 80 (.leaf (21760,3,[4352,20480])) (.leaf (816,3,[48,544])))) (.bZ 160 (.leaf (21760,3,[17408,20480])) (.bZ 200 (.leaf (204,3,[12,136])) (.leaf (204,3,[12,68]))))) (.bZ 360 (.bZ 280 (.leaf (40970,3,[10,8194])) (.bZ 320 (.leaf (2570,3,[10,2056])) (.leaf (3003,6,[11,176,546,2184])))) (.bZ 400 (.leaf (3003,6,[11,176,273,546])) (.bZ 440 (.leaf (3276,5,[192,204,1092,2184])) (.leaf (30576,6,[112,4368,8736,26208,28672])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (30576,6,[112,4368,17472,26208,28672])) (.bZ 560 (.leaf (56589,7,[13,17412,34824,53248])) (.leaf (56589,6,[13,4353,17412,53248])))) (.bZ 640 (.leaf (43530,5,[8706,34824,40960,40970])) (.bZ 680 (.leaf (3084,3,[12,2056])) (.leaf (3084,3,[12,1028]))))) (.bZ 840 (.bZ 760 (.leaf (24672,3,[8224,24576])) (.bZ 800 (.leaf (40970,3,[10,32776])) (.leaf (3598,5,[14,1028,3084])))) (.bZ 920 (.bZ 880 (.leaf (24672,3,[96,16448])) (.leaf (3598,5,[14,514,2570]))) (.bZ 960 (.leaf (30576,6,[112,4368,21840,28672])) (.leaf (30576,6,[112,4368,13104,28672])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1324:Xq12 65535 13912 tc1324=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1324:V 65535 13912 qa53 9:=ePX (Q:=13912) (M:=65535) (A:=qa53) (K:=9) (Tz:=13912) (Uz:=51623) (mQ:=qn4) (Gz:=133152) (Iz:=137508) (Lz:=[(1904,5),(30464,5),(61166,8)]) (Xq10 (Xq11 tc1324) oc1324) (by decide +kernel) (bc (Yv 0x204245286241282183 z256 (by decide +kernel)) (bc (Yv 0x204285246301382343 z256 (by decide +kernel)) (bc (Yv 0x2c41c73c12ca2c514834234b34634938338c z982 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1328:V 4095 577 qa30 6:=ePV (Q:=577) (M:=4095) (A:=qa30) (K:=6) (Tz:=577) (Uz:=3518) (mQ:=134217727) (Gz:=2080) (Iz:=2145) (Lz:=[(819,5),(1638,5)]) (by decide +kernel) (bc (Yv 0x241145043202244 z886 (by decide +kernel)) (bc (Yv 0x241045143282184 z886 (by decide +kernel)) Nz)) (by decide +kernel)
def tc1331:TreeB:=(.bZ 560 (.bZ 280 (.bZ 120 (.bZ 40 (.leaf (26112,3,[1536,8704])) (.bZ 80 (.leaf (12291,3,[3,8194])) (.leaf (41120,3,[160,32896])))) (.bZ 200 (.bZ 160 (.leaf (61152,6,[224,3584,8736,17472])) (.leaf (12291,3,[3,4097]))) (.bZ 240 (.leaf (30576,6,[112,1792,4368,8736])) (.leaf (3264,3,[192,1088]))))) (.bZ 400 (.bZ 320 (.leaf (41120,3,[160,8224])) (.bZ 360 (.leaf (30471,6,[7,1792,8706,17412])) (.leaf (26112,3,[1536,17408])))) (.bZ 480 (.bZ 440 (.leaf (1360,3,[272,1280])) (.leaf (61152,6,[224,3808,8736,17472]))) (.bZ 520 (.leaf (30471,6,[7,1792,4353,8706])) (.leaf (61152,6,[224,3584,8736,34944,52416])))))) (.bZ 840 (.bZ 680 (.bZ 600 (.leaf (45243,6,[176,187,4113,32904])) (.bZ 640 (.leaf (30576,6,[112,1792,4464,8736,17472])) (.leaf (61024,4,[3584,8736,17504])))) (.bZ 760 (.bZ 720 (.leaf (45243,6,[11,176,4113,37017])) (.leaf (30471,6,[1792,1799,4353,8706]))) (.bZ 800 (.leaf (12299,5,[8,11,4105])) (.leaf (41128,5,[8,168,32904]))))) (.bZ 960 (.bZ 880 (.leaf (61152,7,[224,3584,8736,17472])) (.bZ 920 (.leaf (45243,7,[11,176,4113,32904])) (.leaf (8707,3,[3,513])))) (.bZ 1040 (.bZ 1000 (.leaf (30471,6,[7,1792,8706,26118])) (.leaf (30471,6,[7,1792,8706,13059]))) (.bZ 1080 (.leaf (5125,3,[5,1028])) (.leaf (8752,3,[48,528])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1331:Xq12 65535 9361 tc1331=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1331:V 65535 9361 qa50 9:=ePX (Q:=9361) (M:=65535) (A:=qa50) (K:=9) (Tz:=9361) (Uz:=56174) (mQ:=qn39) (Gz:=2080) (Iz:=2210) (Lz:=[(65295,7),(45243,7)]) (Xq10 (Xq11 tc1331) oc1331) (by decide +kernel) (bc (Yv 0x3cc38b30934a3c8387305346 z1328 (by decide +kernel)) (bc (Yv 0x3c93063430c7004041302 z49 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1335:V 32767 22034 qa54 7:=ePV (Q:=22034) (M:=32767) (A:=qa54) (K:=7) (Tz:=22034) (Uz:=10733) (mQ:=qn36) (Gz:=32) (Iz:=32) (Lz:=[(32711,7)]) (by decide +kernel) (bc (Yv 0x2040872c138a0852c838230b2c638930334c z448 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1338:V 32767 26123 qa54 7:=ePV (Q:=26123) (M:=32767) (A:=qa54) (K:=7) (Tz:=26123) (Uz:=6644) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(29183,7)]) (by decide +kernel) (bc (Yv 0x20414708138a1c534b30c z448 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1347:V 4095 2242 qa9 5:=ePV (Q:=2242) (M:=4095) (A:=qa9) (K:=5) (Tz:=2242) (Uz:=1853) (mQ:=qn14) (Gz:=32) (Iz:=31) (Lz:=[(4039,6)]) (by decide +kernel) (bc (Yv 0x2472c92882442c6285 z1244 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1349:V 65535 34566 qa0 6:=ePV (Q:=34566) (M:=65535) (A:=qa0) (K:=6) (Tz:=34566) (Uz:=30969) (mQ:=qn12) (Gz:=32) (Iz:=32) (Lz:=[(48059,6)]) (by decide +kernel) (bc (Yv 0x10430a2071c61033cc3c91c534b308 z1347 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1352:V 4095 3606 [7,56,3584,585,1170,2340] 4:=ePV (Q:=3606) (M:=4095) (A:=[7,56,3584,585,1170,2340]) (K:=4) (Tz:=3606) (Uz:=489) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc (Yv 0x1862041c52031811c2189 z1193 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1358:V 65535 28710 qa53 6:=ePV (Q:=28710) (M:=65535) (A:=qa53) (K:=6) (Tz:=28710) (Uz:=36825) (mQ:=qn12) (Gz:=qn7) (Iz:=579479649) (Lz:=[(30583,5),(65295,5),(48048,4),(56589,4),(3822,4)]) (by decide +kernel) (bc (Yv 0x20710430a28928638c30828534b z1352 (by decide +kernel)) (bc (Yv 0x2c72052462880c33cb30934a38c z1195 (by decide +kernel)) (bc (Yv 0x2c62042451c32412c23c9307348 z1193 (by decide +kernel)) (bc (Yv 0x2c62042852032023c9307388 z1193 (by decide +kernel)) (bc (Yv 0x2c62842451c31812c22891c72c8 z1193 (by decide +kernel)) Nz))))) (by decide +kernel)
lemma z1359:V 65535 28710 qa23 6:=Yv 0x0 z1358 (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1364:V qn0 552998 qa23 8:=ePV (Q:=552998) (M:=qn0) (A:=qa23) (K:=8) (Tz:=552998) (Uz:=495577) (mQ:=qn42) (Gz:=qn28) (Iz:=151907130022180) (Lz:=[(1911,4),(47883,4),(1048335,7),(65535,7),(765963,6),(905229,6),(917742,6),(975072,6)]) (by decide +kernel) (bc (Yv 0x206284245243181202189247248 z1193 (by decide +kernel)) (bc (Yv 0x2c62042452033c9307348 z1193 (by decide +kernel)) (bc (Yv 0x2052462872c840d44e48f4d040944a48b4cc z1349 (by decide +kernel)) (bc z1359 (bc (Yv 0xc34074c94483043c6345 z1244 (by decide +kernel)) (bc (Yv 0xc30c24074c94883043c6385 z1244 (by decide +kernel)) (bc (Yv 0x1811c31424874c9448444446445 z1244 (by decide +kernel)) (bc (Yv 0x1811c31424874c94483843c6345 z1244 (by decide +kernel)) Nz)))))))) (by decide +kernel)
def tc1373:TreeB:=(.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (54277,3,[5,4097,17412,53248])) (.leaf (54532,3,[4356,17412,32768,53248]))) (.bZ 120 (.leaf (54277,3,[4097,17412,32773,53248])) (.leaf (766208,4,[45056,69888,139264,557056,720896])))) (.bZ 240 (.bZ 200 (.leaf (393312,3,[131104,393216])) (.leaf (459783,4,[7,1029,65537,263172,458754]))) (.bZ 280 (.leaf (196611,3,[131074,196608])) (.leaf (54277,4,[5,4097,32768,53248]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (655520,3,[131104,655360])) (.leaf (920582,4,[131074,263172,394240,526342,917504]))) (.bZ 440 (.leaf (655370,3,[131074,655360])) (.leaf (768944,6,[45056,139808,559280,720896])))) (.bZ 560 (.bZ 520 (.leaf (460038,4,[65798,131074,263172,458752])) (.leaf (768779,6,[45056,139778,559115,720896]))) (.bZ 600 (.leaf (978656,6,[57344,139808,559328,917504])) (.bZ 640 (.leaf (460663,6,[7,65905,131618,458752])) (.leaf (696320,3,[139264,655360])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1373:Xq12 qn0 880678 tc1373=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1373:V qn0 880678 qa23 9:=ePX (Q:=880678) (M:=qn0) (A:=qa23) (K:=9) (Tz:=880678) (Uz:=167897) (mQ:=qn10) (Gz:=qn11) (Iz:=2373548910753) (Lz:=[(1048335,8),(65535,7),(768779,7),(768944,7),(921326,7),(978656,7),(460663,7)]) (Xq10 (Xq11 tc1373) oc1373) (by decide +kernel) (bc (Yv 0x2c72052482860c30443cb30934c38a4cf40d45048e z1200 (by decide +kernel)) (bc z1359 (bc (Yv 0x2c42c73c14ca2053c830240b4c630934344c z448 (by decide +kernel)) (bc (Yv 0x2c41c73c14ca20520830240b4c64c934344c z448 (by decide +kernel)) (bc (Yv 0x2c41c72c14ca28508248b4c64c944c z448 (by decide +kernel)) (bc (Yv 0x2c41c73c14ca28538248b4c64c934344c z448 (by decide +kernel)) (bc (Yv 0x20410740a28528808248b40640944c z448 (by decide +kernel)) Nz))))))) (by decide +kernel)
def tc1375:TreeB:=(.leaf (27059225,7,[25,819200,1082369,8658952,26214400]))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1375:Xq12 qn3 14385238 tc1375=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1375:V qn3 14385238 qa80 10:=ePX (Q:=14385238) (M:=qn3) (A:=qa80) (K:=10) (Tz:=14385238) (Uz:=19169193) (mQ:=qn40) (Gz:=32) (Iz:=32) (Lz:=[(16236015,10)]) (Xq10 (Xq11 tc1375) oc1375) (by decide +kernel) (bc (Yv 0x34c2084905d428914548d51148b48744f59334a58650e552 z1373 (by decide +kernel)) Nz) (by decide +kernel)
def tc1383:TreeB:=(.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (723728,4,[2816,65808,131584,526336,720896])) (.leaf (723216,3,[65808,131072,526592,720896]))) (.bZ 120 (.leaf (458823,4,[7,65537,262212,458752,458754])) (.leaf (196611,3,[131074,196608])))) (.bZ 240 (.bZ 200 (.leaf (56797,6,[13,3328,4369,34952,53248])) (.leaf (723899,6,[2816,131618,526472,526475,720896]))) (.bZ 280 (.leaf (39168,3,[2304,34816])) (.bZ 320 (.leaf (56797,6,[13,3328,4369,17476,53248])) (.leaf (3397,3,[257,1092,2053,3328])))))) (.bZ 560 (.bZ 440 (.bZ 400 (.leaf (3397,3,[5,257,1092,3328])) (.leaf (56797,5,[3328,4381,17476,34952,53248]))) (.bZ 480 (.leaf (768944,6,[2816,139808,176672,559232,720896])) (.bZ 520 (.leaf (917702,4,[131074,262212,393280,524422,917504])) (.leaf (921152,4,[131584,263232,527872,658944,917504]))))) (.bZ 640 (.bZ 600 (.leaf (3397,4,[5,257,2048,3328])) (.leaf (3549,4,[273,2184,2189,3328]))) (.bZ 680 (.leaf (56797,6,[13,3328,34952,53521])) (.bZ 720 (.leaf (766139,6,[11,110609,557192,720896])) (.leaf (48059,6,[11,2816,4369,34952,45056])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1383:Xq12 qn0 886534 tc1383=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1383:V qn0 886534 qa14 9:=ePX (Q:=886534) (M:=qn0) (A:=qa14) (K:=9) (Tz:=886534) (Uz:=162041) (mQ:=qn10) (Gz:=qn5) (Iz:=37086701796) (Lz:=[(458871,5),(56589,6),(723899,7),(768944,7),(975086,7),(978656,7)]) (Xq10 (Xq11 tc1383) oc1383) (by decide +kernel) (bc (Yv 0x104185043407449488 z446 (by decide +kernel)) (bc (Yv 0xc30c23073c93883c42c6285 z1244 (by decide +kernel)) (bc (Yv 0x1c41c72c14ca2c820240b4c344c z448 (by decide +kernel)) (bc (Yv 0x14434744130840220b3063c94c3 z448 (by decide +kernel)) (bc (Yv 0x14434744104a34538848208b3863c94c338c z448 (by decide +kernel)) (bc (Yv 0x1443474413453884823863c94c3 z448 (by decide +kernel)) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1388:V 32767 22722 [7,448,3584,28672,4681,9362,18724] 7:=ePV (Q:=22722) (M:=32767) (A:=[7,448,3584,28672,4681,9362,18724]) (K:=7) (Tz:=22722) (Uz:=10045) (mQ:=qn36) (Gz:=32) (Iz:=32) (Lz:=[(29183,7)]) (by decide +kernel) (bc (Yv 0x14408720138a14520808230b08934c z448 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1391:V 65535 55042 qa0 6:=ePV (Q:=55042) (M:=65535) (A:=qa0) (K:=6) (Tz:=55042) (Uz:=10493) (mQ:=qn4) (Gz:=32) (Iz:=31) (Lz:=[(48059,7)]) (by decide +kernel) (bc (Yv 0x1c41c72c13ca2c820230b3c334c z448 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1394:V qn0 886530 qa14 8:=ePV (Q:=886530) (M:=qn0) (A:=qa14) (K:=8) (Tz:=886530) (Uz:=162045) (mQ:=qn27) (Gz:=133152) (Iz:=137312) (Lz:=[(768955,8),(987135,7),(1048560,7)]) (by decide +kernel) (bc (Yv 0x10430a40d20714534b44e4084063cc4034cf3c9 z1388 (by decide +kernel)) (bc (Yv 0x4d040d48f44e z1391 (by decide +kernel)) (bc (Yv 0x1483443013833c244c40948b4ca4d040d48f44e z1391 (by decide +kernel)) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1396:V 511 424 qa21 4:=ePV (Q:=424) (M:=511) (A:=qa21) (K:=4) (Tz:=424) (Uz:=87) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1400:V 511 245 qa21 5:=ePV (Q:=245) (M:=511) (A:=qa21) (K:=5) (Tz:=245) (Uz:=266) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1402:V 4095 1960 qa36 6:=ePV (Q:=1960) (M:=4095) (A:=qa36) (K:=6) (Tz:=1960) (Uz:=2135) (mQ:=qn9) (Gz:=qn1) (Iz:=8525921) (Lz:=[(511,5),(3647,5),(4039,5),(4088,6)]) (by decide +kernel) (bc (Yv 0x0 z1396 (by decide +kernel)) (bc (Yv 0x411072840821482c5289246 z1396 (by decide +kernel)) (bc (Yv 0x2440822082c5286 z1396 (by decide +kernel)) (bc (Yv 0x1020c11431c51842062882472c9 z1400 (by decide +kernel)) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1407:V 511 409 qa21 5:=ePV (Q:=409) (M:=511) (A:=qa21) (K:=5) (Tz:=409) (Uz:=102) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(365,4)]) (by decide +kernel) (bc (Yv 0x82144206203185 z1242 (by decide +kernel)) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1412:V 4095 3353 qa36 7:=ePV (Q:=3353) (M:=4095) (A:=qa36) (K:=7) (Tz:=3353) (Uz:=742) (mQ:=qn9) (Gz:=qn1) (Iz:=8788065) (Lz:=[(3647,6),(4088,6),(511,6),(4039,6)]) (by decide +kernel) (bc (Yv 0x2c9288247 z1407 (by decide +kernel)) (bc (Yv 0x1831c22012462852c42c9288247 z1407 (by decide +kernel)) (bc (Yv 0x411c7104 z1244 (by decide +kernel)) (bc (Yv 0x1c11832022071c92842462c5 z1244 (by decide +kernel)) Nz)))) (by decide +kernel)
theorem expandV (f:Nat → List W → Bool) (Xq21 Tz Uz mQ Gz k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW Tz s.ws) = true)
    (h2:(L.flatMap (kidsL Xq21 mQ Gz (k + 2))).all
      (fun (s:St) => !Xq13 f Xq21 Tz Uz mQ Gz (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !Xq13 f Xq21 Tz Uz mQ Gz (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (stepF Xq21 Tz mQ Gz (k + 2) (Xq13 f Xq21 Tz Uz mQ Gz (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !stepF Xq21 Tz mQ Gz (k+2) (Xq13 f Xq21 Tz Uz mQ Gz (k+2)) s.ls s.pz s.ws=true
  rw [stepF_eq]
  have hng:isGoalW Tz s.ws = false:=by simpa using List.all_eq_true.mp h1 s hs
  rw [hng,Bool.false_or,Bool.not_eq_true']
  cases h:(kidsL Xq21 mQ Gz (k + 2) s).any (fun c => Xq13 f Xq21 Tz Uz mQ Gz (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL Xq21 mQ Gz (k + 2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
lemma glueSlice {α:Type} {xs:List α} {p:α → Bool} {n d:Nat}
 (x:((xs.drop d).take n).all p=true) (y:(xs.drop (d+n)).all p=true):
 (xs.drop d).all p=true:=by
 rw [←List.take_append_drop n (xs.drop d),List.all_append,x,List.drop_drop,y];rfl
namespace Layer1415
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 17)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 16))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 11)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 16)) ws))
def Xq11 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma Xq14 {t u:TreeB} {a:Nat} (x:Xq12 65535 27825 t=true) (y:Xq12 65535 27825 u=true):
 Xq12 65535 27825 (.bZ a t u)=true:=by rw [Xq12,x,y];rfl
def stg0:TreeB:=(.bZ 102 (.bZ 51 (.bZ 17 (.leaf (43520,3,[2560,34816])) (.bZ 34 (.leaf (2313,3,[9,257])) (.leaf (2313,3,[257,2304])))) (.bZ 68 (.leaf (43520,3,[34816,40960])) (.bZ 85 (.leaf (43520,3,[2560,8704])) (.leaf (12291,3,[4097,12288]))))) (.bZ 153 (.bZ 119 (.leaf (12291,3,[8194,12288])) (.bZ 136 (.leaf (43520,3,[8704,40960])) (.leaf (1632,3,[1088,1536])))) (.bZ 170 (.leaf (1632,3,[96,1088])) (.bZ 187 (.leaf (49344,3,[16448,49152])) (.leaf (49344,3,[32896,49152]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg0:Xq12 65535 27825 stg0=true:=by decide +kernel
def stg12:TreeB:=(.bZ 255 (.bZ 221 (.leaf (12291,3,[3,8194])) (.bZ 238 (.leaf (12291,3,[3,4097])) (.leaf (60932,4,[3584,8704,17412,34816,57344])))) (.bZ 272 (.leaf (1632,3,[544,1536])) (.bZ 289 (.leaf (2313,3,[9,2056])) (.leaf (2313,3,[2056,2304])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg12:Xq12 65535 27825 stg12=true:=by decide +kernel
def stg18:TreeB:=(.bZ 357 (.bZ 323 (.leaf (49344,3,[192,16448])) (.bZ 340 (.leaf (1632,3,[96,544])) (.leaf (49344,3,[192,32896])))) (.bZ 391 (.bZ 374 (.leaf (30212,3,[5632,9728,17412,28672])) (.leaf (1360,3,[1088,1280]))) (.bZ 408 (.leaf (20485,3,[4097,20480])) (.leaf (1360,3,[80,1088])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg18:Xq12 65535 27825 stg18=true:=by decide +kernel
def stg25:TreeB:=(.bZ 527 (.bZ 476 (.bZ 442 (.leaf (43744,4,[224,2560,8736,34944,40960])) (.bZ 459 (.leaf (20485,3,[5,4097])) (.leaf (47883,6,qa56)))) (.bZ 493 (.leaf (47883,6,[2816,4353,34824,45056])) (.bZ 510 (.leaf (47883,6,[11,2816,4353,8706])) (.leaf (9824,5,[96,1088,1632]))))) (.bZ 578 (.bZ 544 (.leaf (47883,6,qa55)) (.bZ 561 (.leaf (61152,5,[3584,8736,17632,34944,57344])) (.leaf (30471,5,[7,4353,9986,17412,28672])))) (.bZ 595 (.leaf (61152,6,[3584,17472,34944,57344])) (.bZ 612 (.leaf (12339,4,[3,4113,12288])) (.leaf (61152,6,[3584,8736,17472,57344]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg25:Xq12 65535 27825 stg25=true:=by decide +kernel
def stg37:TreeB:=(.bZ 680 (.bZ 646 (.leaf (1285,3,[5,257])) (.bZ 663 (.leaf (47883,5,[2816,4363,8706,34824,45056])) (.leaf (47883,6,[11,8706,34824,45056])))) (.bZ 697 (.leaf (61152,6,[224,3584,17472,34944])) (.bZ 714 (.leaf (61152,6,[224,8736,17472,57344])) (.leaf (21765,5,[1280,1285,4353,17412])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg37:Xq12 65535 27825 stg37=true:=by decide +kernel
def stg43:TreeB:=(.bZ 782 (.bZ 748 (.leaf (20560,3,[80,16448])) (.bZ 765 (.leaf (2457,4,[9,273,2304])) (.leaf (47883,6,[11,2816,8706,34824])))) (.bZ 816 (.bZ 799 (.leaf (51392,5,[192,16448,49344])) (.leaf (30576,6,[1792,4368,8736,28672]))) (.bZ 833 (.leaf (61152,6,[224,8736,34944,57344])) (.leaf (13936,4,[112,1088,1536,8736,12304])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg43:Xq12 65535 27825 stg43=true:=by decide +kernel
def stg50:TreeB:=(.bZ 952 (.bZ 901 (.bZ 867 (.leaf (55760,4,[208,6416,16448,34944,53248])) (.bZ 884 (.leaf (61152,6,[224,3584,8736,34944])) (.leaf (28679,5,[7,16388,20485])))) (.bZ 918 (.leaf (21840,5,[1280,1360,4368,17472])) (.bZ 935 (.leaf (30576,5,[112,5904,8736,17472,28672])) (.leaf (61152,4,[11808,17632,34944,57344]))))) (.bZ 1003 (.bZ 969 (.leaf (28791,5,[7,4113,8226,16500,28672])) (.bZ 986 (.leaf (52700,6,[208,3328,17476,34952,49152])) (.leaf (3341,5,[13,1028,1285])))) (.bZ 1020 (.leaf (45195,5,[11,8194,32904,45056])) (.bZ 1037 (.leaf (3816,4,[224,544,1256,2184,3584])) (.leaf (1360,3,[272,336,1280]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg50:Xq12 65535 27825 stg50=true:=by decide +kernel
def stg62:TreeB:=(.bZ 1105 (.bZ 1071 (.leaf (56581,5,[3328,4353,17412,55296,56576])) (.bZ 1088 (.leaf (43777,5,[257,2817,8705])) (.leaf (1285,3,[257,1280,1284])))) (.bZ 1122 (.leaf (21765,5,[4353,17412,20480,20485])) (.bZ 1139 (.leaf (56784,5,[208,3328,17472,34944,53520])) (.leaf (20560,3,[16448,20480])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg62:Xq12 65535 27825 stg62=true:=by decide +kernel
def stg68:TreeB:=(.bZ 1207 (.bZ 1173 (.leaf (57570,4,[224,8226,16610,32896,57344])) (.bZ 1190 (.leaf (47883,6,[11,4353,34827,45056])) (.leaf (3808,4,[544,1088,3584])))) (.bZ 1241 (.bZ 1224 (.leaf (61152,6,[224,8928,17472,57344])) (.leaf (1904,5,[112,272,1360]))) (.bZ 1258 (.leaf (53456,5,[208,4112,20560,53248])) (.leaf (28791,5,[112,4113,8226,16455,28672])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg68:Xq12 65535 27825 stg68=true:=by decide +kernel
def stg75:TreeB:=(.bZ 1377 (.bZ 1326 (.bZ 1292 (.leaf (53469,5,[208,4125,16452,32904,53248])) (.bZ 1309 (.leaf (61152,5,[224,11808,17472,34944,57344])) (.leaf (48048,5,[2816,4528,34944,45056])))) (.bZ 1343 (.leaf (2859,5,[11,299,546,2056,2816])) (.bZ 1360 (.leaf (47883,7,[11,2816,4353,8706])) (.leaf (60992,4,[3584,8704,17472,34816,57344]))))) (.bZ 1428 (.bZ 1394 (.leaf (30576,6,[1792,1904,4368,17472])) (.bZ 1411 (.leaf (48048,5,[2816,4528,8736,45056])) (.leaf (56656,6,[4368,17472,36096,53248])))) (.bZ 1445 (.leaf (30469,6,[4353,9984,17412,28672])) (.bZ 1462 (.leaf (3816,4,[224,544,1088,2184,3584])) (.leaf (30471,6,[1792,8706,17412,28672]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg75:Xq12 65535 27825 stg75=true:=by decide +kernel
def stg87:TreeB:=(.bZ 1530 (.bZ 1496 (.leaf (57570,4,[224,8226,16448,32896,57344])) (.bZ 1513 (.leaf (371,3,[3,112,273,290])) (.leaf (57568,4,[16448,32896,57344])))) (.bZ 1547 (.leaf (61166,7,[224,3584,8738,34952,57344])) (.bZ 1564 (.leaf (61152,7,[224,3584,17472,34944])) (.leaf (2441,5,[257,2304,2313])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg87:Xq12 65535 27825 stg87=true:=by decide +kernel
def stg93:TreeB:=(.bZ 1632 (.bZ 1598 (.leaf (61152,7,[224,8736,17472,57344])) (.bZ 1615 (.leaf (47883,7,[2816,4353,34824,45056])) (.leaf (53385,4,[9,4097,32904,53248])))) (.bZ 1666 (.bZ 1649 (.leaf (30471,5,[7,4353,8706,18180,28672])) (.leaf (21840,5,[4368,17472,20480,20560]))) (.bZ 1683 (.leaf (47883,7,qa55)) (.leaf (47883,7,qa56)))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg93:Xq12 65535 27825 stg93=true:=by decide +kernel
def tc1415:TreeB:=(.bZ 850 (.bZ 425 (.bZ 204 stg0 (.bZ 306 stg12 stg18)) (.bZ 629 stg25 (.bZ 731 stg37 stg43))) (.bZ 1275 (.bZ 1054 stg50 (.bZ 1156 stg62 stg68)) (.bZ 1479 stg75 (.bZ 1581 stg87 stg93))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1415:Xq12 65535 27825 tc1415=true:=(Xq14 (a:=850) (Xq14 (a:=425) (Xq14 (a:=204) ostg0 (Xq14 (a:=306) ostg12 ostg18)) (Xq14 (a:=629) ostg25 (Xq14 (a:=731) ostg37 ostg43))) (Xq14 (a:=1275) (Xq14 (a:=1054) ostg50 (Xq14 (a:=1156) ostg62 ostg68)) (Xq14 (a:=1479) ostg75 (Xq14 (a:=1581) ostg87 ostg93))))
abbrev coreR:List St:=(((Xq0 65535 27825 [(61166,7),(1911,6),(30471,6),(30583,8),(56797,8)] qa37).sublists.filter (okRoot qn8 qn7 562444514 9)).map (fun l=>⟨0,Nat.sub 562444514 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL 65535 qn8 qn7 8)
abbrev funR (i:Nat) (z:St):Bool:= !Xq13 (speedB tc1415 (Xq11 tc1415)) 65535 27825 37710 qn8 qn7 i z.ls z.pz z.ws
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 172).all (funR 8)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece172:((kidsR.drop 172).take 154).all (funR 8)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece326:((kidsR.drop 326).take 101).all (funR 8)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece427:(kidsR.drop 427).all (funR 8)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 9)=true:=expandV (speedB tc1415 (Xq11 tc1415)) 65535 27825 37710 qn8 qn7 6 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 8) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 8) (d:=172) piece172 (glueSlice (xs:=kidsR) (p:=funR 8) (d:=326) piece326 piece427)))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1415:V 65535 27825 qa37 9:=ePX (Q:=27825) (M:=65535) (A:=qa37) (K:=9) (Tz:=27825) (Uz:=37710) (mQ:=qn8) (Gz:=qn7) (Iz:=562444514) (Lz:=[(61166,7),(1911,6),(30471,6),(30583,8),(56797,8)]) (Xq10 (Xq11 tc1415) oc1415) (by decide +kernel) (bc (Yv 0x4124714434a08228834538b1432c93863cc z1402 (by decide +kernel)) (bc (Yv 0x41247289288144246 z1244 (by decide +kernel)) (bc (Yv 0x241203282287249248344306385 z1244 (by decide +kernel)) (bc (Yv 0x24834b14520730a14434938c346 z1412 (by decide +kernel)) (bc (Yv 0x3c80c22cb3c530720a3c4389306 z1412 (by decide +kernel)) Nz))))) wholer
end Layer1415
open Layer1415 (z1415)
def tc1418:TreeB:=(.bZ 640 (.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (405504,3,[12288,270336])) (.leaf (24118007,4,[2097218,16777751,24117248]))) (.bZ 120 (.leaf (6291462,3,[2097154,6291456])) (.leaf (21626880,3,[655360,17301504])))) (.bZ 240 (.bZ 200 (.leaf (23593088,4,[2621440,17301504,23068672])) (.leaf (21626880,3,[17301504,20971520]))) (.bZ 280 (.leaf (24871671,6,[23,753664,2162754,17302032,24117248])) (.leaf (405504,3,[270336,393216]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (16236000,6,[15360,2604096,8659200,15728640])) (.leaf (14694400,4,[2099200,8396800,14680064]))) (.bZ 440 (.leaf (6291462,3,[6,2097154])) (.leaf (30439328,5,[29696,8397056,25191168,30408704])))) (.bZ 560 (.bZ 520 (.leaf (24871671,6,[23,753664,754423,2162754,17302032])) (.leaf (30303104,7,[24576,917504,8659200,17326592,29360128]))) (.bZ 600 (.leaf (24871671,6,[753664,753687,2162754,17302032,24117248])) (.leaf (31389600,7,[29696,950272,8659200,25977600,30408704])))))) (.bZ 960 (.bZ 800 (.bZ 720 (.bZ 680 (.leaf (31389600,7,[29696,950272,980896,8659200,17318400])) (.leaf (10748160,3,[2359296,10485760]))) (.bZ 760 (.leaf (14694400,4,[14336,2099200,8396800])) (.leaf (31389600,6,[950272,979968,8659200,17331712,30408704])))) (.bZ 880 (.bZ 840 (.leaf (31389600,7,[950272,8659200,17318400,30408704,30438400])) (.leaf (23000992,6,[29696,270592,950272,17318400,22020096]))) (.bZ 920 (.leaf (26112896,7,[28672,917504,17318400,25165824,25436416])) (.leaf (31389600,7,[29696,950272,17318400,22730400,30408704]))))) (.bZ 1120 (.bZ 1040 (.bZ 1000 (.leaf (10306,3,[8194,10240])) (.leaf (33522656,6,[8651008,17302016,30409632,32505856]))) (.bZ 1080 (.leaf (15744495,6,[15360,2099266,8397064,8397071,15728640])) (.leaf (32538623,7,[31744,2099266,8397064,16794143,32505856])))) (.bZ 1200 (.bZ 1160 (.leaf (6699392,6,[14336,270592,407552,2492416,6291456])) (.leaf (15729135,5,[15,8388872,10486090,15728640]))) (.bZ 1240 (.leaf (31389600,7,[29696,979968,8659200,17318400,30408704])) (.bZ 1280 (.leaf (33554400,7,[3115072,8659200,8682752,17318400,32505856])) (.leaf (14692678,6,[6,12288,2109506,8397056,14680064]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1418:Xq12 qn3 14441474 tc1418=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1418:V qn3 14441474 qa10 10:=ePX (Q:=14441474) (M:=qn3) (A:=qa10) (K:=10) (Tz:=14441474) (Uz:=19112957) (mQ:=qn44) (Gz:=qn7) (Iz:=545396962) (Lz:=[(31389600,8),(11545963,7),(16236015,9),(32471070,10),(29223963,10)]) (Xq10 (Xq11 tc1418) oc1418) (by decide +kernel) (bc (Yv 0x1411c22032443c944a48b4cc48530634738850d58e5cf610 z1247 (by decide +kernel)) (bc (Yv 0x2042073415ca14534828250b2065092c354c z448 (by decide +kernel)) (bc (Yv 0x1453cd5112891c744f5933cb1c650e5522ca3c85905d450c z1394 (by decide +kernel)) (bc (Yv 0x8244a58e3061044cc61038810348b5cf58710140954d4c5 z1415 (by decide +kernel)) (bc (Yv 0x23ca50e2861044cc61038810348b5cf50740954d4c5 z1415 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1422:V 4095 3114 [15,240,3840,273,546,1092,2184] 6:=ePV (Q:=3114) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=6) (Tz:=3114) (Uz:=981) (mQ:=qn2) (Gz:=2080) (Iz:=2081) (Lz:=[(3003,5),(3822,6)]) (by decide +kernel) (bc (Yv 0x1011c71442022c8245243149 z1396 (by decide +kernel)) (bc (Yv 0x1831c21411860c51c42892c8247 z1407 (by decide +kernel)) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1430:V 4095 2834 qa36 6:=ePV (Q:=2834) (M:=4095) (A:=qa36) (K:=6) (Tz:=2834) (Uz:=1261) (mQ:=qn2) (Gz:=qn7) (Iz:=545400994) (Lz:=[(1563,4),(438,4),(3126,4),(4039,6),(4088,6)]) (by decide +kernel) (bc (Yv 0x2246103285 z1242 (by decide +kernel)) (bc (Yv 0x821442060811031c5 z1242 (by decide +kernel)) (bc (Yv 0x821442c6081103285 z1242 (by decide +kernel)) (bc (Yv 0x1811c32022442862c5 z1244 (by decide +kernel)) (bc (Yv 0x1811c32020c71091482442862c5 z1244 (by decide +kernel)) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1437:V 65535 55334 qa37 8:=ePV (Q:=55334) (M:=65535) (A:=qa37) (K:=8) (Tz:=55334) (Uz:=10201) (mQ:=qn4) (Gz:=qn5) (Iz:=34922440865) (Lz:=[(48059,7),(28791,6),(47883,6),(48048,6),(30583,7),(61166,8)]) (by decide +kernel) (bc (Yv 0x10420730a1031c62c93cc1c530834b z1430 (by decide +kernel)) (bc (Yv 0x103182141184309388347 z1407 (by decide +kernel)) (bc (Yv 0x2012432c22072c90c83043463c5 z1244 (by decide +kernel)) (bc (Yv 0x2012432c21071493043463c5 z1244 (by decide +kernel)) (bc (Yv 0x20520700830628120320438224930b38c34a z1422 (by decide +kernel)) (bc (Yv 0x28818238b08524714134a3442c93833cc346 z1412 (by decide +kernel)) Nz)))))) (by decide +kernel)
def tc1440:TreeB:=(.bZ 600 (.bZ 280 (.bZ 120 (.bZ 40 (.leaf (557073,3,[524304,557056])) (.bZ 80 (.leaf (574464,3,[540672,557056])) (.leaf (574464,3,[17408,540672])))) (.bZ 200 (.bZ 160 (.leaf (98400,3,[65600,98304])) (.leaf (557073,3,[17,524304]))) (.bZ 240 (.leaf (19008,3,[2112,18432])) (.leaf (196800,3,[65600,196608]))))) (.bZ 440 (.bZ 360 (.bZ 320 (.leaf (98400,3,[96,65600])) (.leaf (10250,3,[2050,10240]))) (.bZ 400 (.leaf (19008,3,[576,2112])) (.leaf (623219,6,[19,608,65602,524816,622592])))) (.bZ 520 (.bZ 480 (.leaf (196800,3,[192,65600])) (.leaf (642656,6,[19456,67648,541184,622592]))) (.bZ 560 (.leaf (642656,6,[608,67648,541184,622592])) (.leaf (623187,6,[19,65602,524880,622592])))))) (.bZ 920 (.bZ 760 (.bZ 680 (.bZ 640 (.leaf (19026,4,[576,2114,18432])) (.leaf (642656,6,[19456,67648,608832,622592]))) (.bZ 720 (.leaf (328000,3,[65600,327680])) (.leaf (642656,7,[19456,67648,541184,622592])))) (.bZ 840 (.bZ 800 (.leaf (709653,5,[21,152580,540688,688128])) (.leaf (979997,7,[29,135172,270344,540688,950272]))) (.bZ 880 (.leaf (30653,6,[4228,9128,16912,29696])) (.leaf (641043,6,[19,83970,540688,622592]))))) (.bZ 1080 (.bZ 1000 (.bZ 960 (.leaf (979997,7,[29696,135172,270344,540688,950272])) (.leaf (642067,6,[19456,67586,67603,540688,622592]))) (.bZ 1040 (.leaf (709653,6,[21,21504,135172,540688])) (.leaf (642067,6,[19,19456,19475,67586,540688])))) (.bZ 1160 (.bZ 1120 (.leaf (844825,5,[25600,270361,540688,819200])) (.leaf (372064,6,[67648,270592,360448,360800]))) (.bZ 1200 (.leaf (623219,6,[19,627,65602,524816,622592])) (.leaf (979997,6,[29,29696,135172,540688,958472])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1440:Xq12 qn0 450646 tc1440=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1440:V qn0 450646 qa81 10:=ePX (Q:=450646) (M:=qn0) (A:=qa81) (K:=10) (Tz:=450646) (Uz:=597929) (mQ:=qn10) (Gz:=qn1) (Iz:=8525987) (Lz:=[(28539,7),(912411,8),(507375,9),(1014750,10)]) (Xq10 (Xq11 tc1440) oc1440) (by decide +kernel) (bc (Yv 0x1452072482060c320428934b38c38a z1422 (by decide +kernel)) (bc (Yv 0x2882c234b3850072c10ca3843c940348c4c6 z1412 (by decide +kernel)) (bc (Yv 0x1452893cd1c73cb44f3c834c49048634a40e z1437 (by decide +kernel)) (bc (Yv 0x1c230a44e08630438c4d010820344b48f30730148940d z1415 (by decide +kernel)) Nz)))) (by decide +kernel)
def tc1447:TreeB:=(.bZ 1080 (.bZ 520 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (657419,3,[11,131074,526344,655360])) (.bZ 80 (.leaf (657419,3,[1,11,526344,655362])) (.leaf (2603,3,[1,11,546,2088])))) (.bZ 160 (.leaf (29187,3,[3,4097,8706,28672])) (.bZ 200 (.leaf (29232,3,[4112,8736,16432,28672])) (.leaf (714752,3,[57344,559104,663552]))))) (.bZ 360 (.bZ 280 (.leaf (908544,4,[279552,316416,559104,851968])) (.bZ 320 (.leaf (29187,3,[4097,8706,16387,28672])) (.leaf (683,3,[11,136,160,546])))) (.bZ 440 (.bZ 400 (.leaf (13107,4,[3,48,8738,12291])) (.leaf (854028,3,[12,262156,526344,851968]))) (.bZ 480 (.leaf (657419,3,[11,131074,526344,655361])) (.leaf (348160,3,[20480,278528])))))) (.bZ 800 (.bZ 640 (.bZ 560 (.leaf (2603,3,[11,546,2057,2088])) (.bZ 600 (.leaf (907277,6,[13,53248,559112,837644,851968])) (.leaf (907264,4,[53248,69632,278528,559104,851968])))) (.bZ 720 (.bZ 680 (.leaf (907264,5,[53248,55296,278528,559104])) (.leaf (2603,3,[11,546,2056,2088]))) (.bZ 760 (.leaf (4659,3,[546,4099,4113,4144])) (.leaf (658091,6,[1,11,160,526472,655360]))))) (.bZ 920 (.bZ 840 (.leaf (657423,5,[4,15,131074,526348,655360])) (.bZ 880 (.leaf (907273,6,[9,53257,278528,559112,851968])) (.leaf (65295,4,[15,8706,39177,52236,61440])))) (.bZ 1000 (.bZ 960 (.leaf (908557,6,[13,53248,279565,559112,851968])) (.leaf (908544,5,[53248,279552,349440,851968]))) (.bZ 1040 (.leaf (874505,5,[20480,278528,282633,526344,851968])) (.leaf (657419,3,[11,526344,655362,655363]))))))) (.bZ 1640 (.bZ 1360 (.bZ 1200 (.bZ 1120 (.leaf (393312,3,[131104,393216])) (.bZ 1160 (.leaf (55305,3,[4097,16393,34824,53248])) (.leaf (489328,5,[28672,70000,139808,279616,458752])))) (.bZ 1280 (.bZ 1240 (.leaf (489328,6,[112,28672,69904,279616,458752])) (.leaf (919566,4,[14,2060,262148,526344,917506]))) (.bZ 1320 (.leaf (59944,4,[8736,16392,34824,51240,57344])) (.leaf (55979,6,[11,546,16544,34952,53248]))))) (.bZ 1480 (.bZ 1400 (.leaf (489223,5,[28672,69895,139778,279556,458752])) (.bZ 1440 (.leaf (13107,4,[3,48,8738,12336])) (.leaf (645120,3,[53248,559104,575488,593920])))) (.bZ 1560 (.bZ 1520 (.leaf (59936,3,[8736,34848,51232,57344])) (.leaf (393222,3,[131074,393216]))) (.bZ 1600 (.leaf (908557,5,[13,53248,838668,851968,869380])) (.leaf (657419,3,[11,526344,526345,655362])))))) (.bZ 1920 (.bZ 1760 (.bZ 1680 (.leaf (907277,6,[13,53248,559112,628745,851968])) (.bZ 1720 (.leaf (58024,4,[8736,16392,16552,32904,57344])) (.leaf (908557,6,[53248,279556,279565,559112,851968])))) (.bZ 1840 (.bZ 1800 (.leaf (33454,4,[14,546,32772,32904,32932])) (.leaf (657419,3,[11,2057,526344,655362]))) (.bZ 1880 (.leaf (35374,4,[14,546,32772,34824,34860])) (.leaf (683,3,[11,136,161,546]))))) (.bZ 2040 (.bZ 1960 (.leaf (2607,5,[4,15,546,2092])) (.bZ 2000 (.leaf (723899,6,[11,65969,131618,720896])) (.leaf (4095,4,[15,546,2457,3276,3324])))) (.bZ 2120 (.bZ 2080 (.leaf (920586,4,[131074,263178,526344,657408,917504])) (.leaf (393222,3,[262148,393216]))) (.bZ 2160 (.leaf (2603,3,[11,546,2088,2089])) (.leaf (56589,4,[13,34824,52236,54276]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1447:Xq12 qn0 831530 tc1447=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1447:V qn0 831530 qa23 9:=ePX (Q:=831530) (M:=qn0) (A:=qa23) (K:=9) (Tz:=831530) (Uz:=217045) (mQ:=qn27) (Gz:=qn7) (Iz:=579479713) (Lz:=[(1048335,8),(65535,7),(921326,7),(978656,7),(908557,7)]) (Xq10 (Xq11 tc1447) oc1447) (by decide +kernel) (bc (Yv 0x2052872462c840d48f44e4d040948b44a4cc z1227 (by decide +kernel)) (bc (Yv 0x28c188084390 z1358 (by decide +kernel)) (bc (Yv 0x28408148a2c52824cb4864894c344c z448 (by decide +kernel)) (bc (Yv 0x28438148a2c53c24cb48648934344c z448 (by decide +kernel)) (bc (Yv 0x20440a30728508248b3882c62034cc3c9 z1225 (by decide +kernel)) Nz))))) (by decide +kernel)
namespace Layer1450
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
def Xq11 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma Xq14 {t u:TreeB} {a:Nat} (x:Xq12 qn6 qn13 t=true) (y:Xq12 qn6 qn13 u=true):
 Xq12 qn6 qn13 (.bZ a t u)=true:=by rw [Xq12,x,y];rfl
def stg0:TreeB:=(.bZ 155 (.bZ 62 (.bZ 31 (.leaf (29384720,3,[4194304,8396816,16793616,29360128])) (.leaf (692060160,3,[553648128,671088640]))) (.bZ 93 (.leaf (704643093,4,[33554433,536870928,704643072])) (.bZ 124 (.leaf (940441600,4,[268697600,537395200,939524096])) (.leaf (201326784,3,[67108928,201326592]))))) (.bZ 217 (.bZ 186 (.leaf (637554291,5,[19,608,3171,33555489,67110978])) (.leaf (761288704,4,[20992000,23068672,138416128]))) (.bZ 248 (.leaf (18874944,3,[16777728,18874368])) (.bZ 279 (.leaf (761289408,6,[704,23068672,69208128,138416256,738197504])) (.leaf (761289408,6,[704,23068672,69208128,553665024,738197504]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg0:Xq12 qn6 qn13 stg0=true:=by decide +kernel
def stg10:TreeB:=(.bZ 465 (.bZ 372 (.bZ 341 (.leaf (571245568,3,[262144,819200,33588224,570949632])) (.leaf (795892759,7,[23,34604033,91228162,553664528,771751936]))) (.bZ 403 (.leaf (657476627,6,[19,87033858,553664528,637534208])) (.bZ 434 (.leaf (761289408,6,[704,23068672,138416256,553665024,738197504])) (.leaf (53477376,3,[34603008,35651584]))))) (.bZ 527 (.bZ 496 (.leaf (939536404,4,[134221828,268443648,268443668,536870928,939524096])) (.leaf (657476627,6,[19,19922944,34604033,69208066,637534208]))) (.bZ 558 (.leaf (234885127,4,[7,4101,33554433,134221828,234881026])) (.bZ 589 (.leaf (637554291,6,[19,608,33555489,536887824,637534208])) (.leaf (637554291,6,[19,608,67110978,536887824,637534208]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg10:Xq12 qn6 qn13 stg10=true:=by decide +kernel
def stg20:TreeB:=(.bZ 775 (.bZ 682 (.bZ 651 (.leaf (201326784,3,[134217856,201326592])) (.leaf (726684693,7,[21,22020096,34604033,138416132,704643072]))) (.bZ 713 (.leaf (726684693,6,[21,22020096,553664528,704643072,705692673])) (.bZ 744 (.leaf (30162944,3,[4194304,9175040,17317888,29360128])) (.leaf (234888423,7,[7,224,33555489,134221956,234881024]))))) (.bZ 837 (.bZ 806 (.leaf (726684693,6,[21,22020096,22041621,34604033,553664528])) (.leaf (969830400,7,[29360128,277094400,554188800,939524096,940441600]))) (.bZ 868 (.leaf (835612672,7,[917504,29360128,554188800,805306368,813965312])) (.bZ 899 (.leaf (234888199,5,[7,67110914,100666371,234881024])) (.leaf (29384724,4,[4194308,8396820,16793616,20987904,29360128]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg20:Xq12 qn6 qn13 stg20=true:=by decide +kernel
def stg30:TreeB:=(.bZ 1085 (.bZ 992 (.bZ 961 (.leaf (234888423,6,[7,33555681,67110978,234881024])) (.leaf (236979264,3,[33555520,69206080,136314880,234881024]))) (.bZ 1023 (.leaf (19923008,3,[1048640,2097216])) (.bZ 1054 (.leaf (726684693,6,[21,55575553,553664528,704643072])) (.leaf (939552796,5,[28,12300,134221828,268443656]))))) (.bZ 1147 (.bZ 1116 (.leaf (657477216,6,[608,19922944,69208128,553665024,637534208])) (.leaf (969830400,7,[917504,29360128,277094400,831283200,939524096]))) (.bZ 1178 (.leaf (26525712,5,[8650768,8683536,9732112,16793616,26214400])) (.bZ 1209 (.leaf (470235136,5,[405504,458752,134352896,268705792])) (.leaf (35907,4,[3,2114,32771,33857]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg30:Xq12 qn6 qn13 stg30=true:=by decide +kernel
def stg40:TreeB:=(.bZ 1395 (.bZ 1302 (.bZ 1271 (.leaf (939528220,4,[28,4100,134221828,268435464,939524112])) (.leaf (968912924,6,[28,29360128,415248396,830496792,939524096]))) (.bZ 1333 (.leaf (968912924,7,[28,29360128,138416132,276832264,939524096])) (.bZ 1364 (.leaf (654311424,3,[83886080,553648128])) (.leaf (29384720,4,[8396800,16793616,20987904,29360128]))))) (.bZ 1457 (.bZ 1426 (.leaf (24141559,6,[23,736,16794128,24118305,24122533])) (.leaf (865920000,6,[819200,26214400,311731200,831283200,838860800]))) (.bZ 1488 (.leaf (10834,3,[528,576,2114,8210])) (.bZ 1519 (.leaf (14070797,6,[13,425984,9741321,12988428,13631488])) (.leaf (657476627,6,[19,19922944,69208066,553664528,637534208]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg40:Xq12 qn6 qn13 stg40=true:=by decide +kernel
def stg50:TreeB:=(.bZ 1705 (.bZ 1612 (.bZ 1581 (.leaf (968912924,7,[29360128,276832264,553664528,939524096,939524124])) (.leaf (19943027,5,[19,608,19026,2099266,16794128]))) (.bZ 1643 (.leaf (968892416,4,[163577856,276832256,536870912,553648128,939524096])) (.bZ 1674 (.leaf (795892759,6,[23,23091222,91228162,553664528,771751936])) (.leaf (969830400,7,[917504,29360128,30306304,277094400,554188800]))))) (.bZ 1767 (.bZ 1736 (.leaf (654312448,4,[83886080,553648128,637534208])) (.leaf (20987925,4,[1,21,16401,16793616]))) (.bZ 1798 (.leaf (839156753,5,[33588225,268697617,268730385,536870928,838860800])) (.bZ 1829 (.leaf (704647189,4,[21,33554433,134221828,704643088,704647168])) (.leaf (234886340,5,[33555648,33555652,67108928,134221956,234881024]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg50:Xq12 qn6 qn13 stg50=true:=by decide +kernel
def stg60:TreeB:=(.bZ 2015 (.bZ 1922 (.bZ 1891 (.leaf (939536388,4,[12292,134221828,268443652])) (.leaf (380644363,6,[45089793,45089803,276832264,369098752]))) (.bZ 1953 (.leaf (726684693,4,[21,55575553,138416132,721436688,726680593])) (.bZ 1984 (.leaf (839681024,4,[819200,33588224,268697600,839385088,839647232])) (.leaf (692060160,3,[20971520,553648128]))))) (.bZ 2077 (.bZ 2046 (.leaf (704647189,4,[21,33554433,134221828,536870928,704643072])) (.leaf (484456896,6,[69208128,148902016,148902336,276832512,469762048]))) (.bZ 2108 (.leaf (27059225,6,[819200,8658952,9741337,17317904,26214400])) (.bZ 2139 (.leaf (865083392,4,[59768832,276832256,536870912,553648128,838860800])) (.leaf (234886148,3,[5124,33555460,134221828,234881024]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg60:Xq12 qn6 qn13 stg60=true:=by decide +kernel
def stg70:TreeB:=(.bZ 2325 (.bZ 2232 (.bZ 2201 (.leaf (363584,3,[33856,67648,262144,360448])) (.leaf (771776247,7,[23,33555489,67110978,536888048,771751936]))) (.bZ 2263 (.leaf (657476627,5,[19,34604033,553664528,570442769,637534208])) (.bZ 2294 (.leaf (675282965,3,[21,138412036,138412037,671088656])) (.leaf (234885127,4,[7,33554433,134221828,234881026,234885120]))))) (.bZ 2418 (.bZ 2356 (.leaf (899705664,6,[832,10496320,27262976,276832512])) (.bZ 2387 (.leaf (969830400,7,[917504,29360128,277094400,554188800,939524096])) (.leaf (637554291,6,[19,67110978,536887920,637534208])))) (.bZ 2449 (.leaf (27059225,6,[819200,8658969,9741337,17317904,26214400])) (.bZ 2480 (.leaf (380644704,6,[45089824,45090144,69208128,276832512,369098752])) (.leaf (934308864,6,[26240000,28311552,34604032,276832256]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg70:Xq12 qn6 qn13 stg70=true:=by decide +kernel
def tc1450:TreeB:=(.bZ 1240 (.bZ 620 (.bZ 310 stg0 stg10) (.bZ 930 stg20 stg30)) (.bZ 1860 (.bZ 1550 stg40 stg50) (.bZ 2170 stg60 stg70)))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1450:Xq12 qn6 qn13 tc1450=true:=(Xq14 (a:=1240) (Xq14 (a:=620) (Xq14 (a:=310) ostg0 ostg10) (Xq14 (a:=930) ostg20 ostg30)) (Xq14 (a:=1860) (Xq14 (a:=1550) ostg40 ostg50) (Xq14 (a:=2170) ostg60 ostg70)))
abbrev coreR:List St:=(((Xq0 qn6 qn13 [(369470827,8),(470235598,8),(900556800,7),(234888423,7),(726684693,7),(27059225,7),(16236015,9),(1004467229,10),(1041235967,11),(519552015,10),(1073741792,11),(1072694271,11),(29224827,10),(1039074240,10)] qa57).sublists.filter (okRoot qn41 qn38 qn45 12)).map (fun l=>⟨0,Nat.sub qn45 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL qn6 qn41 qn38 11)
abbrev funR (i:Nat) (z:St):Bool:= !Xq13 (speedB tc1450 (Xq11 tc1450)) qn6 qn13 611614633 qn41 qn38 i z.ls z.pz z.ws
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 36).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece36:((kidsR.drop 36).take 12).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece48:(kidsR.drop 48).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 12)=true:=expandV (speedB tc1450 (Xq11 tc1450)) qn6 qn13 611614633 qn41 qn38 9 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 11) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=36) piece36 piece48))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1450:V qn6 qn13 qa57 12:=ePX (Q:=qn13) (M:=qn6) (A:=qa57) (K:=12) (Tz:=qn13) (Uz:=611614633) (mQ:=qn41) (Gz:=qn38) (Iz:=qn45) (Lz:=[(369470827,8),(470235598,8),(900556800,7),(234888423,7),(726684693,7),(27059225,7),(16236015,9),(1004467229,10),(1041235967,11),(519552015,10),(1073741792,11),(1072694271,11),(29224827,10),(1039074240,10)]) (Xq10 (Xq11 tc1450) oc1450) (by decide +kernel) (bc (Yv 0x3490c334648c70f2873443ca64d48828540b68e z1335 (by decide +kernel)) (bc (Yv 0x3493460c348c70f3083050c244b6ce48748448140a68d z1338 (by decide +kernel)) (bc (Yv 0x2c468754140a3857486024cb3467095c348c z448 (by decide +kernel)) (bc (Yv 0x28414764a3050826cb2c62c968c z448 (by decide +kernel)) (bc (Yv 0x28450764a3055880826cb38660930374c z448 (by decide +kernel)) (bc (Yv 0x28450a3c73452825cb48838634360c4c9 z1225 (by decide +kernel)) (bc (Yv 0x2891455113cd34c2885d449048b48759344f34a58655250e z1364 (by decide +kernel)) (bc (Yv 0x28550d3c96513470c35cf48b7135060c258e44a6d25c87046104cc754 z1251 (by decide +kernel)) (bc (Yv 0x7186557596d7696 z1375 (by decide +kernel)) (bc (Yv 0x28550d6513c92c654e69264a5485d071448c50758f6d368b z1383 (by decide +kernel)) (bc (Yv 0x28630838a3492c72813033853442c25105926145d35516556d775971869664b6cd74f70e68c z1418 (by decide +kernel)) (bc (Yv 0x50b58d5ce60f54c6506d2713754691 z1440 (by decide +kernel)) (bc (Yv 0x2891455113cd34b3470c35d35cf5cc2481446146105ca34655250e z1447 (by decide +kernel)) (bc (Yv 0x1c258a6ce44658460c7504c82035cb70f48748154968d405 z1415 (by decide +kernel)) Nz)))))))))))))) wholer
end Layer1450
open Layer1450 (z1450)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4095:root 4095:=extension 4095 6 us4095 (fun w:Nat=>if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn24 then qn19 else if w=qn25 then qn20 else if w=qn26 then qn21 else if w=qn5 then qn11 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Xq8 (L:=[(2862220574720,2208821411840,8),(1305988902931,68987920402,8),(3630133411840,2203591901184,8),(1030796144655,549757657094,9),(3071651348480,2212043423744,8),(3420702638080,2200369889280,8),(3909374443520,2208020037632,8),(1855433060379,549760802834,9),(2442771824675,2200097783810,8),(2652142307750,2203318222982,8),(3504693525747,1168231243922,9),(3161108179840,824635433088,9),(1718412902425,618882400272,8),(3435987152000,3298539741312,8),(1884869885979,216224759826,9),(4118789992507,4064515596306,11),(3978228633657,3857958961168,10),(3979169992761,3377320820752,10),(4118789992448,1315736526848,10),(4328219992064,1525116182528,10),(4118789992507,1865492340754,11),(3281082314752,976167510016,11),(3769739996544,1378953076864,10),(2164117995551,151806279702,11),(2164117995551,701562093590,11),(4118789996224,1247017050240,11),(4328219996032,425604554880,11),(3978228633600,1658935705600,9),(3711757938048,275146481792,9),(4048006917760,1108101701760,9),(2164117997535,14367326358,12)]) (by decide +kernel) (bc (Yv 0xa447425c18c39086064857879cc6ca54984b z61 (by decide +kernel)) (bc (Yv 0x904602301303948646345607a0c70a40934b z61 (by decide +kernel)) (bc (Yv 0xa447428c15c3988686805507a0c70a88958b z61 (by decide +kernel)) (bc (Yv 0x90498c9509c830338b34f94730904d90548250a4ce546 z821 (by decide +kernel)) (bc (Yv 0xa447425c18c39886865058079cc6ca54984b z61 (by decide +kernel)) (bc (Yv 0xa447428c15c3908606785487a0c70a88958b z61 (by decide +kernel)) (bc (Yv 0xa445c28c17439c85468456c7a0c58a88970b z61 (by decide +kernel)) (bc (Yv 0x904a0c9509c830340b34f94710904d90548258a4ce546 z821 (by decide +kernel)) (bc (Yv 0xa441428c15c39088c678548794c8ca7c94cb z61 (by decide +kernel)) (bc (Yv 0xa448c22c11439487c69458c798c80a7cb z61 (by decide +kernel)) (bc (Yv 0xa5094e90da0f2c82c61852872c428344c94a90940b z874 (by decide +kernel)) (bc (Yv 0xa5094e9cd98f2c82c62452075c44c254150344c94aa4998b z874 (by decide +kernel)) (bc (Yv 0x90a6074849cb4826c8545a0c543709586 z882 (by decide +kernel)) (bc (Yv 0xa0a281407584a4b2c24485c594c4433494c6 z882 (by decide +kernel)) (bc (Yv 0x9c7a089059460c390484f89078d7ce6cb70c60964a z910 (by decide +kernel)) (bc (Yv 0x906a4a9c8947a099050c39046107546d265171330b6cf60d34c64e7958d98577d6898 z971 (by decide +kernel)) (bc (Yv 0x9c60c254e3ca852a489c45d084c8d490548d489791a0790358f78b893 z992 (by decide +kernel)) (bc (Yv 0x90600260e30a792a4890475078c8d49c59016cd749851a079c370f84b893 z992 (by decide +kernel)) (bc (Yv 0xa459c3942901a0474f6cd64c60b70e8d48527d179089384a7887076c67c9 z1011 (by decide +kernel)) (bc (Yv 0xa459c3942981a0474f6cd64c68b70e8d48527d181089384a8087077467c9 z1011 (by decide +kernel)) (bc (Yv 0xa4a9069479c8a097546106516d27139050c39048d97957d68578986cf30b34c8cd64e z1092 (by decide +kernel)) (bc (Yv 0x901a459839429c46107546926516d330668a3883476097958d98177d68586cb84f78d74c7ce z1153 (by decide +kernel)) (bc (Yv 0xa442c87508d444c98220668e81238aa0328770f89340b94180564d7d1689 z1168 (by decide +kernel)) (bc (Yv 0x9069889c9a0a9476106926d37146517958178588997d66cb78d7ce80f70c z1253 (by decide +kernel)) (bc (Yv 0x906988a0a9479c96106927146516d37958178997d68586cb78d80f70c7ce z1277 (by decide +kernel)) (bc (Yv 0x901a459c3a049421862ca2c82892c76107546d271365130b6cf60d64e64c7958d98578987d6 z1318 (by decide +kernel)) (bc (Yv 0xa01a459c39849422862ca2c82c78908d48528137d17cb84f88d84e84c7157596d7698656 z1318 (by decide +kernel)) (bc (Yv 0x909a4c9caa0b3014443c24034855c854658778d8d084e88f z1324 (by decide +kernel)) (bc (Yv 0xa50a0f94d98e2c42831c120274c70b64968a448407985a06 z1331 (by decide +kernel)) (bc (Yv 0xa509cf94da0e2c42431c12828cc84b7c988a448a47a05406 z1331 (by decide +kernel)) (bc (Yv 0x90b18661549079a9ce2496d855385d98d24869761281ca0f90a85969489e94c9077966917db z1450 (by decide +kernel)) Nz))))))))))))))))))))))))))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma all13:SubRefute gMF 14:=finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 Nz)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125433__k15_aux
namespace PEqualNP.Outside.V_meta_125433__k15_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[3,0]⟩,⟨.or,[10,5]⟩,⟨.or,[3,13]⟩,⟨.or,[9,12]⟩,⟨.or,[4,8]⟩,⟨.or,[6,16]⟩,⟨.or,[13,16]⟩,⟨.and,[14,17]⟩,⟨.and,[18,15]⟩,⟨.not,[18]⟩,⟨.and,[2,11]⟩,⟨.and,[7,21]⟩,⟨.or,[20,22]⟩,⟨.or,[24,19]⟩,⟨.or,[23,25]⟩],26⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size≤15 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 14367465622 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125433__k15_aux
theorem PEqualNP.Outside.V_meta_125433__k15:((∃ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C) ∧
(∀ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C →
  15 ≤ C.size)):=by
  refine ⟨PEqualNP.Outside.V_meta_125433__k15_aux.upper14,?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125433__k15_aux.lower PEqualNP.Outside.V_meta_125433__k15_aux.all13 C hf rb hr
