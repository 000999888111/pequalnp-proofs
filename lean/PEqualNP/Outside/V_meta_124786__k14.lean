import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_124786__k14_aux
def bQ0:Nat:=Nat.lor (Nat.shiftLeft 0x2 80) (0x43149046281244108285)
def bQ1:Nat:=Nat.lor (Nat.shiftLeft 0x1073 80) (0x8144246345341283382)
def bQ2:Nat:=Nat.lor (Nat.shiftLeft 0x1432 80) (0x825012463856043485c7)
def bQ3:Nat:=Nat.lor (Nat.shiftLeft 0x1c32 80) (0x2141244307346285388)
def bQ4:Nat:=Nat.lor (Nat.shiftLeft 0x2033 80) (0x2246345304289388287)
def bQ5:Nat:=Nat.lor (Nat.shiftLeft 0x2432 80) (0x82201185184349388307)
def bQ6:Nat:=Nat.shiftLeft 1 84 - 1
def bQ7:Nat:=Nat.shiftLeft 1 91 - 1
def bQ8:Nat:=Nat.lor (Nat.shiftLeft 0x1033072 80) (0x540930438828648a402)
def bQ9:Nat:=Nat.lor (Nat.shiftLeft 0x2432822 80) (0x1286245204349388307)
def bQ10:Nat:=Nat.lor (Nat.shiftLeft 0x2831812 80) (0x2586484505709607688)
def bQ11:Nat:=Nat.lor (Nat.shiftLeft 0x4033013 80) (0x82586484505889787808)
def bQ12:Nat:=Nat.lor (Nat.shiftLeft 0x5835014 80) (0x82286204185889807788)
def bQ13:Nat:=Nat.lor (Nat.shiftLeft 0x9437c93 80) (0x46901787304982808385)
def bQ14:Nat:=Nat.lor (Nat.shiftLeft 0x9439829 80) (0x1646685604349388307)
def bQ15:Nat:=Nat.lor (Nat.shiftLeft 0x943a029 80) (0x1646705604349408307)
def bQ16:Nat:=Nat.lor (Nat.shiftLeft 0x9479899 80) (0x8644686605341383302)
def bQ17:Nat:=Nat.lor (Nat.shiftLeft 0x9839429 80) (0x16866456048097c8787)
def bQ18:Nat:=Nat.lor (Nat.shiftLeft 0xa038892 80) (0x86901787784982808885)
def bQ19:Nat:=Nat.lor (Nat.shiftLeft 0xa039019 80) (0x82586484505889787808)
def bQ20:Nat:=Nat.shiftLeft 1 96 - 1
def bQ21:Nat:=Nat.shiftLeft 1 99 - 1
def bQ22:Nat:=Nat.shiftLeft 1 100 - 1
def bQ23:Nat:=Nat.lor (Nat.shiftLeft 0x24c20b18a1 80) (0x49104103388347346345)
def bQ24:Nat:=Nat.lor (Nat.shiftLeft 0x1024014043034454483 80) (0x4744a4c940c3cb48d490)
def bQ25:Nat:=Nat.shiftLeft 1 140 - 1
def bQ26:Nat:=Nat.shiftLeft 1 143 - 1
def bQ27:Nat:=Nat.shiftLeft 1 144 - 1
def bQ28:Nat:=Nat.shiftLeft 1 154 - 1
def bQ29:Nat:=Nat.shiftLeft 1 156 - 1
def bQ30:Nat:=Nat.lor (Nat.shiftLeft 0xc304504 160) (Nat.lor (Nat.shiftLeft 0x45524905935112481862 80) (0x8928758d34f58b50e50c))
def bQ31:Nat:=Nat.lor (Nat.shiftLeft 0x14928650700a3c851 160) (Nat.lor (Nat.shiftLeft 0x32d05510545520043816 80) (0x26032ce30b58c60f54d))
def bQ32:Nat:=Nat.shiftLeft 1 200 - 1
def bQ33:Nat:=Nat.shiftLeft 1 209 - 1
def bQ34:Nat:=Nat.shiftLeft 1 216 - 1
def bQ35:Nat:=Nat.shiftLeft 1 221 - 1
def bQ36:Nat:=Nat.shiftLeft 1 224 - 1
def bQ37:Nat:=Nat.shiftLeft 1 225 - 1
def bQ38:Nat:=Nat.lor (Nat.shiftLeft 0x2441c2181285203 240) (Nat.lor (Nat.shiftLeft 0x6d36516107146928587d 160) (Nat.lor (Nat.shiftLeft 0x67958998178893473066 80) (0x4a3887ce70c6cb80f78d)))
def bQ39:Nat:=Nat.shiftLeft 1 308 - 1
def bQ40:Nat:=Nat.shiftLeft 1 315 - 1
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
theorem yT {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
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
def yH (M' w:ℕ):Bool:=decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w:ℕ):yH M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):=by
  unfold yH; simp
theorem liveTrace_proj_submat {M M' Tz:ℕ} (hsub:M' &&& M = M')
    (ht0:Tz &&& M' ≠ 0) (ht1:Tz &&& M' ≠ M') :
    ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
      liveTrace (bopM M) (uopM M) Tz zs s →
      (∀ w ∈ s,inAvailM M' av (w &&& M')) →
      ∃ m,m + (s.filter (fun w => yH M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (Tz &&& M') m av:=by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {Tz} at htr; subst htr
    have hnf:yH M' Tz = false:=by
      cases h:yH M' Tz
      · rfl
      · rcases (isFlatOn_iff M' Tz).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc:({Tz}:Finset ℕ).filter (fun w => yH M' w = true) = ∅:=by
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
      have hcard_s:(s.filter (fun w => yH M' w = true)).card ≤
          (rest.filter (fun w => yH M' w = true)).card +
          (if yH M' a = true then 1 else 0) + (if yH M' b = true then 1 else 0):=by
        rw [hs,Finset.filter_union]
        have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w => yH M' w = true))
          (rest.filter (fun w => yH M' w = true))
        have hpair:(({a,b}:Finset ℕ).filter (fun w => yH M' w = true)).card ≤
            (if yH M' a = true then 1 else 0) + (if yH M' b = true then 1 else 0):=by
          rw [Finset.filter_insert,Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s':((insert z rest).filter (fun w => yH M' w = true)).card =
          (rest.filter (fun w => yH M' w = true)).card + (if yH M' z = true then 1 else 0):=by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat:yH M' a = true → yH M' b = true → yH M' z = true:=by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
      by_cases htriv:yH M' a = true ∨ yH M' b = true ∨ yH M' z = true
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
        cases hfa:yH M' a <;> cases hfb:yH M' b
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:=hboth_flat hfa hfb
          simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa,hfb,hfz⟩:=htriv
        have hfa':yH M' a = false:=Bool.eq_false_iff.mpr hfa
        have hfb':yH M' b = false:=Bool.eq_false_iff.mpr hfb
        have hfz':yH M' z = false:=Bool.eq_false_iff.mpr hfz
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
      have hflat_eq:yH M' z = yH M' a:=by
        rw [hzeq,Bool.eq_iff_iff,isFlatOn_iff,isFlatOn_iff,restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:=congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have:=congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s:(s.filter (fun w => yH M' w = true)).card ≤
          (rest.filter (fun w => yH M' w = true)).card + (if yH M' a = true then 1 else 0):=by
        rw [hs,Finset.filter_union,Finset.filter_singleton]
        have hu:=Finset.card_union_le (if yH M' a = true then {a} else ∅)
          (rest.filter (fun w => yH M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
      have hcard_s':((insert z rest).filter (fun w => yH M' w = true)).card =
          (rest.filter (fun w => yH M' w = true)).card + (if yH M' a = true then 1 else 0):=by
        rw [Finset.filter_insert,hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa:yH M' a = true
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
def isFreshW (yV z:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (memW z ws))
      false (Nat.beq z yV))
    false (Nat.beq z 0)
theorem isFreshW_true {yV z:ℕ} {ws:List W} (h0:z ≠ 0) (h1:z ≠ yV) (hm:z ∉ ws.map W.tt) :
    isFreshW yV z ws = true:=by
  unfold isFreshW; simp only [brec,memW_eq]
  have b0:Nat.beq z 0 = false:=by
    cases h:Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1:Nat.beq z yV = false:=by
    cases h:Nat.beq z yV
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
def reach2W (yV Tz Uz:ℕ) (ws:List W):Bool:=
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
             (st (Nat.xor yV a.tt) fun na =>
              st (Nat.xor yV b.tt) fun nb =>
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
def bOneL (yV mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt:ℕ):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (bOneG mQ Gz d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW yV tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def bOne (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (bOneL yV mQ Gz d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (sa:ℕ) (pre:List W) (rem mid:List W) (pmCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:=fun _ => Bool)
          (Bool.rec (motive:=fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne yV mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne yV mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner yV mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut))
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
def uOneL (yV mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W) (tt:ℕ):Bool:=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (uOneG mQ Gz d maxNext sz next a preCut pre post tt pz0)
        (isFreshW yV tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def uOne (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W):Bool:=
  st (Nat.xor yV a.tt) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (uOneL yV mQ Gz d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)
def uAux (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne yV mQ Gz d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (yV Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (ws:List W):Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW Tz ws)
        (Bool.rec (motive:=fun _ => Bool)
          (orB (bOuter yV mQ Gz true maxNext sz ls pz next ws ws [] 0)
               (uAux yV mQ Gz true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive:=fun _ => Bool) false (bOuter yV mQ Gz false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) mQ))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (yV Tz Uz mQ Gz:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW Tz ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W Tz Uz ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W yV Tz Uz ws)
            (fun k2 _ => stepF yV Tz mQ Gz (Nat.succ (Nat.succ k2)) ih)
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
def kidsBOne (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (r post:List W) (isOr:Bool):List St:=
  let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:=Nat.lor x y
  let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW yV tt ws then [] else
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
def kidsBInner (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    List W → List W → ℕ → List St
  | [],_,_ => []
  | b :: post,mid,pmCut =>
    let sb:=wsep d b
    let r:=rOfW pre mid post
    kidsBOne yV mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne yV mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner yV mQ Gz d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [],_,_ => []
  | a :: rest,pre,preCut =>
    let sa:=wsep d a
    kidsBInner yV mQ Gz d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter yV mQ Gz d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (preCut:ℕ) (r post:List W):List St:=
  let tt:=Nat.xor yV a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:=Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW yV tt ws then [] else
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
def kidsU (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [],_,_ => []
  | a :: post,pre,preCut =>
    kidsUOne yV mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU yV mQ Gz d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (yV mQ Gz:ℕ) (nk:ℕ) (st0:St):List St:=
  let sz:=lenW st0.ws
  let maxNext:=Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) mQ then kidsBOuter yV mQ Gz false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter yV mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU yV mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α:Type} (c:Bool) (l:List α) (f:α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):=by
  cases c <;> simp
theorem bOne_eq (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) :
    bOne yV mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne yV mQ Gz d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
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
        cases isFreshW yV (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            if_bool_any,hd,Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) Gz) Gz
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases isFreshW yV (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            if_bool_any,hd,Bool.and_assoc]
theorem bInner_eq (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    ∀ rem mid pmCut,
      bInner yV mQ Gz d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner yV mQ Gz d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) (bInner yV mQ Gz d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne yV mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne yV mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq,brec,brec,ih,bOne_eq,bOne_eq]
    simp only [kidsBInner,List.any_append]
    cases (kidsBOne yV mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne yV mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      bOuter yV mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter yV mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:=fun _ => Bool)
        (bOuter yV mQ Gz d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner yV mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq,brec,ih,bInner_eq]
    simp only [kidsBOuter,List.any_append]
    cases (kidsBInner yV mQ Gz d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (preCut:ℕ) (pre post:List W) :
    uOne yV mQ Gz d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne yV mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool),(if b1 = true then c else false) = (b1 && c):=by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor yV a.tt)
  · simp
  · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) Gz) Gz
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases isFreshW yV (Nat.xor yV a.tt) ws
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,if_bool_any,hd,Bool.and_assoc]
theorem uAux_eq (yV mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      uAux yV mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsU yV mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _ => Bool)
      (uAux yV mQ Gz d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne yV mQ Gz d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec,ih,uOne_eq]
    simp only [kidsU,List.any_append]
    cases (kidsUOne yV mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (yV Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (st0:St) :
    stepF yV Tz mQ Gz nk next st0.ls st0.pz st0.ws =
      (isGoalW Tz st0.ws || (kidsL yV mQ Gz nk st0).any (fun s => next s.ls s.pz s.ws)):=by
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
    bitLane w.c Lz.length (fun l => yH (Lz.getD l (0,0)).1 w.tt = true):=by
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
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => yH (Lz.getD l (0,0)).1 t = true)).card:=by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd':=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest,WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht:=ih hnd'.2 hwf_r
    have ⟨hc1,hcP⟩:=(WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
    have hnm:w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => yH (Lz.getD l (0,0)).1 t = true):=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf:yH (Lz.getD l (0,0)).1 w.tt = true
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
lemma mem_kidsBInner_app {yV mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List W} {a b:W} :
    ∀ (l1 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      (c ∈ kidsBOne yV mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne yV mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner yV mQ Gz d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:=by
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
lemma mem_kidsBOuter_app {yV mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a b:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (l1 post:List W) (c:St),
      (c ∈ kidsBOne yV mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne yV mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter yV mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:=by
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
lemma mem_kidsU_app {yV mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      c ∈ kidsUOne yV mQ Gz d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU yV mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut:=by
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
def gTF:ℕ:=5719942453
lemma hCELL_def:gMF = 2 ^ NM - 1:=by decide +kernel
lemma testBit_CELL (r:ℕ):gMF.testBit r = decide (r < NM):=by
  rw [hCELL_def,Nat.testBit_two_pow_sub_one]
def allCells:List (Fin 6 × Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p:Fin 6 × Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def X_FULL:List (List Bool):=allCells.map oneRow
def INP_ALL:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def yW (M:ℕ):Finset ℕ:=(INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k:ℕ):Prop:=¬ build (bopM M) (uopM M) (gTF &&& M) k (yW M)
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
lemma hGOAL_eq:enc (allCells.map (fun p => (5719805365:ℕ).testBit (6 * p.1.val + p.2.val))) = gTF:=by decide +kernel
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
def yB (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (gTF &&& M) k (avMA M A)
def maskList:List ℕ → ℕ → List ℕ
  | [],_ => []
  | x :: xs,am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am:ℕ):List ℕ:=maskList INP_ALL am
theorem subRefute_of_all {M k:ℕ} (h:yB M INP_ALL k):SubRefute M k:=h
theorem avMA_mono {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):avMA M A ⊆ avMA M A':=by
  intro x hx
  simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
  obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
  exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem subRefuteFrom_mono' {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
    (h':yB M A' k):yB M A k:=
  fun hb => h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k:ℕ} {A A':List ℕ} (h:A.all (fun a => A'.contains a) = true)
    (h':yB M A' k):yB M A k:=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def RootFree (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req,r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K:ℕ} {A:List ℕ} (h:RootFree M A K []) :
    yB M A K:=by
  intro hb
  obtain ⟨zs,hle,S,hS,hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def reqIn (M:ℕ) (req:List ℕ) (l:List W):Bool:=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def yA (M Tz:ℕ) (Lz:List (ℕ × ℕ)) (A:List ℕ):List W:=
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
theorem yJ (xs:List (ℕ × ℕ)) {M M' k:ℕ} {A A':List ℕ}
    (hM:permGateWord xs M = M')
    (hT:permGateWord xs (gTF &&& M) = gTF &&& M')
    (hA:(avMA M A).image (permGateWord xs) = avMA M' A')
    (h:yB M' A' k):yB M A k:=by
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
    (yA M Tz Lz A).map W.tt =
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
    (hw:w ∈ yA M Tz Lz A) :
    ∃ x ∈ A,w = mkW (mkPairs M Tz (List.range NM)) Lz (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false:=by
  simp only [yA,List.mem_map] at hw
  obtain ⟨y,hy,rfl⟩:=hw
  have h:=(dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
  exact ⟨x,hx,rfl,h0,h1⟩
theorem checkNodeA_mk {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeS M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeA M Tz Uz mQ Gz Iz K Lz (yA M Tz Lz A) A = true:=by
  rw [checkNodeA_eqS,h,Bool.true_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x,_,rfl,h0,h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq,land_eq,Nat.and_assoc,Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((yA M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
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
    ∀ x ∈ a :: l,P x:=yT ha hl
theorem rootFree_of_subRefuteFrom {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:yB M A K) :
    RootFree M A K req:=by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

def unpackSwF:ℕ → ℕ → List (ℕ × ℕ)
  | 0,_ => []
  | n + 1,h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64,Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)
abbrev unpackSw (h:ℕ):List (ℕ × ℕ):=unpackSwF 96 h

def chkTr (xs:List (ℕ × ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land gTF M)) (Nat.land gTF M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')
theorem transportP (xs:List (ℕ × ℕ)) {M M' k:ℕ} {A A':List ℕ}
    (h:chkTr xs M M' A A' = true) (hs:yB M' A' k):yB M A k:=by
  unfold chkTr at h
  simp only [Bool.and_eq_true,Nat.beq_eq,land_eq,decide_eq_true_eq] at h
  exact yJ xs h.1.1 h.1.2 h.2 hs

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
theorem killP {Ms Ks K m:ℕ} (h:chkKill Ms Ks K (inpA m) = true) (hL:yB Ms (inpA m) Ks) :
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
      (S.filter (fun w => yH Ms w = true)).card:=by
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
    (hL:∀ p ∈ Lz,yB p.1 A (p.2 - 1))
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
      (((yA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0,Nat.sub 0 (sumC l),l⟩:St))).all
      (fun (s:St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& gMF)))) = true)
    (every:∀ m ∈ masks,RootFree gMF (inpA m) K (inpA m)):yB gMF INP_ALL K:=by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS,hc⟩:=hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req:=[]) (checkNodeA_mk (A:=INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl':=List.mem_filter.mp hl
  have hok:okRoot m60F 0 0 K l = true:=((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub:=List.mem_sublists.mp hl'.1
  have hmem:(⟨0,Nat.sub 0 (sumC l),l⟩:St) ∈
      (((yA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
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
abbrev bank (m a k:Nat):=yB m (inpA a) k
abbrev root (a:Nat):=RootFree gMF (inpA a) 13 (inpA a)
def cases935:List Nat:=[2015,2029,2031,2039,2043,2045,2046,2047,3039,3053,3055,3063,3067,3069,3070,3071,3551,3565,3567,3575,3579,3581,3582,3583,3807,3821,3823,3831,3835,3837,3838,3839,3935,3949,3951,3959,3963,3965,3966,3967,3999,4013,4015,4023,4027,4029,4030,4031,4063,4077,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute gMF 13:=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
def rot1:List (Nat × Nat):=[(6,24),(7,25),(8,26),(9,27),(10,28),(11,29)]
theorem refute_core (main_refute:SubRefute gMF 13) (C:Circuit) (hF:∀ g ∈ C.gates,okGateN g) (hs:C.size ≤ 13)
    (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6) => (5719805365:ℕ).testBit (6 * u.val + v.val)) C):False:=by
  have hinv:∀ i,inAvailM gMF (yW gMF) (beh X_FULL i):=by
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
  have hb:=build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (yW gMF) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:SubRefute gMF 13) (C:Circuit) (hf:FanInTwo C)
    (_:NestedCover.ReadsBack 12 C)
    (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
      (5719805365:ℕ).testBit (6 * u.val + v.val)) C):14 ≤ C.size:=by
  by_contra h
  exact PEqualNP.Outside.V_meta_124786__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_124786__k14_aux
namespace PEqualNP.Outside.V_meta_124786__k14_aux
def duplicate (x:Nat):Nat:= (x &&& 68719472703) ||| ((x >>> 18) &&& 4032)
lemma dupbit (x i:Nat): (duplicate x).testBit i =
    if Nat.testBit 4032 i then x.testBit (18+i) else x.testBit i && Nat.testBit 68719472703 i:=by
  have hh:4032 &&& 68719472703=0:=by decide +kernel
  have t:=congrArg (fun y:Nat=>y.testBit i) hh
  simp only [Nat.testBit_land] at t
  unfold duplicate
  simp only [Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftRight]
  cases h:Nat.testBit 4032 i <;> cases h': Nat.testBit 68719472703 i <;> simp_all [Nat.add_comm]
lemma dupA (x y:Nat):duplicate (x &&& y)=duplicate x &&& duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_land]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupO (x y:Nat):duplicate (x ||| y)=duplicate x ||| duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_lor]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupX (x y:Nat):duplicate (x ^^^ y)=duplicate x ^^^ duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_xor]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupF:duplicate gMF=gMF:=by decide +kernel
lemma dupT:duplicate (gTF &&& gMF)=gTF &&& gMF:=by decide +kernel
lemma dupSub (x:Nat):duplicate x &&& gMF=duplicate x:=by
 unfold duplicate
 rw [restrict_or,Nat.and_assoc,Nat.and_assoc]
 rw [show 68719472703 &&& gMF=68719472703 by decide +kernel,show 4032 &&& gMF=4032 by decide +kernel]
abbrev Bd:=build (bopM gMF) (uopM gMF) (gTF &&& gMF)
lemma dupBuild (k:Nat):∀ (av av':Finset Nat),Bd k av →
 (∀x∈av,inAvailM gMF av' (duplicate x)) → Bd k av':=by
 induction k with
 | zero =>
   intro av av' h inv
   have hh:=inv _ h
   rw [dupT] at hh
   rcases hh with hh|hh|hh
   · exact absurd hh (by decide +kernel)
   · exact absurd hh (by decide +kernel)
   · exact hh
 | succ k ih =>
   intro av av' h inv
   have cont (z:Nat) (hv:Bd k (insert z av))
       (step: inAvailM gMF av' (duplicate z) ∨
       (∃ a∈av',∃ b∈av',a≠b ∧ duplicate z∈bopM gMF a b) ∨
       (∃ a∈av',duplicate z∈uopM gMF a)):Bd (k+1) av':=by
     have more:Bd k (insert (duplicate z) av'):=by
       apply ih _ _ hv
       intro x hx
       rcases Finset.mem_insert.mp hx with rfl|he
       · exact Or.inr (Or.inr (by simp))
       · rcases inv x he with g|g|g
         · exact Or.inl g
         · exact Or.inr (Or.inl g)
         · exact Or.inr (Or.inr (Finset.mem_insert_of_mem g))
     rcases step with g|⟨a,ha,b,hb,ne,hm⟩|⟨a,ha,hm⟩
     · left;apply ih _ _ hv
       intro x hx
       rcases Finset.mem_insert.mp hx with rfl|he
       · exact g
       · exact inv x he
     · exact Or.inr (Or.inl ⟨a,ha,b,hb,ne,_,hm,more⟩)
     · exact Or.inr (Or.inr ⟨a,ha,_,hm,more⟩)
   rcases h with h|⟨a,ha,b,hb,_,z,hz,h⟩|⟨a,ha,z,hz,h⟩
   · exact Or.inl (ih _ _ h inv)
   · apply cont z h
     by_cases h0:duplicate z=0
     · exact Or.inl (Or.inl h0)
     by_cases h1:duplicate z=gMF
     · exact Or.inl (Or.inr (Or.inl h1))
     have hm:duplicate z∈bopM gMF (duplicate a) (duplicate b):=by
       simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
       refine ⟨?_,h0,h1⟩
       rcases hz.1 with eq|eq
       · left;rw [eq,dupA]
       · right;rw [eq,dupO]
     have hv:=restrict_step_bop (M':=gMF) av' (by rw [dupSub];exact inv a ha)
       (by rw [dupSub];exact inv b hb) hm
     rw [dupSub] at hv
     exact hv.imp_right Or.inl
   · apply cont z h
     by_cases h0:duplicate z=0
     · exact Or.inl (Or.inl h0)
     by_cases h1:duplicate z=gMF
     · exact Or.inl (Or.inr (Or.inl h1))
     have hm:duplicate z∈uopM gMF (duplicate a):=by
       simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz ⊢
       exact ⟨by rw [hz.1,dupX,dupF],h0,h1⟩
     have hv:=restrict_step_uop (Nat.and_self gMF) av' (by rw [dupSub];exact inv a ha) hm
     rw [dupSub] at hv
     exact hv.imp_right Or.inr
lemma dupB (h:bank gMF 4077 13):bank gMF 4079 13:=by
  intro hb
  apply h (dupBuild _ _ _ hb ?_)
  have e:(avMA gMF (inpA 4079)).image duplicate ⊆ insert 0 (avMA gMF (inpA 4077)):=by decide +kernel
  intro x hx
  rcases Finset.mem_insert.mp (e (Finset.mem_image.mpr ⟨x,hx,rfl⟩)) with z|hm
  · exact Or.inl z
  · exact Or.inr (Or.inr hm)
theorem coverDup {K:ℕ} {masks:List ℕ}
    (hcov:(checkNodeS gMF gTF (Nat.xor gMF gTF) m60F 0 0 K [] &&
      (((yA gMF gTF [] (inpA 4077)).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0,Nat.sub 0 (sumC l),l⟩:St))).all
      (fun (s:St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& gMF)))) = true)
    (every:∀ m ∈ masks,RootFree gMF (inpA m) K (inpA m)):yB gMF (inpA 4077) K:=by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS,hc⟩:=hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req:=[]) (checkNodeA_mk (A:=(inpA 4077)) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl':=List.mem_filter.mp hl
  have hok:okRoot m60F 0 0 K l = true:=((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub:=List.mem_sublists.mp hl'.1
  have hmem:(⟨0,Nat.sub 0 (sumC l),l⟩:St) ∈
      (((yA gMF gTF [] (inpA 4077)).sublists.filter (okRoot m60F 0 0 K)).map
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
end PEqualNP.Outside.V_meta_124786__k14_aux
namespace PEqualNP.Outside.V_meta_124786__k14_aux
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
def Y (j:Nat):Nat:=5719942453+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& gMF=gTF) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=5719942453 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d,y%(68719476736*2^d)=5719942453+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def G (Q:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def rFV (Q:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req,r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem subRefuteFrom_of_rootFreeV {M K:ℕ} {A:List ℕ} (h:rFV Q M A K []) :
    G Q M A K:=by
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
    (hL:∀ p ∈ Lz,G Q p.1 A (p.2 - 1))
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
    (hL:∀ p ∈ Lz,G Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    G Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeV (req:=[]) hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
def yP (Q:Nat) (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)):Bool:=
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
      (yP Q M Tz Uz mQ Gz Iz K Lz &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M Tz (List.range NM)) Lz) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem checkNodeA_mkV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:yP Q M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeAV Q M Tz Uz mQ Gz Iz K Lz (yA M Tz Lz A) A = true:=by
  rw [checkNodeA_eqSV,h,Bool.true_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x,_,rfl,h0,h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq,land_eq,Nat.and_assoc,Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((yA M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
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
    (hchk:yP Q M Tz Uz mQ Gz Iz K Lz = true)
    (hL:∀ p ∈ Lz,G Q p.1 A (p.2 - 1))
    (hRoots:(((yA M Tz Lz A).sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    G Q M A K:=
  prove_submatAV (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124786__k14_aux
namespace PEqualNP.Outside.V_meta_124786__k14_aux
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
 decide (13≤k+(U.toFinset.filter (fun w=>yH m w=true)).card)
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
end PEqualNP.Outside.V_meta_124786__k14_aux
namespace PEqualNP.Outside.V_meta_124786__k14_aux
abbrev Entry:=Nat × Nat × List Nat
def validB (M T:Nat) (b:Entry):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ G T b.1 b.2.2 b.2.1
def verifyB (M T:Nat) (b:Entry):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(mkPairs m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && yP T m t (m ^^^ t) q 0 0 k [] &&
 (((yA m t [] b.2.2).sublists.filter (okRoot q 0 0 k)).map
   (fun l => (⟨0,Nat.sub 0 (sumC l),l⟩:St))).all (fun (s:St)=> !noptF m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:Entry} (h:verifyB M T b=true):validB M T b:=by
 simp only [verifyB,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,ePV hk Nz hv⟩
def evB (b:Entry) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (yH b.1)).length)) &&
 words.all (fun x=>yH b.1 x || b.2.2.contains (x &&& b.1))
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
  have eq: (xs.filter (yH b.1)).toFinset=xs.toFinset.filter (fun w=>yH b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (yH b.1))
  change (xs.filter (yH b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=liveTrace_proj_submat hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (build_mono hv (by omega))
inductive TreeB where
| B:Entry → TreeB
| F:Nat → TreeB → TreeB → TreeB
def yM (M T:Nat):TreeB → Bool
| .B b => verifyB M T b
| .F _ l r => yM M T l && yM M T r
def yZ (x:Nat):TreeB → Entry
| .B b => b
| .F n l r => if x < Nat.shiftLeft 1 n then yZ x l else yZ x r
lemma goodPick {M T} (t:TreeB) (x:Nat) (h:yM M T t=true):validB M T (yZ x t):=by
 induction t with
 | B b=>exact verifiedB h
 | F a l r il ir =>
  simp only [yM,Bool.and_eq_true] at h
  simp only [yZ];split
  · exact il h.1
  · exact ir h.2
def listB:TreeB → List Entry
 | .B x => [x]
 | .F _ a b => listB a ++ listB b
def packB (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def yN (f:Nat → List W → Bool) (yV Tz Uz mQ Gz:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW Tz ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W Tz Uz ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W yV Tz Uz ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (stepF yV Tz mQ Gz (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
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
      yN f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x,rfl,hx⟩:=singleton_list_map hnd hpor
    simp [yN,isGoalW_eq,hx]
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
          (yN f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (livePor_to_trace hpor) hle]
        dsimp only
        have hst:=stepF_eq M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (yN f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ⟨ls,pz,ws⟩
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
    (hL:∀ p ∈ Lz,G Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !yN f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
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
  change !yN f M Tz Uz mQ Gz K 0 (Iz - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz,G Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !yN f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    G Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeVX (req:=[]) safe hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
theorem ePX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:yP Q M Tz Uz mQ Gz Iz K Lz = true)
    (hL:∀ p ∈ Lz,G Q p.1 A (p.2 - 1))
    (hRoots:(((yA M Tz Lz A).sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0,Nat.sub Iz (sumC l),l⟩:St))).all
      (fun (s:St) => !yN f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    G Q M A K:=
  prove_submatAVX safe (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124786__k14_aux
namespace PEqualNP.Outside.V_meta_124786__k14_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (13≤b.2.2+(U.toFinset.filter (fun w=>yH b.1 w=true)).card)
abbrev J0:List Nat:=[32505887,32537600,1015808,1040187392,34636833,69273666,277094664,554189328]
abbrev J1:List Nat:=[61455,65280,983040,69905,279620,559240]
abbrev J2:List Nat:=[56,448,73,146]
abbrev J3:List Nat:=[56,448,3584,585,1170,2340]
abbrev J4:List Nat:=[65600,196608]
abbrev J5:List Nat:=[56,448,73,146,292]
abbrev J6:List Nat:=[983055,986880,61440,15728640,1118481,2236962,8947848]
abbrev J7:List Nat:=[3591,4032,585,2340]
abbrev J8:List Nat:=[983055,986880,61440,69905,139810,559240]
abbrev J9:List Nat:=[229376,229600,33587232,67174464]
abbrev J10:List Nat:=[12,48,21]
abbrev J11:List Nat:=[8194,24576]
abbrev J12:List Nat:=[8704,24576]
abbrev J13:List Nat:=[28679,29120,3584,4681,18724]
abbrev J14:List Nat:=[983040,67174464,268697856,1007157760]
abbrev J15:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev J16:List Nat:=[31,31744,1015808,33825,67650,135300,270600]
abbrev J17:List Nat:=[131200,163840]
abbrev J18:List Nat:=[61455,61680,3840,4369,8738,34952]
abbrev J19:List Nat:=[56,448,3584,585,1170]
abbrev J20:List Nat:=[240,3840,61440,4369,8738,17476]
abbrev J21:List Nat:=[240,3840,273,546,1092]
abbrev J22:List Nat:=[15,3840,273,546,2184]
abbrev J23:List Nat:=[3591,4032,28672,4681,18724]
abbrev J24:List Nat:=[1056964671,1057222656,16515072,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
abbrev J25:List Nat:=[6,65602,196614]
abbrev J26:List Nat:=[32800,98400,229376]
abbrev J27:List Nat:=[7,56,3584,585,1170]
abbrev J28:List Nat:=[240,3840,61440,4369,17476,34952]
abbrev J29:List Nat:=[7,448,3584,585,1170]
abbrev J30:List Nat:=[240,3840,61440,4369,8738,17476,34952]
abbrev J31:List Nat:=[131200,163840,164000]
abbrev J32:List Nat:=[3591,4032,1170,2340]
abbrev J33:List Nat:=[195,240,768,341,682]
abbrev J34:List Nat:=[16794128,25165848,25190400]
abbrev J35:List Nat:=[17825809,17843200,553665040,570425344]
abbrev J36:List Nat:=[3072,8224,40960,43136]
abbrev J37:List Nat:=[12288,139810,196611,197376]
abbrev J38:List Nat:=[131072,131078,139266]
abbrev J39:List Nat:=[455,504,3584,585,2340]
abbrev J40:List Nat:=[455,504,28672,4681,18724]
abbrev J41:List Nat:=[3855,4080,983040,69905,279620,559240]
abbrev J42:List Nat:=[240,3840,61440,983040,69905,139810,279620,559240]
abbrev J43:List Nat:=[31,31744,1015808,33825,67650,135300,541200]
abbrev J44:List Nat:=[31,31744,1015808,32505856,2164802,4329604,8659208,17318416]
abbrev J45:List Nat:=[983055,986880,61440,69905,279620,559240]
abbrev J46:List Nat:=[61455,65280,983040,69905,139810,559240]
abbrev J47:List Nat:=[17825809,17843200,34604065,570425344]
abbrev J48:List Nat:=[33554464,67174464,234881120,268763136,503316480]
abbrev J49:List Nat:=[1015839,1047552,32505856,1082401,2164802,8659208,17318416]
abbrev J50:List Nat:=[3407872,3408704,1074004032,4296016128]
abbrev J51:List Nat:=[1074004032,4296016128,13958644544,17187472384,31138512896]
abbrev J52:List Nat:=[4296016128,12884902656,17187472384,31138512896]
abbrev J53:List Nat:=[77824,17187013632,18260759616,20401094656]
abbrev N0:Nat:=68719476735
abbrev N1:Nat:=1048575
abbrev N2:Nat:=6307145013
abbrev N3:Nat:=1073741823
abbrev N4:Nat:=545392672
abbrev N5:Nat:=4296016128
abbrev N6:Nat:=68174084
abbrev N7:Nat:=16794128
abbrev N8:Nat:=33554431
abbrev N9:Nat:=34359738367
abbrev N10:Nat:=134146395
abbrev N11:Nat:=61203283968
abbrev N12:Nat:=31138512896
abbrev N13:Nat:=67174464
abbrev N14:Nat:=503808480
abbrev N15:Nat:=1074004033
abbrev N16:Nat:=784001966
abbrev N17:Nat:=34905131040
abbrev N18:Nat:=1041204223
abbrev N19:Nat:=31146116928
abbrev N20:Nat:=1090523201
abbrev N21:Nat:=1090785345
abbrev N22:Nat:=1073741889
abbrev N23:Nat:=2233928386592
abbrev N24:Nat:=bQ21
abbrev N25:Nat:=1003517885
abbrev N26:Nat:=bQ20
abbrev N27:Nat:=34896742432
abbrev N28:Nat:=17179935744
abbrev N29:Nat:=4257402576765
abbrev N30:Nat:=17184064512
abbrev N31:Nat:=31146116957
abbrev N32:Nat:=4296016132
abbrev N33:Nat:=69810262081
abbrev N34:Nat:=279241048324
abbrev N35:Nat:=4363141380
abbrev N36:Nat:=9223372036854775807
abbrev N37:Nat:=1152921504606846975
abbrev N38:Nat:=39738298368
abbrev N39:Nat:=1074004032
abbrev N40:Nat:=4294967295
abbrev N41:Nat:=34359740448
abbrev N42:Nat:=139620524162
abbrev N43:Nat:=1116964193296
abbrev N44:Nat:=18446744073709551615
abbrev N45:Nat:=72057594037927935
abbrev N46:Nat:=142971416741920
abbrev N47:Nat:=1073745984
abbrev N48:Nat:=61203287673
abbrev N49:Nat:=67645734912
abbrev N50:Nat:=17452565520
abbrev N51:Nat:=18253611008
abbrev N52:Nat:=52613349376
abbrev N53:Nat:=558482096648
abbrev N54:Nat:=549772328960
abbrev N55:Nat:=21480080640
abbrev N56:Nat:=17179870224
abbrev N57:Nat:=bQ27
abbrev N58:Nat:=bQ22
abbrev N59:Nat:=1100568592384
abbrev N60:Nat:=bQ7
abbrev N61:Nat:=bQ26
abbrev N62:Nat:=bQ32
abbrev N63:Nat:=bQ39
abbrev N64:Nat:=bQ35
abbrev N65:Nat:=bQ34
abbrev N66:Nat:=bQ33
abbrev N67:Nat:=bQ28
abbrev N68:Nat:=bQ36
abbrev N69:Nat:=bQ25
def cvC (d:Nat) (U:List Nat) (L:List CellC):Bool:=
 L.all (chkC d U) && (List.range (2^d)).all (fun j=>L.any (fun b=>Y j &&& b.1 == b.2.1))
lemma yI {d:Nat} {U:List Nat} {L:List CellC}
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
lemma H (i:Nat) {M T M' T' k} {A A'} (h:V M' T' A' k) (e:vt i M M' T T' A A'=true:=by decide +kernel):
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
 k≤((ws.map W.tt).filter (yH m)).length ∧
 (ws.map W.tt).all (fun x=>yH m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (allowedB x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [st_eq,land_eq] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=yH m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [orB_eq,yH]
   rw [hh,allowedBeq] at h
   cases hf:yH m w.tt with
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
   (let b:=yZ x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma yK {M T} {t:TreeB} (key:Nat → List W → Nat) (h:yM M T t=true):
 Safe M T (speedB t key):=by
 intro k ws zs nd tr hl
 unfold speedB
 rw [st_eq]
 cases Nat.beq (key k ws) 0
 · let b:=yZ (key k ws) t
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
def yL (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packB (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
abbrev us2047:List Nat:=[63,4032,258048,16515072,1056964608,N49,N33,N42,N34,N53,N43]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z0:G 9 15 [12,5] 3:=ePV (Tz:=9) (Uz:=6) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z3:G 99 511 J2 6:=ePV (Tz:=99) (Uz:=412) (mQ:=N1) (Gz:=2080) (Iz:=2210) (Lz:=[(45,4),(54,4)]) (by decide +kernel) (bc (H 0x82144143 z0) (bc (H 0x82081144103 z0) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z6:G 6 15 [12,5] 3:=ePV (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z8:G 18 63 J10 4:=ePV (Tz:=18) (Uz:=45) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(51,4)]) (by decide +kernel) (bc (H 0x144103 z6) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z11:G 22 63 J10 4:=ePV (Tz:=22) (Uz:=41) (mQ:=511) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc (H 0x0 z6) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z15:G 212 511 J2 6:=ePV (Tz:=212) (Uz:=299) (mQ:=N1) (Gz:=8521760) (Iz:=8788065) (Lz:=[(365,5),(438,5),(63,5),(455,5)]) (by decide +kernel) (bc (H 0x82144206203185 z8) (bc (H 0x821442060811031c5 z11) (bc (H 0x82004086081 z8) (bc (H 0x820040862011831c5 z11) Nz)))) (by decide +kernel)
lemma z18:V 325 68 J2 3:=H 0x82204183 z6
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z19:G 27 63 J10 4:=ePV (Tz:=27) (Uz:=36) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z20:V 438 166 J2 4:=H 0x822062040811c51c3 z19
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z22:G 238 511 J2 6:=ePV (Tz:=238) (Uz:=273) (mQ:=262143) (Gz:=133152) (Iz:=137314) (Lz:=[(325,4),(438,5),(63,5)]) (by decide +kernel) (bc z18 (bc z20 (bc (H 0x82006084085 z19) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z27:G 401 511 J2 6:=ePV (Tz:=401) (Uz:=110) (mQ:=N1) (Gz:=32) (Iz:=34) (Lz:=[(325,4)]) (by decide +kernel) (bc (H 0x82204183 z0) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z31:G 7 63 J10 3:=ePV (Tz:=7) (Uz:=56) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z35:G 927 4095 J19 7:=ePV (Tz:=927) (Uz:=3168) (mQ:=N40) (Gz:=133152) (Iz:=141475) (Lz:=[(3126,4),(365,5),(2885,5)]) (by decide +kernel) (bc (H 0x822c62c4081285283 z31) (bc (H 0x82204205183 z19) (bc (H 0x822c6204245183 z19) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z37:G 44 511 [7,56,73,146] 4:=ePV (Tz:=44) (Uz:=467) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z39:G 53 511 [7,56,73,146] 4:=ePV (Tz:=53) (Uz:=458) (mQ:=N1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z41:G 565 4095 J27 6:=ePV (Tz:=565) (Uz:=3530) (mQ:=N9) (Gz:=32) (Iz:=33) (Lz:=[(511,5)]) (by decide +kernel) (bc (H 0x0 z39) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z46:G 169 4095 [15,240,273,546,1092] 6:=ePV (Tz:=169) (Uz:=3926) (mQ:=N40) (Gz:=133152) (Iz:=137313) (Lz:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc (H 0x2c91c60c32c7104248245 z39) (bc (H 0x2c91c30c62881822852c7281284 z37) (bc (H 0x2c90c31c62880c21852470c1284 z37) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z49:G 549 4095 J27 6:=ePV (Tz:=549) (Uz:=3546) (mQ:=N40) (Gz:=32) (Iz:=33) (Lz:=[(511,5)]) (by decide +kernel) (bc (H 0x1431020c1 z37) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z51:G 4265 65535 [15,240,61440,4369,8738,17476] 8:=ePV (Tz:=4265) (Uz:=61270) (mQ:=36028797018963967) (Gz:=8521760) (Iz:=8788067) (Lz:=[(3822,5),(48059,7),(4095,7),(56797,7)]) (by decide +kernel) (bc (H 0x2c90c31c62880c21852470c1284 z37) (bc (H 0x2c93cc0c31c624834b2453c730a304 z41) (bc (H 0x0 z46) (bc (H 0x2c93cc1c60c328838b1850c23c730a3c4 z49) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z54:G 57 63 J10 4:=ePV (Tz:=57) (Uz:=6) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc (H 0x0 z0) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z59:G 15847 65535 J20 8:=ePV (Tz:=15847) (Uz:=49688) (mQ:=36028797018963967) (Gz:=8521760) (Iz:=9320675) (Lz:=[(2457,5),(2730,5),(187,5),(2827,5)]) (by decide +kernel) (bc (H 0xc21c42c6103205 z54) (bc (H 0xc22c41c62c12431c5 z54) (bc (H 0xc20040061c11031c5 z54) (bc (H 0xc20062c1243205 z54) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol2047:root 2047:=extension 2047 6 us2047 (fun w:Nat=>if w=N21 then N33 else if w=2181570690 then N42 else if w=N35 then N34 else if w=8726282760 then N53 else if w=N50 then N43 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(2817498714153,549755944993,6),(2582969843712,2204459073536,6),(3574298836992,2474249289728,6),(2582349238272,2273111588864,6),(2542620793152,68719624448,6),(2442762649635,138512695329,6),(3367254563904,68719674368,6),(3629260999936,3577720341760,7),(3001108574251,1073881121,8),(3699054694400,1448490778624,8)]) (by decide +kernel) (bc (H 0xa434421419c63c59093089c7 z3) (bc (H 0xa439019827466046858c9787808 z15) (bc (H 0xa43a019825c6584505749707688 z22) (bc (H 0xa439819024463843058c9807788 z22) (bc (H 0xa439829012c6205184449388307 z27) (bc (H 0xa439029418c67857c48c9948907 z27) (bc (H 0xa43a029012c6285184449408307 z27) (bc (H 0xa438cc8c65c9a0288b88558898180a5c4507 z35) (bc (H 0xa4c8d01444489cb84f1438c794a7ce7c690978d785 z51) (bc (H 0xa44a039019828d088f78d80e4484077858865cc58b48950a z59) Nz)))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072,1056964608,N49,N33,N42,N34,N53,N23]
lemma z67:V 390 132 J2 3:=H 0x820812041c3 z6
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z68:G 244 511 J2 6:=ePV (Tz:=244) (Uz:=267) (mQ:=N1) (Gz:=2080) (Iz:=2210) (Lz:=[(325,4),(390,4)]) (by decide +kernel) (bc z18 (bc z67 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z74:G 919 4095 [56,448,3584,585,2340] 7:=ePV (Tz:=919) (Uz:=3176) (mQ:=N9) (Gz:=2080) (Iz:=2210) (Lz:=[(1563,5),(1731,5)]) (by decide +kernel) (bc (H 0x286104245243 z19) (bc (H 0x2861c4245183 z19) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z77:G 115 511 [56,448,73,292] 6:=ePV (Tz:=115) (Uz:=396) (mQ:=N1) (Gz:=32) (Iz:=33) (Lz:=[(219,5)]) (by decide +kernel) (bc (H 0x1c6104185183 z19) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z80:G 25 63 J10 3:=ePV (Tz:=25) (Uz:=38) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z82:G 234 511 J2 5:=ePV (Tz:=234) (Uz:=277) (mQ:=N1) (Gz:=32) (Iz:=33) (Lz:=[(438,4)]) (by decide +kernel) (bc (H 0x822062040811c51c3 z80) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z84:G 1906 4095 J19 7:=ePV (Tz:=1906) (Uz:=2189) (mQ:=N9) (Gz:=2080) (Iz:=2146) (Lz:=[(438,5),(4039,6)]) (by decide +kernel) (bc (H 0x822040811c3 z54) (bc (H 0x2061841c52c9247288 z82) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z86:G 1904 4095 J19 7:=ePV (Tz:=1904) (Uz:=2191) (mQ:=N0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3071:root 3071:=extension 3071 6 us3071 (fun w:Nat=>if w=N21 then N33 else if w=2181570690 then N42 else if w=N35 then N34 else if w=8726282760 then N53 else if w=N17 then N23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(3367254563904,68719674368,6),(1465663094784,1379762700288,6),(3420689793024,2269084909568,6),(1465657591104,1104880338176,6),(3419867913280,3368328299520,7),(3419867910144,1169305042944,6),(1465663180800,280251154432,7),(1465663180800,5373247488,7)]) (by decide +kernel) (bc (H 0xa03282401906185304a492c8447 z3) (bc (H bQ19 z22) (bc (H 0xa03a429017067456048898c8787 z3) (bc (H bQ18 z68) (bc (H 0xa0288b885408a438cc8c644990178a184307 z74) (bc (H 0xa02a439018888c9787405446304 z77) (bc (H 0xa0388c40658990178a30448798280b385508 z84) (bc (H 0xa0388c40658990178a30448798280b385508 z86) Nz)))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072,1056964608,N49,N33,N42,N34,N43,N23]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z98:G 106 511 [7,56,73,146] 5:=ePV (Tz:=106) (Uz:=405) (mQ:=N1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z101:G 171 4095 [7,56,448,585,1170] 6:=ePV (Tz:=171) (Uz:=3924) (mQ:=N9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z103:G 9 15 [3,5,10] 3:=ePV (Tz:=9) (Uz:=6) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z107:G 165 511 [7,56,73,146,292] 6:=ePV (Tz:=165) (Uz:=346) (mQ:=N1) (Gz:=133152) (Iz:=141474) (Lz:=[(195,4),(390,4),(432,4)]) (by decide +kernel) (bc (H 0x1831c4 z103) (bc (H 0x2031c4201 z103) (bc (H 0x2031c4141102 z103) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z109:G 9397 65535 [15,240,3840,4369,8738,17476] 8:=ePV (Tz:=9397) (Uz:=56138) (mQ:=N36) (Gz:=8521760) (Iz:=8788130) (Lz:=[(57582,6),(61152,6),(56797,7),(30471,7)]) (by decide +kernel) (bc (H 0x3c93883470c30c20c1386345384 z98) (bc (H 0x3c93883472c3282241386345384 z98) (bc (H 0x3cc3c90c31c630a3c710438b3881023c5 z101) (bc (H 0x307389348384286245 z107) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z119:G 15064 65535 [240,3840,61440,4369,8738,34952] 8:=ePV (Tz:=15064) (Uz:=50471) (mQ:=N44) (Gz:=133152) (Iz:=137314) (Lz:=[(57582,6),(65295,7),(30583,7)]) (by decide +kernel) (bc (H 0x890480c73833423c10c60c5344 z98) (bc (H 0x8c0090430c628a00728104438b3083423c5 z101) (bc (H 0x8c28938318600a28730110404b308342345 z101) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z123:G 7773 65535 J28 8:=ePV (Tz:=7773) (Uz:=57762) (mQ:=N36) (Gz:=2080) (Iz:=2276) (Lz:=[(771,4),(57582,5)]) (by decide +kernel) (bc (H 0x244203 z0) (bc (H 0x490c30c63483c23850c7341 z37) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z127:G 60753 65535 J28 8:=ePV (Tz:=60753) (Uz:=4782) (mQ:=N36) (Gz:=2080) (Iz:=2210) (Lz:=[(28791,6),(47883,6)]) (by decide +kernel) (bc (H 0x43041346384305349308 z82) (bc (H 0x430c10c23463c43052492c7248 z82) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z129:G 19 511 [7,56,73,146] 3:=ePV (Tz:=19) (Uz:=492) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z131:G 1555 4095 J27 4:=ePV (Tz:=1555) (Uz:=2540) (mQ:=N9) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc (H 0x0 z129) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z134:G 549 4095 [7,56,3584,585,2340] 4:=ePV (Tz:=549) (Uz:=3546) (mQ:=N40) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc (H 0x1c9106043 z129) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z140:G 12459 65535 [15,240,61440,4369,8738,34952] 6:=ePV (Tz:=12459) (Uz:=53076) (mQ:=N36) (Gz:=N17) (Iz:=35995916385) (Lz:=[(30583,5),(56797,5),(61166,5),(4095,5),(65295,5),(65520,5)]) (by decide +kernel) (bc (H 0x28918638c28710430a30828534b z131) (bc (H 0x28818538b08220720430a2c93863cc3c3 z134) (bc (H 0x28938618c3c43c11ca34538b z131) (bc (H 0x2892862431042811ca285 z131) (bc (H 0x2892c628324c3873c430134a2883c530230b z131) (bc (H 0x2882052cb2422042ca1413893063cc343 z134) Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z145:G 200107 N1 [15,240,3840,983040,69905,139810,559240] 9:=ePV (Tz:=200107) (Uz:=848468) (mQ:=N58) (Gz:=8521760) (Iz:=9054370) (Lz:=[(1044735,7),(978446,7),(978656,7),(30583,7)]) (by decide +kernel) (bc (H 0x38b3093cc34a48f40d4d044e z140) (bc (H 0x38c4892863ca4c70c138434b4483c5 z101) (bc (H 0x38c4891832863ca4c71c138434b4483423c5 z101) (bc (H 0x38c18928630a10710434b348305 z101) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3583:root 3583:=extension 3583 6 us3583 (fun w:Nat=>if w=N21 then N33 else if w=2181570690 then N42 else if w=N35 then N34 else if w=N50 then N43 else if w=N17 then N23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(3024395354112,549823070208,6),(3070913150976,828939173888,6),(3849230450688,2749047701504,6),(3092388433920,343608279040,7),(2024003340096,1173599814912,7),(2024010940416,1379764797440,7),(1954679881728,1653897953280,6),(4124190965760,2474251386880,7),(3070913331200,3027962576896,7),(2093804423040,141740737792,8),(1030796145600,68722385152,8),(2024497479680,1105222434816,8),(4187608846080,3577722438912,8),(4123184582400,274892801280,8),(2024011059229,5375344661,9)]) (by decide +kernel) (bc (H 0x9c3a419826c67446853c9447388 z15) (bc (H 0x9c2a439818488c98075455c6504 z77) (bc (H 0x9c3a09a466c17077443c2408445 z68) (bc (H 0x9c3a4c9069893c144a3043875425cb485508 z84) (bc (H 0x9c398c906a09241a0a18428784280b785888 z86) (bc (H 0x9c390ca0698984178a88480754248b585508 z84) (bc (H 0x9c3989a068418078846c2688705 z68) (bc (H 0x9c3a0ca469896c170a74468754258b5c5508 z84) (bc (H 0x9c384c3c6549a428cb4455c898180a384507 z35) (bc (H 0x9d0a0d98f94e84c88980b7ca7c48018831c25485855074c6 z109) (bc (H 0x9d094d98f90e24c1c91cb18a9c49019839425484c5507486 z109) (bc (H 0x9c3901982a046cb60968a70c84f78d80e890547485506588 z119) (bc (H 0x9c2a44a0398184e8d088f80d2462c828720554a5cc58b509 z123) (bc (H 0x9c2a44a039812462c828720554e5d058f50d5ca44c40b589 z127) (bc (H 0x9cf3c78530c354b90d905791849a1078889490458c98e9c681290250a z145) Nz))))))))))))))))
abbrev us3967:List Nat:=[63,4032,258048,16515072,1056964608,N49,N33,N34,N53,N43,N23]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3967:root 3967:=extension 3967 6 us3967 (fun w:Nat=>if w=N21 then N33 else if w=N35 then N34 else if w=8726282760 then N53 else if w=N50 then N43 else if w=N17 then N23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(488554393600,5369520128,7),(481153806336,68786610176,6),(488552558592,142807687168,6),(2442762792960,207232311296,6),(488554393600,280247427072,7),(488554364928,417686355968,6),(2442762792995,2406255566881,7),(1305988902912,68987985920,6),(1605250150400,1448482791424,8)]) (by decide +kernel) (bc (H 0x9437cc3464c990178a30448798280b385508 z86) (bc (H bQ14 z27) (bc (H bQ13 z68) (bc (H 0x942a439017c88c9787345446304 z77) (bc (H 0x9437cc3464c990178a30448798280b385508 z84) (bc (H 0x9439019824c64845057c9787808 z22) (bc (H 0x9437cc046349a428cba4544890178a904307 z35) (bc (H bQ15 z27) (bc (H 0x944a039019827d088f78d80e8084077858864cc58b48950a z59) Nz))))))))))
abbrev us4063:List Nat:=[68719476799,137438957504,274878164992,N54,N59,N21,2181570690,N35,8726282760,N50,N17]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4063:root 4063:=extension 4063 6 us4063 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then N54 else if w=1056964608 then N59 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(3625757900800,2199291887616,6),(3900648194048,3298815901696,6),(3038693089280,3027954589696,7),(3063395274752,5377507328,7),(3591951683584,276220149760,6),(3063395274752,555133321216,7),(3609400053760,1375463407616,6),(3900648194048,2199304273920,6),(3625757900800,3298803515392,6)]) (by decide +kernel) (bc (H 0xa438c1882a06744705989447408 z15) (bc (H 0xa439c9a068c15c7744882588705 z68) (bc (H 0xa4384c7c68099823cb3453889c154a4c4507 z35) (bc (H 0xa438cc78680998144a3043879c25cb485508 z86) (bc (H 0xa43882781a06705604989408307 z27) (bc (H 0xa438cc78680998144a3043879c25cb485508 z84) (bc (H 0xa43a029817866053048c9748447 z3) (bc (H 0xa438c1882a067447059c95c7588 z15) (bc (H 0xa43989a068c1447744882408705 z68) Nz))))))))))
abbrev us4077:List Nat:=[68719476799,274878164992,N54,1167157362688,N21,2181570690,N35,8726282760,N50,N17]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z166:G 212 511 J2 7:=ePV (Tz:=212) (Uz:=299) (mQ:=N1) (Gz:=133152) (Iz:=145635) (Lz:=[(325,4),(54,4),(390,4)]) (by decide +kernel) (bc z18 (bc (H 0x82081144103 z6) (bc z67 Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z171:G 238 511 J2 7:=ePV (Tz:=238) (Uz:=273) (mQ:=262143) (Gz:=2080) (Iz:=2211) (Lz:=[(325,4),(438,5)]) (by decide +kernel) (bc z18 (bc z20 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z179:G 2405 4095 J21 8:=ePV (Tz:=2405) (Uz:=1690) (mQ:=N0) (Gz:=133152) (Iz:=137380) (Lz:=[(3084,4),(3003,6),(3822,7)]) (by decide +kernel) (bc (H 0xc20812c4283 z0) (bc (H 0xc90480070431421012c6245 z98) (bc (H 0xc31c22c11c61c5244249188287 z27) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z182:G 2262 4095 J29 7:=ePV (Tz:=2262) (Uz:=1833) (mQ:=N0) (Gz:=32) (Iz:=32) (Lz:=[(4088,7)]) (by decide +kernel) (bc (H 0x1432022c10c6185244189287 z27) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z185:G 2255 4095 J29 7:=ePV (Tz:=2255) (Uz:=1840) (mQ:=N9) (Gz:=32) (Iz:=32) (Lz:=[(4088,7)]) (by decide +kernel) (bc (H 0x1432022c11061c5284289188247 z27) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z188:G 2162 4095 J21 7:=ePV (Tz:=2162) (Uz:=1933) (mQ:=N9) (Gz:=32) (Iz:=32) (Lz:=[(3003,7)]) (by decide +kernel) (bc (H 0xc31c22c12c62041c92c8247 z27) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z191:G 2246 4095 J29 7:=ePV (Tz:=2246) (Uz:=1849) (mQ:=N9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z193:G 34606 65535 J15 9:=ePV (Tz:=34606) (Uz:=30929) (mQ:=N44) (Gz:=N4) (Iz:=563222625) (Lz:=[(48059,8),(61166,8),(65520,8),(41130,5),(56797,8)]) (by decide +kernel) (bc (H 0x1c62c93cc0c31043c730a1c530834b z182) (bc (H 0x1c62c93cc0c318528838b0c238424734a381 z185) (bc (H 0x1c41011831423cc30938b34a3c8305387346 z188) (bc (H 0x1c23c43c63c13431c5 z54) (bc (H 0x1c62c93cc0c31043c730a3c528838b3c2 z191) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z197:G 370 4095 J21 6:=ePV (Tz:=370) (Uz:=3725) (mQ:=N9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
def tc200:TreeB:=(.F 560 (.F 280 (.F 120 (.F 40 (.B (20001,3,[1,1057,2592,19456])) (.F 80 (.B (99,3,[66,96])) (.B (99,3,[33,96])))) (.F 200 (.F 160 (.B (18209,3,[1,800,1057,17664])) (.B (330,3,[66,320]))) (.F 240 (.B (18518,3,[22,64,2114,18436])) (.B (5125,3,[4100,5120]))))) (.F 400 (.F 320 (.B (5125,3,[1025,5120])) (.F 360 (.B (6806,4,[22,2690,4228,6144,6784])) (.B (6358,4,[22,192,2114,4228,6144])))) (.F 480 (.F 440 (.B (18646,4,[22,192,2114,18432,18564])) (.B (18518,4,[64,2114,18436,18496]))) (.F 520 (.B (20083,5,[608,627,1057,2114])) (.B (22197,5,[1057,4228,21504,21525])))))) (.F 840 (.F 680 (.F 600 (.B (6342,4,[192,4228,6144])) (.F 640 (.B (24263,6,[704,1025,2114,4228,23552])) (.B (6342,4,[192,2114,6144])))) (.F 760 (.F 720 (.B (19555,4,[3,96,1057,2114,19456])) (.B (24307,7,[1057,2114,4224,4832,23552]))) (.F 800 (.B (20003,4,[3,544,1057,2594,19456])) (.B (23575,5,[1025,4100,21525,23552]))))) (.F 960 (.F 880 (.B (27482,5,[2114,8456,26624,27456])) (.F 920 (.B (5812,4,[672,1076,4228,5120])) (.B (24247,7,[672,1057,2722,4228,23552])))) (.F 1040 (.F 1000 (.B (759,5,[33,66,627,736])) (.B (24311,7,[736,759,1057,2114,4228]))) (.F 1080 (.B (875,5,[99,330,864])) (.B (23254,5,[704,2114,4228,22660,23232])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc200:yM 32767 3494 tc200=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z200:G 3494 32767 [992,31744,1057,2114,4228,8456] 9:=ePX (Tz:=3494) (Uz:=29273) (mQ:=N45) (Gz:=8521760) (Iz:=8792226) (Lz:=[(31710,7),(28539,7),(30653,7),(24311,8)]) (yK (yL tc200) oc200) (by decide +kernel) (bc (H 0x1090cc04638834b3020c52470ca381 z41) (bc (H 0x10c0c900304638a34728110438b108345 z101) (bc (H 0x10410310238c34b34930a308347145306 z197) (bc (H 0x10300c04610924104a1841c7382385308 z86) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z212:G 34598 65535 J15 9:=ePV (Tz:=34598) (Uz:=30937) (mQ:=N36) (Gz:=8521760) (Iz:=9054370) (Lz:=[(48048,7),(57582,7),(61152,7),(56589,7)]) (by decide +kernel) (bc (H 0x1c32c23c1106205304248347 z27) (bc (H 0x1c30c23c11861c5384189388347 z27) (bc (H 0x1c32c23c1186285384189248347 z27) (bc (H 0xc72c93c80042c6305081283382 z107) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z217:G 2445 4095 [15,3840,273,546,1092] 6:=ePV (Tz:=2445) (Uz:=1650) (mQ:=N0) (Gz:=133152) (Iz:=141474) (Lz:=[(2992,4),(3536,4),(238,4)]) (by decide +kernel) (bc (H 0x1c21042c1245203 z31) (bc (H 0x1c21861042c1285203 z31) (bc (H 0x1c21841811c5 z31) Nz))) (by decide +kernel)
def tc222:TreeB:=(.F 360 (.F 160 (.F 80 (.F 40 (.B (858,3,[26,66,264])) (.B (5792,5,[4224,5120,5280]))) (.F 120 (.B (98848,3,[32800,65536,98304])) (.B (22550,4,[2050,4100,22528])))) (.F 240 (.F 200 (.B (37920,3,[5120,36864])) (.B (743424,4,[22528,67584,135168]))) (.F 280 (.B (295456,3,[32800,262144,294912])) (.F 320 (.B (21025,5,[4097,20480,20513])) (.B (53280,3,[16416,20480])))))) (.F 560 (.F 440 (.F 400 (.B (13184,5,[4224,12288,12672])) (.B (547,3,[2,3,33]))) (.F 480 (.B (21088,5,[4096,20512,20544])) (.F 520 (.B (21312,5,[4096,20544,20736])) (.B (21280,5,[4096,20512,20736]))))) (.F 640 (.F 600 (.B (820025,5,[32801,262408,819200,819225])) (.B (885627,6,[27,32801,98403,262408,884736]))) (.F 680 (.B (53792,5,[20480,36864,53280])) (.F 720 (.B (1003520,4,[20480,65536,135168,720896])) (.B (6336,3,[4224,6144])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc222:yM N1 716445 tc222=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z222:G 716445 N1 J16 10:=ePX (Tz:=716445) (Uz:=332130) (mQ:=N60) (Gz:=8521760) (Iz:=9054371) (Lz:=[(885627,7),(31710,8),(777952,8),(980896,8)]) (yK (yL tc222) oc222) (by decide +kernel) (bc (H 0x2481862072054cc40a48b3c93c43c3 z217) (bc (H 0x24318c2061c910210b0c524838118a344307 z35) (bc (H 0x24318c1c94c240b3c544838118a404307 z35) (bc (H 0x24320c1c94c248b3c544838134a484307 z35) Nz)))) (by decide +kernel)
def tc228:TreeB:=(.F 440 (.F 200 (.F 80 (.F 40 (.B (18450,3,[2050,18432])) (.B (10560,3,[2112,10240]))) (.F 120 (.B (3168,3,[2112,3072])) (.F 160 (.B (164000,3,[32800,163840])) (.B (164000,3,J17))))) (.F 320 (.F 240 (.B (608256,3,[18432,67584])) (.F 280 (.B (202944,4,[6144,67648,196608])) (.B (18776,5,[24,2112,18432,18696])))) (.F 360 (.B (18776,5,[264,2112,2136,18432])) (.F 400 (.B (19008,3,[576,2112])) (.B (19008,3,[16896,18432])))))) (.F 640 (.F 520 (.F 480 (.B (18545,5,[17,2112,18432,18465])) (.B (294969,3,[25,32801,262152,294912]))) (.F 560 (.B (20064,5,[1056,3168,19456])) (.F 600 (.B (219840,6,[22528,67648,196608,196608,202944])) (.B (164021,5,[21,131204,131220,163840]))))) (.F 760 (.F 680 (.B (608832,5,[67648,589824,608256])) (.F 720 (.B (642656,5,[17952,19456,33824,67648])) (.B (688821,5,[32801,131204,688128,688800])))) (.F 800 (.B (18545,5,[33,2112,2129,18432])) (.F 840 (.B (744128,6,[22528,67648,135296,743424])) (.B (28539,6,[27,3171,10570,27648])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc228:yM N1 128207 tc228=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z228:G 128207 N1 J16 10:=ePX (Tz:=128207) (Uz:=920368) (mQ:=N26) (Gz:=8521760) (Iz:=8792293) (Lz:=[(23232,5),(951229,7),(777952,8),(913275,9)]) (yK (yL tc228) oc228) (by decide +kernel) (bc (H 0x2421841c63812c3305 z54) (bc (H 0x2442031411c24cc48b3c944a1084471453c6 z197) (bc (H 0x24314c1c61894c13ca444407382305 z84) (bc (H 0x2422041431814c64883c740538e39028f2cd40a20c409 z127) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z235:G 48717 65535 J15 8:=ePV (Tz:=48717) (Uz:=16818) (mQ:=N37) (Gz:=2080) (Iz:=2276) (Lz:=[(49344,4),(3003,5)]) (by decide +kernel) (bc (H 0x1c21813c4383 z0) (bc (H 0x1c92c60c31071c42c8245 z39) Nz)) (by decide +kernel)
def tc237:TreeB:=(.F 600 (.F 280 (.F 120 (.F 40 (.B (19475,4,[19,1025,2050])) (.F 80 (.B (19475,4,[1025,2050,19456])) (.B (164000,3,J17)))) (.F 200 (.F 160 (.B (196800,3,[131200,196608])) (.B (656000,3,[524800,655360]))) (.F 240 (.B (656000,3,[640,131200])) (.B (393600,3,[131200,393216]))))) (.F 440 (.F 360 (.F 320 (.B (655393,3,[131073,655360])) (.B (657472,3,[133120,655360]))) (.F 400 (.B (721558,6,[65538,131204,720896,720918,720918])) (.B (709632,4,[33792,135168,688128])))) (.F 520 (.F 480 (.B (672384,5,[131200,655360,656000])) (.B (17945,4,[8,25,1025,17408]))) (.F 560 (.B (721622,6,[22,131204,196806,720896])) (.B (710304,6,[21504,135296,169120,688128])))))) (.F 920 (.F 760 (.F 680 (.F 640 (.B (27154,4,[18,2050,8192,26624])) (.B (947100,6,[28,270600,787224,917504]))) (.F 720 (.B (947100,6,[28672,270600,811776,917504])) (.B (656016,5,[131200,655360,656000])))) (.F 840 (.F 800 (.B (656074,5,[8,648,131210,655360])) (.B (879450,6,[26,26624,854082,860424]))) (.F 880 (.B (984030,6,[30,726,65602,131204,983040])) (.B (681504,5,[8192,25088,156672,655360]))))) (.F 1080 (.F 1000 (.F 960 (.B (656000,3,[131200,655360,655872])) (.B (947072,5,[28672,135296,270592,917504,921728]))) (.F 1040 (.B (980925,6,[29,160900,270600,950272,951357])) (.B (20083,5,[19,2114,3171,19456])))) (.F 1160 (.F 1120 (.B (642675,6,[19,19456,623649,624706])) (.B (918172,6,[28,131204,262152,917532]))) (.F 1200 (.B (710272,6,[21504,33792,135296,709632])) (.B (287240,4,[8,24576,262152,270344])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc237:yM N1 907413 tc237=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z237:G 907413 N1 J16 10:=ePX (Tz:=907413) (Uz:=141162) (mQ:=N24) (Gz:=8521760) (Iz:=8788067) (Lz:=[(28539,7),(980925,9),(1014750,9),(777975,9)]) (yK (yL tc237) oc237) (by decide +kernel) (bc (H bQ23 z46) (bc (H 0x2423841034c120e21048d2884c720528a48c20b449 z123) (bc (H 0x2421043834c120e11020f48d1862482c740520c48b449 z123) (bc (H 0x24838c1044d01452894cd18638a40e3874cb44f z235) Nz)))) (by decide +kernel)
def tc242:TreeB:=(.F 480 (.F 240 (.F 120 (.F 40 (.B (52864,4,[3584,17408,17920,49152])) (.F 80 (.B (49164,3,[8,12,16388])) (.B (2313,3,[9,257])))) (.F 160 (.B (47744,4,[2560,6656,12800,45056])) (.F 200 (.B (2313,3,[257,2304])) (.B (49164,3,[16388,49152]))))) (.F 360 (.F 280 (.B (52428,5,[12,17476,49152,49356])) (.F 320 (.B (1351,3,[7,257,1092,1280])) (.B (47488,4,[4352,6400,8192,45056])))) (.F 400 (.B (2945,4,[257,513,2816])) (.F 440 (.B (35456,3,[512,2560,2688])) (.B (52864,4,[3584,17920,49152,50176])))))) (.F 720 (.F 600 (.F 520 (.B (61440,3,[12288,16384,20480])) (.F 560 (.B (61166,6,[14,3584,8750,17476,57344])) (.B (56797,7,[13,3328,17476,21845,53248])))) (.F 640 (.B (45081,3,[9,4113,32777,45056])) (.F 680 (.B (56576,4,[4352,17408,53248])) (.B (56797,7,[13,3328,3549,4369,17476]))))) (.F 840 (.F 760 (.B (56576,4,[3328,4352,17408])) (.F 800 (.B (50892,6,[12,512,1536,17988,49152])) (.B (48059,6,[11,2816,8738,45056,45329])))) (.F 920 (.F 880 (.B (56797,7,[13,3341,4369,17476,53248])) (.B (57476,4,[8196,16388,57344]))) (.F 960 (.B (52864,4,[512,3584,17408,50176])) (.B (56704,5,[7424,17408,21760,53248])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc242:yM 65535 39941 tc242=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z242:G 39941 65535 J15 9:=ePX (Tz:=39941) (Uz:=25594) (mQ:=N37) (Gz:=133152) (Iz:=137378) (Lz:=[(48059,7),(61166,7),(56797,8)]) (yK (yL tc242) oc242) (by decide +kernel) (bc (H 0x1c90cc0c63c30c804b24534224700a301 z49) (bc (H 0x1c90cc3c60c33c804b3452420ca384381 z49) (bc (H 0x1c30cc0c63c910110a3c43073021cb1c5388 z86) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z248:G 11630 65535 J15 8:=ePV (Tz:=11630) (Uz:=53905) (mQ:=N36) (Gz:=2080) (Iz:=2275) (Lz:=[(2730,5),(3808,5)]) (by decide +kernel) (bc (H 0x1c22c42c62c12431c5 z54) (bc (H 0x1c21441862c1243285 z54) Nz)) (by decide +kernel)
def tc250:TreeB:=(.F 1000 (.F 480 (.F 240 (.F 120 (.F 40 (.B (5280,3,[4224,5120])) (.F 80 (.B (295200,3,[262400,294912])) (.B (22550,4,[2050,4100,22528])))) (.F 160 (.B (6336,3,[4224,6144])) (.F 200 (.B (675840,3,[20480,135168,659456])) (.B (947072,6,[28672,135296,405888,917504]))))) (.F 360 (.F 280 (.B (21120,3,[16896,20480])) (.F 320 (.B (23190,6,[2050,4228,22528,22550,22550])) (.B (21120,3,[640,4224])))) (.F 400 (.B (980896,7,[29696,62496,135296,270592,950272])) (.F 440 (.B (23254,5,[22,2114,4228,22528,22660])) (.B (951090,6,[2,32800,131090,262400,950272])))))) (.F 720 (.F 600 (.F 520 (.B (23254,6,[22,4228,6342,22528])) (.F 560 (.B (405888,4,[12288,135296,393216])) (.B (23254,5,[22,2114,4096,4228,22528])))) (.F 640 (.B (414464,3,[17152,151552,262400,393216])) (.F 680 (.B (710304,6,[21504,22176,33824,135296])) (.B (947072,6,[28672,270592,405888,917504]))))) (.F 840 (.F 760 (.B (885627,6,[27,32801,262408,328010,884736])) (.F 800 (.B (676500,6,[20480,135300,655360,655380])) (.B (5280,3,[1056,5120])))) (.F 920 (.F 880 (.B (845600,5,[33824,270592,819200,820000])) (.B (23254,4,[22,4228,22594,22660]))) (.F 960 (.B (980896,6,[4096,33824,160896,270592,950272])) (.B (676736,5,[20480,135296,655360,676096]))))))) (.F 1520 (.F 1240 (.F 1120 (.F 1040 (.B (709792,5,[21504,33824,135296,688128,692224])) (.F 1080 (.B (676368,5,[20480,135168,659456,659472])) (.B (947072,6,[28672,135296,270592,946176])))) (.F 1160 (.B (675840,3,[135168,655360])) (.F 1200 (.B (6810,5,[2050,4224,4250,6152])) (.B (21138,5,[4224,20480,20482,20498]))))) (.F 1360 (.F 1280 (.B (913275,6,[27,33825,67650,290056,884736])) (.F 1320 (.B (21376,5,[4224,20480,21120])) (.B (951200,5,[32800,262400,820000,950272])))) (.F 1440 (.F 1400 (.B (23194,6,[26,2050,4224,22536])) (.B (710304,5,[17952,21504,33824,135296]))) (.F 1480 (.B (23254,5,[4228,4246,6342,22528])) (.B (676608,5,[20480,135168,659456,659712])))))) (.F 1760 (.F 1640 (.F 1560 (.B (676736,5,[20480,135296,655616,659584])) (.F 1600 (.B (980896,6,[29696,33824,160896,270592,954496])) (.B (562336,5,[4224,5120,37920,557056])))) (.F 1680 (.B (947072,5,[28672,135296,925952,946176])) (.F 1720 (.B (21140,4,[4116,4228,20480])) (.B (708640,5,[20480,32800,135168,692224]))))) (.F 1880 (.F 1800 (.B (947072,5,[28672,135296,159872,917504,925952])) (.F 1840 (.B (152082,5,[20480,131074,135168,135186])) (.B (31710,6,[2114,4228,8478,30720])))) (.F 1960 (.F 1920 (.B (820025,5,[32801,262408,819200,820000])) (.B (885627,5,[32827,65602,262408,884763]))) (.F 2000 (.B (913275,6,[27,33825,93250,290056,884736])) (.B (980896,7,[29696,33824,270592,845600,950272]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc250:yM N1 191901 tc250=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z250:G 191901 N1 J16 10:=ePX (Tz:=191901) (Uz:=856674) (mQ:=N26) (Gz:=133152) (Iz:=137382) (Lz:=[(21120,4),(980896,8),(1014750,9)]) (yK (yL tc250) oc250) (by decide +kernel) (bc (H 0x2421c1384303 z0) (bc (H 0x24314c2061c94c13ca484447382345308 z84) (bc (H 0x2481852072464d040d48f44e20404120320248c48944b40a z248) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4077:root 4077:=extension 4077 5 us4077 (fun w:Nat=>if w=63 then 68719476799 else if w=258048 then 274878164992 else if w=16515072 then N54 else if w=N49 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(1796372431424,138515054592,7),(1792076415296,692563738880,7),(755915555141,687195029765,7),(1804964463680,1238028780544,7),(1816778508032,1103812887808,8),(1634235264178,1168231310384,9),(1843628608832,5381555456,9),(1634235264178,1099511833648,9),(1897312029159,1860803756325,10),(1912348085621,555137369397,10),(1030796145615,893356105989,10),(1624571550313,1375463407649,9),(1880127964631,623848981781,10)]) (by decide +kernel) (bc (H 0x943241182a068447859c9547488 z166) (bc (H 0x9431812029c6484505a09787808 z171) (bc (H 0x9431812029c6484505909948 z171) (bc (H 0x943181282a067848859c9487588 z171) (bc (H 0x944242283201a0c84a88b8099c8546587505 z179) (bc (H 0x94898ca109049453497cd04198744b8cf14344640a88e942 z193) (bc (H 0x9452c4181283202a0f8ce78b88d80c9ca5c9486588507 z200) (bc (H 0x94890498ca109450413497cd98714344b8cf44694240a88e z212) (bc (H 0x94a1c72c91c62c8a147d18d37908129052c49cfa0c5ce8cb50d z222) (bc (H 0x94a2c91862882c7a148d37908928119cf5ce8cb58d50c905504903902 z228) (bc (H 0x94a9491c71c694890598f3ce3cc30b98d9d45539d1550512 z237) (bc (H 0x94890498ca10246902a0a84e18530978d987a0344b8cf z242) (bc (H 0x94a1c71c6289288a147d17908938129059049cfa0c88b58e50d z250) Nz))))))))))))))
abbrev us4091:List Nat:=[68719476799,137438957504,N54,N59,2266668990464,N21,2181570690,N35,8726282760,N50,N17]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4091:root 4091:=extension 4091 6 us4091 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=16515072 then N54 else if w=1056964608 then N59 else if w=N49 then 2266668990464 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(3036545073152,828930801664,6),(3059099242496,275960430592,6),(2662879923200,2199023453184,6),(3063395274752,555133321216,7),(3059099242496,2474983686144,6),(1924349870080,824702943232,6),(3063395274752,5377507328,7),(2646773733440,2337536081920,6),(3626848423936,3574755164160,7)]) (by decide +kernel) (bc (H 0x9823c3381a488498079c5546504 z77) (bc (H 0x983309446a417878c49c24885c5 z68) (bc (H 0x983442401a468c58849492c8287 z3) (bc (H 0x98330c446389a4178a8c48079c248b5c5508 z84) (bc (H 0x983301442a467848c59c94875c8 z22) (bc (H 0x9823c3381a086c96879c5546504 z77) (bc (H 0x98330c3864499c148a5045c7a4278b8058c8 z86) (bc (H 0x983942a414462c58c4309188787 z3) (bc (H 0x98230b445408a0360c746709a4178a8c4887 z74) Nz))))))))))
abbrev us4094:List Nat:=[137438957504,274878164992,N54,N59,2266668990464,N21,2181570690,N35,8726282760,N50,N17]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4094:root 4094:=extension 4094 6 us4094 (fun w:Nat=>if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then N54 else if w=1056964608 then N59 else if w=N49 then 2266668990464 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(893355859978,68722106368,6),(893355859978,343600013312,6),(893356392460,618477404164,6),(2456721296432,2199023256624,6),(893356924942,893355843588,7),(3403241488417,1100585369633,6),(3973730795572,554398908468,8),(481036478626,137439092768,6),(1030795879310,962075320580,8),(893355593737,274880266241,6),(3680300576803,1073881121,8)]) (by decide +kernel) (bc (H 0x9030c19863c43459c95474c8 z15) (bc (H 0x9039c99860c15473c44c8345 z68) (bc (H 0x9020c30c19883c93879c5546504 z77) (bc (H 0x903142101a468c58849492c8287 z3) (bc (H 0x9030cc0469099823cb3453889c154a4c4507 z35) (bc (H 0x903142a06745604a498c8787 z3) (bc (H 0x902144103101a4e8d088f80da067487076859ca5cc58b509 z123) (bc (H 0x9039829419863451c49894482c7 z27) (bc (H 0x9029449839c194e25024f54d9069474c598a20c98b509 z123) (bc (H 0x9039c29810c65453c4989488307 z27) (bc (H 0x90c050144008a0b64f743607a4a7ce8c27869897cd4417c5 z51) Nz))))))))))))
abbrev us4095:List Nat:=[63,4032,258048,16515072,1056964608,N49,N33,N42,N34,N53,N43,N23]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z285:G 43 63 [56,9,18,36] 4:=ePV (Tz:=43) (Uz:=20) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(54,4)]) (by decide +kernel) (bc (H 0x44141102 z103) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z287:G 355 511 J5 6:=ePV (Tz:=355) (Uz:=156) (mQ:=N1) (Gz:=133152) (Iz:=137378) (Lz:=[(45,4),(54,4),(455,5)]) (by decide +kernel) (bc (H 0x4141142 z103) (bc (H 0x44141102 z103) (bc (H 0x2061c5184 z285) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z293:G 54 63 [12,48,21,42] 4:=ePV (Tz:=54) (Uz:=9) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc (H 0x3044 z103) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z298:G 26 63 [12,48,21,42] 3:=ePV (Tz:=26) (Uz:=37) (mQ:=511) (Gz:=32) (Iz:=31) (Lz:=[(51,4)]) (by decide +kernel) (bc (H 0x3044101142 z103) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z300:G 244 511 J5 5:=ePV (Tz:=244) (Uz:=267) (mQ:=N1) (Gz:=2080) (Iz:=2144) (Lz:=[(438,5),(365,4)]) (by decide +kernel) (bc (H 0x822040811c3 z293) (bc (H 0xc31850c2144206 z298) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z303:G 2804 4095 J3 7:=ePV (Tz:=2804) (Uz:=1291) (mQ:=N9) (Gz:=8521760) (Iz:=8788130) (Lz:=[(2885,5),(438,5),(511,6),(4039,6)]) (by decide +kernel) (bc (H 0x822042c6183245 z293) (bc (H 0x822040811c3 z293) (bc (H 0x0 z300) (bc (H 0x412842452c61c7 z300) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z309:G 171 511 J5 5:=ePV (Tz:=171) (Uz:=340) (mQ:=N1) (Gz:=32) (Iz:=32) (Lz:=[(63,5)]) (by decide +kernel) (bc (H 0x0 z285) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z314:G 2779 4095 [240,3840,273,546,1092,2184] 6:=ePV (Tz:=2779) (Uz:=1316) (mQ:=N40) (Gz:=2080) (Iz:=2145) (Lz:=[(119,5),(238,5)]) (by decide +kernel) (bc (H 0x186185184 z285) (bc (H 0xc11861851c4 z285) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z317:G 101 511 J5 4:=ePV (Tz:=101) (Uz:=410) (mQ:=N1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z319:G 829 4095 J3 5:=ePV (Tz:=829) (Uz:=3266) (mQ:=N9) (Gz:=32) (Iz:=32) (Lz:=[(4039,5)]) (by decide +kernel) (bc (H 0x1c51842062882472c9 z317) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z321:G 15067 65535 J30 8:=ePV (Tz:=15067) (Uz:=50468) (mQ:=N37) (Gz:=N4) (Iz:=579213474) (Lz:=[(1911,6),(57582,6),(4095,7),(61695,7),(56797,6)]) (by decide +kernel) (bc (H 0x289287248286104285 z309) (bc (H 0xc13893c73483c63443c5 z309) (bc (H 0x0 z314) (bc (H 0xc138b3c934a30c1c5 z314) (bc (H 0x8228838b18520730a2042032c93cc386 z319) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z323:G 343 511 J5 4:=ePV (Tz:=343) (Uz:=168) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z325:G 1879 4095 J3 6:=ePV (Tz:=1879) (Uz:=2216) (mQ:=N40) (Gz:=32) (Iz:=33) (Lz:=[(511,5)]) (by decide +kernel) (bc (H 0x0 z323) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z330:G 103 511 J5 4:=ePV (Tz:=103) (Uz:=408) (mQ:=N1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z332:G 39 511 J5 3:=ePV (Tz:=39) (Uz:=472) (mQ:=N1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z334:G 551 4095 J3 6:=ePV (Tz:=551) (Uz:=3544) (mQ:=N9) (Gz:=2080) (Iz:=2209) (Lz:=[(3647,5),(511,4)]) (by decide +kernel) (bc (H 0x2882472c9 z330) (bc (H 0x0 z332) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z345:G 208303 N1 J42 9:=ePV (Tz:=208303) (Uz:=840272) (mQ:=N26) (Gz:=N23) (Iz:=2373548910754) (Lz:=[(460663,7),(489223,7),(48059,7),(768779,7),(905437,7),(61166,7),(921326,7)]) (by decide +kernel) (bc (H 0x18648c28910440a28728544b408 z325) (bc (H 0x38648c28930440a28734544b408 z325) (bc (H 0x330610c0c13c41ca10734530b z325) (bc (H 0xc33c64cc4c930440a4c734544b408 z325) (bc (H 0x8238818548b30730440a3033c93864cc z334) (bc (H 0x38618c2890c13c41ca34538b z325) (bc (H 0x48618c2890c14c41ca44548b z325) Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z347:G 368 511 J5 4:=ePV (Tz:=368) (Uz:=143) (mQ:=N1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z351:G 1904 4095 J3 6:=ePV (Tz:=1904) (Uz:=2191) (mQ:=N0) (Gz:=133152) (Iz:=137313) (Lz:=[(511,5),(3647,5),(4039,5)]) (by decide +kernel) (bc (H 0x0 z347) (bc (H 0x821452472c8289 z347) (bc (H 0x410821c42051862872c8249 z347) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z353:G 15280 32767 [56,448,3584,28672,4681,9362,18724] 7:=ePV (Tz:=15280) (Uz:=17487) (mQ:=N45) (Gz:=32) (Iz:=32) (Lz:=[(32319,7)]) (by decide +kernel) (bc (H 0x24730a28834b2c938c z351) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z359:G 928 4095 J3 5:=ePV (Tz:=928) (Uz:=3167) (mQ:=N40) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z362:G 2992 4095 J3 5:=ePV (Tz:=2992) (Uz:=1103) (mQ:=N0) (Gz:=32) (Iz:=32) (Lz:=[(3647,5)]) (by decide +kernel) (bc (H 0x2472882c9 z347) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z364:G 416 511 J5 3:=ePV (Tz:=416) (Uz:=95) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z365:V 511 416 J3 3:=H 0x0 z364
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z368:G 2976 4095 J3 6:=ePV (Tz:=2976) (Uz:=1119) (mQ:=N9) (Gz:=133152) (Iz:=137378) (Lz:=[(511,4),(3647,4),(4039,5)]) (by decide +kernel) (bc z365 (bc (H 0x411042872482c9 z364) (bc (H 0x1841c52062472882c9 z347) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z370:G 24256 65535 J30 7:=ePV (Tz:=24256) (Uz:=41279) (mQ:=N36) (Gz:=32) (Iz:=32) (Lz:=[(30583,7)]) (by decide +kernel) (bc (H 0x10420730a14530834b20634938c z368) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z378:G 1952 4095 J3 6:=ePV (Tz:=1952) (Uz:=2143) (mQ:=N9) (Gz:=2080) (Iz:=2146) (Lz:=[(511,4),(4039,5)]) (by decide +kernel) (bc z365 (bc (H 0x821842051c62472c8289 z347) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z383:G 23520 65535 J30 7:=ePV (Tz:=23520) (Uz:=42015) (mQ:=N44) (Gz:=32) (Iz:=32) (Lz:=[(30583,7)]) (by decide +kernel) (bc (H 0x10430720a14534820b30638938c z351) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z388:G 376512 N1 J42 9:=ePV (Tz:=376512) (Uz:=672063) (mQ:=N58) (Gz:=N46) (Iz:=151907113253089) (Lz:=[(908765,8),(723899,6),(56797,6),(987135,8),(1048335,8),(975086,7),(30583,7),(487543,7)]) (by decide +kernel) (bc (H 0x10420730a40d08220528838b48e2033862c93cc4cf z353) (bc (H 0x14544b24814440a2071434064cc4c9 z359) (bc (H 0x10420730a08220528838b2033862c93cc z362) (bc (H 0x44e40d4d048f z370) (bc (H 0x44e4d040d48f2462c820528744a4cc40948b z383) (bc (H 0x4144414734a4424c53cb48648938c z378) (bc (H 0x10420730a14530834b20634938c z378) (bc (H 0x4114444734a40830b44648938c z378) Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol4095:root 4095:=extension 4095 6 us4095 (fun w:Nat=>if w=N21 then N33 else if w=2181570690 then N42 else if w=N35 then N34 else if w=8726282760 then N53 else if w=N50 then N43 else if w=N17 then N23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(481153806336,68786610176,6),(3367254563904,68719674368,6),(1305988825107,137707388945,6),(488669970432,211594248192,6),(3367254563904,2267742929920,6),(2817498714153,618475421729,6),(488554393600,280247427072,7),(1466015416320,1105220337664,7),(2582358937600,280255414272,7),(2442762649635,2337535950881,6),(2024497479680,1448819818496,8),(3141461790720,3097823166464,9),(1605250151872,5373781248,9)]) (by decide +kernel) (bc (H bQ16 z107) (bc (H 0xa47a099082c4286a45441403302 z107) (bc (H 0x907a09948604706645643 z107) (bc (H bQ17 z287) (bc (H 0xa03902a412861852c4409308447 z287) (bc (H 0xa439c29014463c5304449308907 z287) (bc (H 0x90130478a4879423457cb4c898338680c509 z303) (bc (H 0x90160448a78798268550b808a0370658c889 z303) (bc (H 0x90130478a487a424458cb5c898338680c509 z303) (bc (H 0x903942a417867c58c4a49948787 z287) (bc (H 0x9c3901a049826cb60970c68a84f78d89080e547485588506 z321) (bc (H 0x9c36cf3c785354b90160d605791849a447504488d45cc98268e6c681250a z345) (bc (H 0x9421c67d234a4ce90118579130948da0428889478c59098348781338b50f z388) Nz))))))))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z393:G 117 511 [7,448,146,292] 7:=ePV (Tz:=117) (Uz:=394) (mQ:=N1) (Gz:=133152) (Iz:=145635) (Lz:=[(27,4),(216,4),(360,4)]) (by decide +kernel) (bc (H 0xc2101104103 z0) (bc (H 0xc21011841c3 z0) (bc (H 0xc2141184203 z0) Nz))) (by decide +kernel)
lemma z394:V 37581107235 1073881121 (inpA 4027) 7:=H 0x3043454467877c88c9443 z393
lemma sol4027:root 4027:=killP (Ms:=37581107235) (Ks:=7) (by decide +kernel) z394
lemma z395:V 630607872 75907072 (inpA 3831) 7:=H 0x5044855c6687608749381302443 z393
lemma sol3831:root 3831:=killP (Ms:=630607872) (Ks:=7) (by decide +kernel) z395
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z400:G 192213 N1 J43 10:=ePV (Tz:=192213) (Uz:=856362) (mQ:=N26) (Gz:=8521760) (Iz:=9050274) (Lz:=[(980896,8),(15855,8),(1014750,9),(885627,8)]) (by decide +kernel) (bc (H 0x20314c2461c94813ca4c4447342385308 z84) (bc (H 0x20314c1861c90c10ca0441c73421c5308 z84) (bc (H 0x2021842431c148e4104cf44d18620810724548a4cb449 z123) (bc (H 0x20618c2434843c740a4c14854c804b482 z191) Nz)))) (by decide +kernel)
lemma z401:V 33294250015 5375877141 (inpA 3579) 10:=H 0x3c930634740a3888537907d189481254e84b88c58f50d z400
lemma sol3579:root 3579:=killP (Ms:=33294250015) (Ks:=10) (by decide +kernel) z401
lemma z402:V N38 5377507328 (inpA 3807) 7:=H 0x8038c17823864443055095c7488 z171
lemma sol3807:root 3807:=killP (Ms:=N38) (Ks:=7) (by decide +kernel) z402
lemma z403:V N38 5377507328 (inpA 3999) 7:=H 0x7838c18024865c4505309447388 z171
lemma sol3999:root 3999:=killP (Ms:=N38) (Ks:=7) (by decide +kernel) z403
lemma z404:V 22554084672 5373166848 (inpA 3063) 7:=H bQ12 z171
lemma sol3063:root 3063:=killP (Ms:=22554084672) (Ks:=7) (by decide +kernel) z404
lemma z405:V N38 5377507328 (inpA 4023) 7:=H 0x4835015c27868048c5309387448 z171
lemma sol4023:root 4023:=killP (Ms:=N38) (Ks:=7) (by decide +kernel) z405
lemma z406:V 7518056448 5369520128 (inpA 3959) 7:=H 0x4c35014823463843057c9807788 z171
lemma sol3959:root 3959:=killP (Ms:=7518056448) (Ks:=7) (by decide +kernel) z406
lemma z407:V N38 5377507328 (inpA 2039) 7:=H 0x5c35014824463843058c9807788 z171
lemma sol2039:root 2039:=killP (Ms:=N38) (Ks:=7) (by decide +kernel) z407
lemma z408:V 1863687 811013 (inpA 4030) 7:=H 0x30414864c4505309347388 z171
lemma sol4030:root 4030:=killP (Ms:=1863687) (Ks:=7) (by decide +kernel) z408
lemma z409:V 22554169344 5373247488 (inpA 3067) 7:=H bQ11 z171
lemma sol3067:root 3067:=killP (Ms:=22554169344) (Ks:=7) (by decide +kernel) z409
lemma z410:V N38 5377507328 (inpA 3835) 7:=H 0x3833014428067848c55094875c8 z171
lemma sol3835:root 3835:=killP (Ms:=N38) (Ks:=7) (by decide +kernel) z410
lemma z411:V 7518056448 5369520128 (inpA 3963) 7:=H 0x3433013824c64845057c9787808 z171
lemma sol3963:root 3963:=killP (Ms:=7518056448) (Ks:=7) (by decide +kernel) z411
lemma z412:V 1863687 811013 (inpA 3838) 7:=H 0x413863443055094c7488 z171
lemma sol3838:root 3838:=killP (Ms:=1863687) (Ks:=7) (by decide +kernel) z412
lemma z413:V N38 5377507328 (inpA 2043) 7:=H 0x4433013825c64845058c9787808 z171
lemma sol2043:root 2043:=killP (Ms:=N38) (Ks:=7) (by decide +kernel) z413
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z420:G 15778 65535 [15,240,61440,4369,8738,17476,34952] 9:=ePV (Tz:=15778) (Uz:=49757) (mQ:=N44) (Gz:=N17) (Iz:=37086701730) (Lz:=[(61152,7),(3822,7),(47883,7),(3003,7),(30576,7),(30471,7)]) (by decide +kernel) (bc (H 0x2432822c13463853c4349188 z287) (bc (H 0x2432822c1286245289188 z287) (bc (H 0x2432c22012c60c52043493c8307 z287) (bc (H 0x2432022c12062c52c82c7 z287) (bc (H bQ5 z287) (bc (H bQ9 z287) Nz)))))) (by decide +kernel)
lemma z421:V 48330365760 5379604736 (inpA 4087) 9:=H 0x50a54b4895cc4825031815c43863c730544880e84f78d8d0 z420
lemma sol4087:root 4087:=killP (Ms:=48330365760) (Ks:=9) (by decide +kernel) z421
lemma z422:V 48330365805 5379604773 (inpA 3582) 10:=H 0xca0c93c78465480053c430278148384f2ce44c8cb5cd4943d3851810512 z237
lemma sol3582:root 3582:=killP (Ms:=48330365805) (Ks:=10) (by decide +kernel) z422
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z423:G 43 63 [7,9,18] 4:=ePV (Tz:=43) (Uz:=20) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z428:G 1462 4095 [15,3840,273,546,1092] 8:=ePV (Tz:=1462) (Uz:=2633) (mQ:=N9) (Gz:=8521760) (Iz:=8788259) (Lz:=[(238,5),(3264,4),(3549,7),(3822,7)]) (by decide +kernel) (bc (H 0x1c61851c41c31c21c1 z423) (bc (H 0x1c21812c4283 z6) (bc (H 0x1c31891060c11c72c2288285 z68) (bc (H 0x1c31892c1287244242245 z68) Nz)))) (by decide +kernel)
lemma z429:V 16110120960 5371617280 (inpA 3575) 8:=H 0x5485074854c63c438330134284c80b7897ca z428
lemma sol3575:root 3575:=killP (Ms:=16110120960) (Ks:=8) (by decide +kernel) z429
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z433:G 933 4095 [7,56,448,585,1170] 8:=ePV (Tz:=933) (Uz:=3162) (mQ:=N0) (Gz:=133152) (Iz:=137443) (Lz:=[(2605,5),(2885,5),(4088,7)]) (by decide +kernel) (bc (H 0x2c2144086241245 z54) (bc (H 0x2c2204086241183245 z54) (bc (H 0x2c31422012460c5184289188 z3) Nz))) (by decide +kernel)
lemma z434:V 20401173715 1073816593 (inpA 3039) 8:=H 0x88c2861034097cb1c534878a184307 z433
lemma sol3039:root 3039:=killP (Ms:=20401173715) (Ks:=8) (by decide +kernel) z434
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z440:G 1462 4095 [15,240,3840,273,546,2184] 8:=ePV (Tz:=1462) (Uz:=2633) (mQ:=N9) (Gz:=N4) (Iz:=562448676) (Lz:=[(85,4),(1632,4),(204,4),(3549,7),(3822,7)]) (by decide +kernel) (bc (H 0x183184101102 z103) (bc (H 0x183284141242 z103) (bc (H 0x1831841c1182 z103) (bc (H 0x1831822811c60c52c42c92882c7 z287) (bc (H 0x1832821811c62c51c9248287 z287) Nz))))) (by decide +kernel)
lemma z441:V 16110120960 5371617280 (inpA 3839) 8:=H 0x3833c430134280b84c7897ca5075484854c6 z440
lemma sol3839:root 3839:=killP (Ms:=16110120960) (Ks:=8) (by decide +kernel) z441
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z449:G 919 4095 [7,56,448,3584,1170,2340] 7:=ePV (Tz:=919) (Uz:=3176) (mQ:=N9) (Gz:=133152) (Iz:=133282) (Lz:=[(1563,5),(2885,5),(4088,7)]) (by decide +kernel) (bc (H 0xc3242106285244 z285) (bc (H 0x1832422062c5184 z285) (bc (H 0xc70c92481442c52c1243282 z107) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z454:G 901 4095 [7,56,448,3584,1170,2340] 7:=ePV (Tz:=901) (Uz:=3194) (mQ:=N9) (Gz:=32) (Iz:=32) (Lz:=[(4039,7)]) (by decide +kernel) (bc (H 0x1832421c62852442c8 z287) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z456:G 7757 65535 [15,240,3840,61440,8738,17476,34952] 9:=ePV (Tz:=7757) (Uz:=57778) (mQ:=N44) (Gz:=N46) (Iz:=147509067532645) (Lz:=[(13056,4),(771,4),(39177,5),(20565,5),(56797,8),(30471,7),(30576,7),(48059,8)]) (by decide +kernel) (bc (H 0x203304241342 z103) (bc (H 0x203004241 z103) (bc (H 0x2033022c63c5 z285) (bc (H 0x103302186385384 z285) (bc (H 0x10420730a1c62c93cc1033c528838b3c2 z449) (bc (H bQ4 z287) (bc (H bQ1 z107) (bc (H 0x10420730a14530834b3062c93cc303 z454) Nz)))))))) (by decide +kernel)
lemma z457:V 54761045235 1073947697 (inpA 4031) 9:=H 0x18530978d1c634a7ce2c844c8d044428740b88f403 z456
lemma sol4031:root 4031:=killP (Ms:=54761045235) (Ks:=9) (by decide +kernel) z457
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z461:G 92 255 [240,17,34,136] 5:=ePV (Tz:=92) (Uz:=163) (mQ:=65535) (Gz:=32) (Iz:=32) (Lz:=[(221,5)]) (by decide +kernel) (bc (H 0x820061811c3 z19) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z465:G 683 4095 [15,3840,273,1092,2184] 5:=ePV (Tz:=683) (Uz:=3412) (mQ:=N0) (Gz:=32) (Iz:=33) (Lz:=[(119,4)]) (by decide +kernel) (bc (H 0x142186104181085183 z31) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z470:G 1350 4095 J22 6:=ePV (Tz:=1350) (Uz:=2745) (mQ:=N9) (Gz:=133152) (Iz:=141474) (Lz:=[(1904,4),(3536,4),(238,4)]) (by decide +kernel) (bc (H 0x182104281245203 z31) (bc (H 0x1821c61042812c5203 z31) (bc (H 0x1821c61c40811c5183 z31) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z473:G 5782 32767 [31,31744,1057,2114,8456,16912] 8:=ePV (Tz:=5782) (Uz:=26985) (mQ:=N45) (Gz:=N4) (Iz:=612772002) (Lz:=[(24288,6),(30624,6),(31710,6),(15855,7),(231,4)]) (by decide +kernel) (bc (H 0x1c31821412443072c6285388 z461) (bc (H bQ3 z461) (bc (H 0x1c620720524830a34b2c938c0820c30c1384 z465) (bc (H 0x1c720814520630b34c30934a z470) (bc (H 0x1c21840810851c3 z31) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z479:G 181 511 [7,448,73,292] 6:=ePV (Tz:=181) (Uz:=330) (mQ:=N1) (Gz:=2080) (Iz:=2146) (Lz:=[(27,4),(438,5)]) (by decide +kernel) (bc (H 0x1020c1104103 z6) (bc (H 0x1021061c4101085203 z19) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z482:G 10971 65535 [15,240,61440,4369,17476,34952] 9:=ePV (Tz:=10971) (Uz:=54564) (mQ:=N36) (Gz:=8521760) (Iz:=9054373) (Lz:=[(816,4),(1911,7),(48048,7),(61152,7)]) (by decide +kernel) (bc (H 0x242201144103 z6) (bc (H bQ0 z68) (bc (H 0x2451423482042413072c63433c9 z479) (bc (H 0x2451423482841813872c63433c9 z479) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z486:G 185206 N1 [31,992,1015808,33825,67650,270600,541200] 11:=ePV (Tz:=185206) (Uz:=863369) (mQ:=N24) (Gz:=N17) (Iz:=37103216932) (Lz:=[(439712,7),(14798,7),(1047583,9),(1014750,10),(710304,8),(236775,9)]) (by decide +kernel) (bc (H 0x3031c94463411c74842824483c5 z68) (bc (H 0x3031c93063411c72c22c5 z68) (bc (H 0x3083492c728638a44d48e40c3cb4cf z473) (bc (H 0x30a1c644e08244b20748f0c32c92c540d0c148c4084d0484 z482) (bc (H 0x3032813824463c44c51c9447248 z171) (bc (H 0x3083070854462844433c230b3c940a z428) Nz)))))) (by decide +kernel)
lemma z487:V 33814343680 5711421440 (inpA 3821) 11:=H 0x68d6ce64c60b70f8128537d17908947037846c26817c550854988784658a z486
lemma sol3821:root 3821:=killP (Ms:=33814343680) (Ks:=11) (by decide +kernel) z487
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z493:G 185206 N1 [31,992,31744,33825,67650,135300,541200] 10:=ePV (Tz:=185206) (Uz:=863369) (mQ:=N24) (Gz:=N4) (Iz:=562702499) (Lz:=[(642067,7),(492015,8),(951229,8),(980896,8),(1014750,9)]) (by decide +kernel) (bc (H 0x4074c93c82c4386285041283 z107) (bc (H 0x48340c3c64490c104a48744248b3c5 z84) (bc (H 0x4834cc3c64490c110a48744210b3c5 z84) (bc (H 0x4834cc3c644934138a28430744238b3c5 z84) (bc (H 0x4824044c34413462c838730520e39024f2cd40a48c48b4c9 z127) Nz))))) (by decide +kernel)
lemma z494:V 33814343680 5711421440 (inpA 3551) 10:=H 0x8537d18947908126ce64c70f60b68d7846c27c568170354988758a846508 z493
lemma sol3551:root 3551:=killP (Ms:=33814343680) (Ks:=10) (by decide +kernel) z494
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z499:G 3661 4095 [240,3840,273,546,2184] 7:=ePV (Tz:=3661) (Uz:=434) (mQ:=N9) (Gz:=32) (Iz:=34) (Lz:=[(1799,5)]) (by decide +kernel) (bc (H 0x82086004281245203 z19) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z501:G 7757 65535 [240,3840,61440,4369,8738,34952] 9:=ePV (Tz:=7757) (Uz:=57778) (mQ:=N44) (Gz:=8521760) (Iz:=8788132) (Lz:=[(20565,5),(30471,7),(56797,8),(4095,8)]) (by decide +kernel) (bc (H 0x82386184305303 z19) (bc (H 0x82388349307285246344 z77) (bc (H 0x8238b1853880c33cc3863c930a1843c7 z74) (bc (H 0x0 z499) Nz)))) (by decide +kernel)
lemma z502:V 54761045235 1073947697 (inpA 3070) 9:=H 0x10388f28740b7ce1c67ca1c48d02c844c78d405789 z501
lemma sol3070:root 3070:=killP (Ms:=54761045235) (Ks:=9) (by decide +kernel) z502
lemma z503:V 59070221815 5382079797 (inpA 3935) 10:=H 0x7ca8c98867888077942d32908128d178f5ce58b2cd50c045884041043 z228
lemma sol3935:root 3935:=killP (Ms:=59070221815) (Ks:=10) (by decide +kernel) z503
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z508:G 33 63 J10 4:=ePV (Tz:=33) (Uz:=30) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z512:G 48717 65535 J28 8:=ePV (Tz:=48717) (Uz:=16818) (mQ:=N37) (Gz:=133152) (Iz:=145635) (Lz:=[(819,5),(26118,5),(28679,5)]) (by decide +kernel) (bc (H 0x144246103205 z508) (bc (H 0x344246081383285 z54) (bc (H 0x84006341383305 z54) Nz))) (by decide +kernel)
def tc515:TreeB:=(.F 480 (.F 240 (.F 120 (.F 40 (.B (592137,4,[2304,65793,589824])) (.F 80 (.B (771,3,[514,768])) (.B (459008,3,[65792,262400])))) (.F 160 (.B (771,3,[3,257])) (.F 200 (.B (2955,5,[257,2184,2816,2944])) (.B (417792,3,[24576,278528]))))) (.F 360 (.F 280 (.B (835596,4,[49152,278532,786432])) (.F 320 (.B (978446,6,[57344,282116,559112,917504])) (.B (30471,6,[1792,4353,21765,28672])))) (.F 400 (.B (30471,6,[4353,17412,28672,30464])) (.F 440 (.B (974862,6,[57344,278532,835596,917504])) (.B (4095,6,[240,273,2184,3908])))))) (.F 720 (.F 600 (.F 520 (.B (768779,6,[2816,110849,559112,720896])) (.F 560 (.B (723723,6,[2816,526344,592137,720896])) (.B (978446,6,[57344,279556,560648,917504])))) (.F 640 (.B (594699,6,[768,69889,69889,528392,589824])) (.F 680 (.B (974862,6,[57344,557064,835596,917504])) (.B (723723,6,[2816,65793,592137,720896]))))) (.F 840 (.F 760 (.B (24590,5,[16388,24576,24582])) (.F 800 (.B (24582,3,[6,16388])) (.B (24582,3,J11)))) (.F 920 (.F 880 (.B (987135,7,[65809,266052,266228,526472,983040])) (.B (30471,6,[1792,17412,21765,28672]))) (.F 960 (.B (417824,4,[24576,278560,409600])) (.B (24658,4,[80,16384,16448,24592])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc515:yM N1 376397 tc515=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z515:G 376397 N1 [240,3840,61440,983040,69905,279620,559240] 10:=ePX (Tz:=376397) (Uz:=672178) (mQ:=N26) (Gz:=N17) (Iz:=35995933094) (Lz:=[(24582,4),(771,4),(721083,5),(1048335,9),(65535,9),(1044735,9)]) (yK (yL tc515) oc515) (by decide +kernel) (bc (H 0x81344383 z0) (bc (H 0x244203 z0) (bc (H 0x490c30060080024474c1404 z37) (bc (H 0x440434504cf40d48e2482c720528648c44b4094ca z59) (bc (H 0x0 z512) (bc (H 0x314e1d010f18d4464c840748544a4cc40b489 z123) Nz)))))) (by decide +kernel)
lemma z516:V 41886317031 5378040101 (inpA 3966) 10:=H 0x1c67d234a4ce1c42c88d47cc5d018579130948d48781338b50f z515
lemma sol3966:root 3966:=killP (Ms:=41886317031) (Ks:=10) (by decide +kernel) z516
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z518:G 987 4095 J21 7:=ePV (Tz:=987) (Uz:=3108) (mQ:=N40) (Gz:=32) (Iz:=32) (Lz:=[(3822,7)]) (by decide +kernel) (bc (H 0xc20c12c82892472c5246244 z77) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z521:G 55851 65535 J20 8:=ePV (Tz:=55851) (Uz:=9684) (mQ:=N36) (Gz:=32) (Iz:=33) (Lz:=[(57582,7)]) (by decide +kernel) (bc (H 0xc20c11891473c5386344 z77) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z524:G 909 4095 J19 7:=ePV (Tz:=909) (Uz:=3186) (mQ:=N0) (Gz:=32) (Iz:=32) (Lz:=[(511,7)]) (by decide +kernel) (bc (H 0x821481090c7 z77) Nz) (by decide +kernel)
def tc535:TreeB:=(.F 440 (.F 200 (.F 80 (.F 40 (.B (696320,3,[40960,139264])) (.B (592128,3,[65792,589824]))) (.F 120 (.B (723209,5,[65793,133376,720896])) (.F 160 (.B (16412,3,[16,16400,16404])) (.B (679944,5,[24576,139264,679936]))))) (.F 320 (.F 240 (.B (592137,4,[2304,526344,589824])) (.F 280 (.B (729096,4,[73728,139264,204800,729088])) (.B (592128,3,[2304,65792])))) (.F 360 (.B (729096,5,[73728,139264,729088])) (.F 400 (.B (45243,4,[176,8226,45073,45107])) (.B (592281,5,[144,65809,589824,589977])))))) (.F 680 (.F 560 (.F 480 (.B (3208,3,[1024,3072,3200])) (.F 520 (.B (663562,3,[8192,139266,655360])) (.B (766139,5,[110609,139442,241715,720896])))) (.F 600 (.B (975086,6,[224,41130,57344,139298])) (.F 640 (.B (24590,5,[8194,24576,24582])) (.B (974862,5,[49164,57344,139266,278532]))))) (.F 800 (.F 720 (.B (41128,5,[8224,40960,41120])) (.F 760 (.B (762042,6,[176,106512,139298,237618,720896])) (.B (184,3,[16,48,176])))) (.F 840 (.B (766139,6,[176,110609,626841,720896])) (.F 880 (.B (768779,5,[110849,139778,658186,720896])) (.B (549032,5,[8224,8352,8360,24576])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc535:yM N1 252459 tc535=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z535:G 252459 N1 [240,3840,61440,983040,69905,139810,279620] 10:=ePX (Tz:=252459) (Uz:=796116) (mQ:=N24) (Gz:=N17) (Iz:=40359307362) (Lz:=[(1044495,8),(65535,9),(975086,8),(589977,4),(41130,5),(592137,5)]) (yK (yL tc535) oc535) (by decide +kernel) (bc (H 0x4cc48b44a4093c8387346305 z518) (bc (H 0x0 z521) (bc (H 0xc31c64cc3c90c218548b3880c138444a347 z524) (bc (H 0xc21c64c4403 z31) (bc (H 0xc21c63c43c11c5343 z19) (bc (H 0xc24c62c4405203 z19) Nz)))))) (by decide +kernel)
lemma z536:V 48330365805 5379604773 (inpA 2046) 10:=H 0x1442c88d444c5d01432478535cb54f24579130984d14284681254a50e z535
lemma sol2046:root 2046:=killP (Ms:=48330365805) (Ks:=10) (by decide +kernel) z536
lemma z537:V 50478379055 5380136997 (inpA 2015) 10:=H 0x8c28467d278a80e8448488d400c0907c108581130938d5c35478d38cb50f z515
lemma sol2015:root 2015:=killP (Ms:=50478379055) (Ks:=10) (by decide +kernel) z537
lemma z539:V 238 76 J22 3:=H 0x1821c40811851c3 z31
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z540:G 333 4095 J22 7:=ePV (Tz:=333) (Uz:=3762) (mQ:=N9) (Gz:=2080) (Iz:=2275) (Lz:=[(1360,4),(238,4)]) (by decide +kernel) (bc (H 0x182101284203 z6) (bc z539 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z548:G 3661 4095 J22 7:=ePV (Tz:=3661) (Uz:=434) (mQ:=N9) (Gz:=8521760) (Iz:=9320675) (Lz:=[(119,4),(1904,4),(3536,4),(238,4)]) (by decide +kernel) (bc (H 0x182104081185 z31) (bc (H 0x182106104281205243 z31) (bc (H 0x1821061c42812052c3 z31) (bc z539 Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z550:G 915869 N1 J43 10:=ePV (Tz:=915869) (Uz:=132706) (mQ:=bQ6) (Gz:=8521760) (Iz:=9054370) (Lz:=[(984030,8),(507360,8),(980896,8),(28539,8)]) (by decide +kernel) (bc (H 0x20318c2461c90c20cb48140a4c4447 z35) (bc (H 0x20314c1861c93421853084813ca404447 z35) (bc (H 0x20314c2461c93423853084813ca4c4447 z35) (bc (H 0x2072062052480c320434b2ca34938c z548) Nz)))) (by decide +kernel)
def tc557:TreeB:=(.F 520 (.F 240 (.F 120 (.F 40 (.B (825,3,[25,33,264])) (.F 80 (.B (27456,3,[2112,8448,26624])) (.B (196800,3,[131200,196608])))) (.F 160 (.B (164000,3,J17)) (.F 200 (.B (655968,5,[131072,655392,655424])) (.B (946176,4,[135168,270336,917504]))))) (.F 360 (.F 280 (.B (20064,3,[1056,2112,19456])) (.F 320 (.B (917532,4,[131076,262152,917504])) (.B (393600,3,[131200,393216])))) (.F 440 (.F 400 (.B (657472,3,[133120,655360])) (.B (655393,3,[131073,655360]))) (.F 480 (.B (197312,5,[131200,196608,196800])) (.B (656192,5,[131072,655424,655616])))))) (.F 800 (.F 640 (.F 560 (.B (656160,5,[131072,655392,655616])) (.F 600 (.B (777952,5,[23232,67648,154752,753664])) (.B (164512,5,J31)))) (.F 720 (.F 680 (.B (754423,5,[693,32801,131223,753664])) (.B (19475,4,[19,1025,2050]))) (.F 760 (.B (20083,5,[19,1057,3171,19456])) (.B (19475,4,[1025,2050,19456]))))) (.F 920 (.F 840 (.B (20083,5,[19,2114,3171,19456])) (.F 880 (.B (679936,3,[131072,655360,663552])) (.B (657472,3,[524352,655360])))) (.F 1000 (.F 960 (.B (547,3,[2,3,33])) (.B (655393,3,[524320,655360]))) (.F 1040 (.B (950569,4,[9,131072,950272,950536])) (.B (754423,5,[32801,131223,753664,753730,753879])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc557:yM N1 907925 tc557=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z557:G 907925 N1 J16 10:=ePX (Tz:=907925) (Uz:=140650) (mQ:=N26) (Gz:=8521760) (Iz:=9054371) (Lz:=[(28539,7),(754423,8),(951229,8),(1014720,8)]) (yK (yL tc557) oc557) (by decide +kernel) (bc (H 0x24720824524304138b34c34938a z470) (bc (H 0x24318c1c910210b0052484c140a3c4447 z35) (bc (H 0x24320c1c91020cb0052484c148a3c4447 z35) (bc (H 0x24320c1861c938234b1c53084c148a404447 z35) Nz)))) (by decide +kernel)
def tc564:TreeB:=(.F 400 (.F 200 (.F 80 (.F 40 (.B (2496,3,[256,2176,2304])) (.B (20560,3,[16448,20480]))) (.F 120 (.B (864,3,[256,544,768])) (.F 160 (.B (20560,3,[80,4112])) (.B (56784,5,[3328,4368,39312,53248]))))) (.F 280 (.F 240 (.B (1799,4,[7,257,514])) (.B (202,3,[2,10,136]))) (.F 320 (.B (30576,5,[1792,4368,13104,28672])) (.F 360 (.B (30576,5,[1792,4368,8736,28672,28944])) (.B (202,3,[2,10,138])))))) (.F 600 (.F 480 (.F 440 (.B (4095,6,[15,273,546,2184,3840])) (.B (61695,5,[15,85,4113,61576]))) (.F 520 (.B (28791,5,[4113,4119,8226,28679])) (.F 560 (.B (61695,6,[15,4113,32904,61610])) (.B (55760,6,[2304,4368,39312,53248]))))) (.F 720 (.F 640 (.B (61695,5,[15,4113,32904,61474,61627])) (.F 680 (.B (21344,5,[4352,4864,4896,20480])) (.B (4315,4,[11,200,4098,4113,4179])))) (.F 760 (.B (61695,5,[15,4113,57582,61576,61610])) (.F 800 (.B (28791,6,[7,4113,8226,28679])) (.B (4095,6,[15,546,2184,2457,3857])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc564:yM 65535 7757 tc564=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z564:G 7757 65535 [15,3840,61440,4369,8738,34952] 9:=ePX (Tz:=7757) (Uz:=57778) (mQ:=N44) (Gz:=133152) (Iz:=137317) (Lz:=[(20560,4),(61695,8),(4095,8)]) (yK (yL tc564) oc564) (by decide +kernel) (bc (H 0x182101384303 z6) (bc (H 0x38b34a3cc309 z540) (bc (H 0x0 z548) Nz))) (by decide +kernel)
def tc566:TreeB:=(.F 320 (.F 160 (.F 80 (.F 40 (.B (285213760,3,[16777280,285212672])) (.B (285282304,3,[69632,16781312]))) (.F 120 (.B (285213760,3,[1088,16777280])) (.B (1311040,3,[1048832,1310720])))) (.F 240 (.F 200 (.B (1311040,3,[262208,1310720])) (.B (9439488,3,[1048832,9437184]))) (.F 280 (.B (285282304,3,[16781312,285212672])) (.B (285213760,3,[268436480,285212672]))))) (.F 480 (.F 400 (.F 360 (.B (353633344,6,[263232,1310720,17039424,68157440])) (.B (72615253,4,[262209,5505024,68157717]))) (.F 440 (.B (1396736,5,[1064960,1310720,1331200])) (.B (13897077,6,[1311093,9439541,13893632])))) (.F 560 (.F 520 (.B (357827648,6,[5505024,17039424,289670208,353370112])) (.B (357831744,7,[5505024,17043520,68161536,353374208]))) (.F 600 (.B (6125015,7,[532610,1065239,1143063,1331543,6029312])) (.B (285283392,5,[69632,16781376,285282304]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc566:yM N3 99575093 tc566=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z566:G 99575093 N3 [63,258048,16515072,1056964608,17043521,34087042,N6,136348168,N4] 13:=ePX (Tz:=99575093) (Uz:=974166730) (mQ:=N64) (Gz:=N23) (Iz:=2442268399781) (Lz:=[(855641331,8),(14646775,11),(357827904,8),(8255455,11),(16510910,11),(16244605,11),(855850227,10)]) (yK (yL tc566) oc566) (by decide +kernel) (bc (H 0x2871c62c828570b64a74c609703744 z540) (bc (H 0x2891c71c62ca28810428540e40c30b44f44d5934d15905d4512 z550) (bc (H bQ10 z171) (bc (H 0x28a2891c71c628840f3ce3cc30b40d594553591550512 z557) (bc (H 0x28a2871c92c61140d10532d00920c52c234408138358f54c5cb50d z222) (bc (H 0x28a2872892c62884143d13134503920c20042c158f54c30e5cb50d z222) (bc (H 0x28770f10340b1c664e64a2c87502c444c40560d609 z564) Nz))))))) (by decide +kernel)
lemma z567:V 67662512127 5384398133 (inpA 3053) 13:=H 0x89d85c7da8de79981b z566
lemma sol3053:root 3053:=killP (Ms:=67662512127) (Ks:=13) (by decide +kernel) z567
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z580:G 376525 N1 [15,3840,61440,983040,139810,279620,559240] 10:=ePV (Tz:=376525) (Uz:=672050) (mQ:=N60) (Gz:=N4) (Iz:=562706854) (Lz:=[(20560,4),(589968,4),(723888,7),(30583,8),(1044735,9)]) (by decide +kernel) (bc (H 0x102181304383 z0) (bc (H 0x1021c14044c3 z0) (bc (H 0x1032024012454441c92c84c7 z27) (bc (H 0x10320c006309044347342388 z84) (bc (H bQ24 z512) Nz))))) (by decide +kernel)
theorem expandV (f:Nat → List W → Bool) (yV Tz Uz mQ Gz k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW Tz s.ws) = true)
    (h2:(L.flatMap (kidsL yV mQ Gz (k + 2))).all
      (fun (s:St) => !yN f yV Tz Uz mQ Gz (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !yN f yV Tz Uz mQ Gz (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (stepF yV Tz mQ Gz (k + 2) (yN f yV Tz Uz mQ Gz (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !stepF yV Tz mQ Gz (k+2) (yN f yV Tz Uz mQ Gz (k+2)) s.ls s.pz s.ws=true
  rw [stepF_eq]
  have hng:isGoalW Tz s.ws = false:=by simpa using List.all_eq_true.mp h1 s hs
  rw [hng,Bool.false_or,Bool.not_eq_true']
  cases h:(kidsL yV mQ Gz (k + 2) s).any (fun c => yN f yV Tz Uz mQ Gz (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL yV mQ Gz (k + 2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
lemma glueSlice {α:Type} {xs:List α} {p:α → Bool} {n d:Nat}
 (x:((xs.drop d).take n).all p=true) (y:(xs.drop (d+n)).all p=true):
 (xs.drop d).all p=true:=by
 rw [←List.take_append_drop n (xs.drop d),List.all_append,x,List.drop_drop,y];rfl
namespace Layer582
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 26)) l
def yBv (rep mask p q r s t u hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 25))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor (Nat.sub hi (Nat.xor v u)) (Nat.lor flat a))))) 20)
def yDv (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def yCv (rep mask p q r s t u lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (yDv (yBv rep mask p q r s t u (Nat.shiftLeft rep 25)) ws))
def yL (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>stT (col 5) fun u=>
 stT (packC (fun b=>b.2.1) a) fun k=>yCv rep m p q r s t u k
lemma yO {t u:TreeB} {a:Nat} (x:yM N8 6158749 t=true) (y:yM N8 6158749 u=true):
 yM N8 6158749 (.F a t u)=true:=by rw [yM,x,y];rfl
def stg0:TreeB:=(.F 78 (.F 26 (.B (164000,3,J17)) (.F 52 (.B (144384,3,[135168,139264])) (.B (22730400,6,[21504,575008,688128,17318400,22155392])))) (.F 130 (.F 104 (.B (229600,5,[65600,196800,229376])) (.B (710304,6,[135296,541184,688128,688800]))) (.F 156 (.B (3075,3,[3,2050])) (.B (164000,3,[32800,163840])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg0:yM N8 6158749 stg0=true:=by decide +kernel
def stg7:TreeB:=(.F 260 (.F 208 (.B (22708896,6,[4325504,17302016,22020096,22708224])) (.F 234 (.B (9446688,5,[9216,8397056,9446400])) (.B (229607,6,[65602,131204,229376,229383])))) (.F 312 (.F 286 (.B (169120,5,[5120,135296,168960])) (.B (3075,3,[2050,3072]))) (.F 338 (.B (17843200,3,[16793600,17825792])) (.B (12747176,6,[163840,8388872,12582912,12714120])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg7:yM N8 6158749 stg7=true:=by decide +kernel
def stg14:TreeB:=(.F 442 (.F 390 (.B (19943027,7,[19,2099266,N7,19922944,19942400])) (.F 416 (.B (6488064,3,[196608,2162688])) (.B (9437472,3,[8388864,9437184])))) (.F 494 (.F 468 (.B (673408,5,[17408,131200,655360,672256])) (.B (492015,6,[15,65602,131204,491784]))) (.F 520 (.B (22730400,7,[21504,688128,4329600,17318400,22020096])) (.B (11862080,4,[2162752,8716288,11534336])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg14:yM N8 6158749 stg14=true:=by decide +kernel
def stg21:TreeB:=(.F 624 (.F 572 (.B (164001,5,J31)) (.F 598 (.B (185856,5,[16896,135168,152576,163840])) (.B (17843200,3,[17408,16793600])))) (.F 676 (.F 650 (.B (11545611,6,[11,2099202,8396808,11534336])) (.B (12976512,4,[393216,4325504,12582912]))) (.F 702 (.B (229383,4,[65538,131076,229376])) (.B (26214688,5,[16777216,17825824,26214400])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg21:yM N8 6158749 stg21=true:=by decide +kernel
def stg28:TreeB:=(.F 806 (.F 754 (.B (19943027,7,[19,19456,20083,2099266,N7,19922944])) (.F 780 (.B (9437483,6,[2,11,8388872,9437195])) (.B (492015,6,[15,65602,131215,491784])))) (.F 858 (.F 832 (.B (19943027,7,[19,19456,2099266,16794131,19922944])) (.B (24141559,6,[2099266,N7,24121476,24121495,24140932]))) (.F 884 (.B (168960,3,[33792,163840])) (.B (492000,6,[65600,131200,328000,491520])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg28:yM N8 6158749 stg28=true:=by decide +kernel
def stg35:TreeB:=(.F 988 (.F 936 (.B (26804786,6,[18,65538,8978432,25756178,26214400])) (.F 962 (.B (168960,3,[5120,135168])) (.B (12747172,6,[163840,8388868,12582912,12714116])))) (.F 1040 (.F 1014 (.B (688800,5,[524800,656000,688128])) (.B (229607,6,[65602,65607,131204,229376]))) (.F 1066 (.B (29197152,5,[2162752,11370816,26051328,28311552])) (.B (21627520,5,[4325504,20971520,21626880])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg35:yM N8 6158749 stg35=true:=by decide +kernel
def stg42:TreeB:=(.F 1170 (.F 1118 (.B (19942992,6,[19456,2099264,N7,19922944,19925072])) (.F 1144 (.B (19943027,6,[19456,20064,2099266,N7,19922944])) (.B (2104320,3,[2099200,2101248])))) (.F 1222 (.F 1196 (.B (19942400,5,[19456,16793600,17843200,19922944])) (.B (169125,6,[5120,5125,135300,163840]))) (.F 1248 (.B (1212576,5,J31)) (.B (19943027,7,[19456,2099266,N7,19922944,19943008])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg42:yM N8 6158749 stg42=true:=by decide +kernel
def stg49:TreeB:=(.F 1378 (.F 1326 (.F 1300 (.B (13009312,6,[425984,8651008,12582912,12976512])) (.B (15007785,6,[2162688,8716296,14745600,14745609]))) (.F 1352 (.B (19987,5,[19,531,2050,16912])) (.B (30439357,6,[29696,8397064,N7,30412957,30438532])))) (.F 1430 (.F 1404 (.B (507375,7,[15,15360,135300,499976,502090])) (.B (12976512,4,[393216,8651008,12582912]))) (.F 1456 (.B (24117463,3,[16777232,18874450,24117380])) (.B (12596233,5,[13312,8396808,12587008])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg49:yM N8 6158749 stg49=true:=by decide +kernel
def stg57:TreeB:=(.F 1560 (.F 1508 (.B (19942419,6,[19,2099202,16793616,19922963])) (.F 1534 (.B (7569408,4,[2162688,4325376,7340032])) (.B (19943027,7,[19,19456,N7,17843761,19922944])))) (.F 1612 (.F 1586 (.B (6495296,5,[7168,196608,2164800,6426624])) (.B (11545611,6,[2099202,8396808,11534336,11534347]))) (.F 1638 (.B (13107712,3,[8912896,8913408,12582912])) (.B (19943027,7,[19,2099266,16794131,19922944,19942400])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg57:yM N8 6158749 stg57=true:=by decide +kernel
def stg64:TreeB:=(.F 1742 (.F 1690 (.B (14057901,6,[425984,4325508,8651021,13631488])) (.F 1716 (.B (656051,6,[19,131200,655360,655888,655890])) (.B (229607,6,[7,65602,98403,229376])))) (.F 1794 (.F 1768 (.B (14057901,6,[425984,4325517,8651016,13631488])) (.B (229543,7,[7,65538,131204,229383]))) (.F 1820 (.B (27060000,5,[25600,845600,9216256,26010368])) (.B (19943027,7,[19,2099266,N7,19922944,19923571])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg64:yM N8 6158749 stg64=true:=by decide +kernel
def stg71:TreeB:=(.F 1924 (.F 1872 (.B (236775,6,[7168,67650,101472,229376])) (.F 1898 (.B (29197179,7,[27,2162754,9273608,19464786,28311552])) (.B (20083,4,[2114,2131,16912,19456])))) (.F 1976 (.F 1950 (.B (655523,5,[131200,655360,655362,655363])) (.B (393385,4,[131200,262176,393224]))) (.F 2002 (.B (232675,7,[3,3072,67650,101475,131200,229376])) (.B (507360,6,[67648,202944,499968,507136])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg71:yM N8 6158749 stg71=true:=by decide +kernel
def stg78:TreeB:=(.F 2132 (.F 2080 (.F 2054 (.B (26240800,6,[25600,8397056,9446688,26214400])) (.B (26240800,6,[25600,26400,8397056,16794112]))) (.F 2106 (.B (19943025,7,[19456,2099264,2099281,N7,19922944])) (.B (14057888,6,[416,4325504,8651008,13631488])))) (.F 2184 (.F 2158 (.B (24141559,7,[23552,2099266,N7,24117271,24121476])) (.B (507375,7,[15360,67650,135300,135311,499976]))) (.F 2210 (.B (19943027,7,[19,19475,2099266,N7,19922944])) (.B (11895147,5,[11,8749320,10846538,11534347])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg78:yM N8 6158749 stg78=true:=by decide +kernel
def stg86:TreeB:=(.F 2314 (.F 2262 (.B (14057901,6,[425984,4325517,12976525,13631488])) (.F 2288 (.B (11862051,6,[2162690,8716288,8716291,11599874])) (.B (164000,3,[160,131200])))) (.F 2366 (.F 2340 (.B (26739314,6,[18,8912896,8912962,25690706,26214400])) (.B (17843761,5,[17408,N7,17825792,17843744]))) (.F 2392 (.B (913275,5,[27648,67650,893211,910104])) (.B (12648491,5,[65538,8454152,12582912,12582923])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg86:yM N8 6158749 stg86=true:=by decide +kernel
def stg93:TreeB:=(.F 2496 (.F 2444 (.B (9470240,5,[8388864,9437184,9437472])) (.F 2470 (.B (458981,6,[65600,131204,458752,458821])) (.B (393387,5,[11,131200,393224,393226])))) (.F 2548 (.F 2522 (.B (19943027,7,[19,19456,2099266,3148899,19922944])) (.B (507360,5,[15360,135296,499968,502080]))) (.F 2574 (.B (29197179,6,[27,9273608,11370826,19464786,28311552])) (.B (19943027,6,[19,19456,3148899,18893394,19922944])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg93:yM N8 6158749 stg93=true:=by decide +kernel
def stg100:TreeB:=(.F 2678 (.F 2626 (.B (19943027,7,[19456,19475,2099266,N7,19922944])) (.F 2652 (.B (29687840,5,[8716288,16842752,25493504,29425664])) (.B (507151,6,[15,15360,67586,135172,499976])))) (.F 2730 (.F 2704 (.B (980896,5,[5280,29696,135296,958720])) (.B (31359904,6,[950272,17302016,25953024,30539904]))) (.F 2756 (.B (22044407,6,[23,2114,23552,N7,22024324])) (.B (7576800,6,[98400,229376,2164800,7475328])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg100:yM N8 6158749 stg100=true:=by decide +kernel
def stg107:TreeB:=(.F 2886 (.F 2834 (.F 2808 (.B (29224827,7,[27,2164802,9301256,28175194,28311552])) (.B (33554400,5,[31744,9412864,19483200,27461696,32641152]))) (.F 2860 (.B (17843762,6,[2,18,17408,16794130,17825792])) (.B (20991506,6,[2050,19456,19986,N7,20971538])))) (.F 2938 (.F 2912 (.B (492015,6,[65602,196806,491784,491791])) (.B (913275,5,[27,27648,895306,910104]))) (.F 2964 (.B (544275,6,[19,2050,19456,19987,541200])) (.B (15289856,5,[19456,2164736,4736512,8978432,8995328,14680064])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg107:yM N8 6158749 stg107=true:=by decide +kernel
def tc582:TreeB:=(.F 1482 (.F 728 (.F 364 (.F 182 stg0 stg7) (.F 546 stg14 stg21)) (.F 1092 (.F 910 stg28 stg35) (.F 1274 stg42 stg49))) (.F 2236 (.F 1846 (.F 1664 stg57 stg64) (.F 2028 stg71 stg78)) (.F 2600 (.F 2418 stg86 stg93) (.F 2782 stg100 stg107))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc582:yM N8 6158749 tc582=true:=(yO (a:=1482) (yO (a:=728) (yO (a:=364) (yO (a:=182) ostg0 ostg7) (yO (a:=546) ostg14 ostg21)) (yO (a:=1092) (yO (a:=910) ostg28 ostg35) (yO (a:=1274) ostg42 ostg49))) (yO (a:=2236) (yO (a:=1846) (yO (a:=1664) ostg57 ostg64) (yO (a:=2028) ostg71 ostg78)) (yO (a:=2600) (yO (a:=2418) ostg86 ostg93) (yO (a:=2782) ostg100 ostg107))))
abbrev coreR:List St:=(((yA N8 6158749 [(26240800,7),(11545952,7),(236775,8),(16220655,9),(24895223,11),(19943027,8),(28340091,10),(16236015,11)] J44).sublists.filter (okRoot N57 N46 147511214754149 12)).map (fun l=>⟨0,Nat.sub 147511214754149 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL N8 N57 N46 11)
abbrev funR (i:Nat) (z:St):Bool:= !yN (speedB tc582 (yL tc582)) N8 6158749 27395682 N57 N46 i z.ls z.pz z.ws
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 10).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece10:((kidsR.drop 10).take 9).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece19:((kidsR.drop 19).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece20:(kidsR.drop 20).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 12)=true:=expandV (speedB tc582 (yL tc582)) N8 6158749 27395682 N57 N46 9 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 11) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=10) piece10 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=19) piece19 piece20)))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z582:G 6158749 N8 J44 12:=ePX (Tz:=6158749) (Uz:=27395682) (mQ:=N57) (Gz:=N46) (Iz:=147511214754149) (Lz:=[(26240800,7),(11545952,7),(236775,8),(16220655,9),(24895223,11),(19943027,8),(28340091,10),(16236015,11)]) (yK (yL tc582) oc582) (by decide +kernel) (bc (H bQ2 z27) (bc (H 0x1432825011862c55443485c7 z27) (bc (H 0x14328c0063c918128a0444071c230b405448 z84) (bc (H 0x1425015043c318654518840720a5c950c48b40e58d44f z512) (bc (H bQ31 z400) (bc (H 0x28950c00318450754a04154538860b542 z191) (bc (H 0x14828c51000418528954d04124738b60f24360634a5ce z193) (bc (H 0x1452895113cd1862ca55250e28850c5d449028748b59354f z580) Nz)))))))) wholer
end Layer582
open Layer582 (z582)
lemma z583:V 59070447095 5382300981 (inpA 4013) 12:=H 0x18630b7954901c734c7d64d134a44f8d91c55d43095ce8981c459330844d817792 z582
lemma sol4013:root 4013:=killP (Ms:=59070447095) (Ks:=12) (by decide +kernel) z583
namespace Layer584
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 17)) l
def yBv (rep mask p q r s t u hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 16))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor (Nat.sub hi (Nat.xor v u)) (Nat.lor flat a))))) 11)
def yDv (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def yCv (rep mask p q r s t u lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (yDv (yBv rep mask p q r s t u (Nat.shiftLeft rep 16)) ws))
def yL (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>stT (col 5) fun u=>
 stT (packC (fun b=>b.2.1) a) fun k=>yCv rep m p q r s t u k
lemma yO {t u:TreeB} {a:Nat} (x:yM 65535 15846 t=true) (y:yM 65535 15846 u=true):
 yM 65535 15846 (.F a t u)=true:=by rw [yM,x,y];rfl
def stg0:TreeB:=(.F 68 (.F 34 (.F 17 (.B (2570,3,[514,2560])) (.B (37008,3,[4112,36864]))) (.F 51 (.B (20485,3,[4097,20480])) (.B (60942,6,[3584,8706,26118,57344])))) (.F 102 (.F 85 (.B (26118,4,[1536,8706,24576])) (.B (20636,5,[144,4112,4240,16388,20480]))) (.F 119 (.B (3002,6,[272,546,2816,2992])) (.F 136 (.B (20636,5,[144,4112,20480,20484])) (.B (37008,3,[144,4112]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg0:yM 65535 15846 stg0=true:=by decide +kernel
def stg9:TreeB:=(.F 221 (.F 187 (.F 170 (.B (2992,4,[272,544,2816])) (.B (60942,6,[3584,8706,17412,60928]))) (.F 204 (.B (43530,5,[8706,40960,43520])) (.B (47619,6,[2560,8706,43522,45056])))) (.F 255 (.F 238 (.B (39833,6,[512,656,2816,4369,36864])) (.B (53469,5,[208,16452,49356,53248]))) (.F 272 (.B (53405,6,[144,4113,37017,53248])) (.F 289 (.B (20485,3,[16388,20480])) (.B (61967,6,[512,4097,8706,16900,61440]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg9:yM 65535 15846 stg9=true:=by decide +kernel
def stg18:TreeB:=(.F 374 (.F 340 (.F 323 (.B (53469,5,[208,221,4113,16452])) (.B (47617,5,[2560,4097,8704,45568]))) (.F 357 (.B (53469,4,[4113,36873,53248])) (.B (43534,5,[2560,8706,40960,43524])))) (.F 408 (.F 391 (.B (26118,4,[1536,17412,24576])) (.B (2570,3,[10,514]))) (.F 425 (.B (2714,5,[514,2560,2576,2704])) (.F 442 (.B (43520,3,[512,8704,40960])) (.B (60942,6,[3584,8706,57344,58372]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg18:yM 65535 15846 stg18=true:=by decide +kernel
def stg27:TreeB:=(.F 527 (.F 493 (.F 476 (.B (47883,5,[2313,2816,4353,8706])) (.B (37635,5,[514,768,4865,36864]))) (.F 510 (.B (53469,6,[208,4113,16452,53456])) (.B (771,3,[514,768,769])))) (.F 561 (.F 544 (.B (26116,5,[1536,8704,26112])) (.B (954,6,[176,546,768,818]))) (.F 578 (.B (60942,6,[3584,17412,26118,57344])) (.F 595 (.B (59916,6,[2560,8704,18948,59904])) (.B (43520,3,[2560,8704,41472]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg27:yM 65535 15846 stg27=true:=by decide +kernel
def stg36:TreeB:=(.F 680 (.F 646 (.F 629 (.B (39683,6,[514,2816,2819,4353])) (.B (3000,5,[272,544,944,2816]))) (.F 663 (.B (53469,4,[221,4113,16596])) (.B (2992,4,[176,272,544])))) (.F 714 (.F 697 (.B (2746,6,[16,176,186,546])) (.B (53469,4,[16596,49356,53248]))) (.F 731 (.B (26112,3,J12)) (.F 748 (.B (27148,5,[2560,8704,25088,25092])) (.B (18958,6,[2560,16384,16388,18444]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg36:yM 65535 15846 stg36=true:=by decide +kernel
def stg45:TreeB:=(.F 833 (.F 799 (.F 782 (.B (3002,6,[176,272,546,2992])) (.B (37008,3,[32896,36864]))) (.F 816 (.B (53469,6,[4113,16452,53248,53261])) (.B (44558,6,[3584,8706,40960,42502])))) (.F 867 (.F 850 (.B (61166,6,[3584,8930,17476,57344])) (.B (56847,7,[514,3584,4097,17412,53248]))) (.F 884 (.B (3994,6,[272,514,1168,3840])) (.F 901 (.B (61597,6,[4113,8336,16388,61440,61584])) (.B (4095,6,[240,273,546,3908]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg45:yM 65535 15846 stg45=true:=by decide +kernel
def stg54:TreeB:=(.F 986 (.F 952 (.F 935 (.B (2698,5,[514,2560,2570])) (.B (771,3,[257,768]))) (.F 969 (.B (27182,6,[2560,8738,8738,16420,24576])) (.B (3003,6,[273,433,546,2816])))) (.F 1020 (.F 1003 (.B (55705,6,[144,4369,16384,18688,53248])) (.B (2570,3,[2056,2560]))) (.F 1037 (.B (39321,5,[144,4369,36864,39168])) (.F 1054 (.B (2744,5,[16,184,544,688])) (.B (43534,5,[2560,8706,40964,41474]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg54:yM 65535 15846 stg54=true:=by decide +kernel
def stg63:TreeB:=(.F 1156 (.F 1105 (.F 1088 (.B (48059,7,[176,2816,4369,8738,45056])) (.B (2574,5,[514,2560,2570]))) (.F 1122 (.B (60942,6,[8706,17412,57344,57358])) (.F 1139 (.B (43690,6,[2560,8738,40960,41120])) (.B (54681,6,[144,4369,17664,21777,53248]))))) (.F 1190 (.F 1173 (.B (18954,5,[16384,18440,18944])) (.B (20485,3,[5,4097]))) (.F 1207 (.B (53469,5,[4113,53248,53316,53456])) (.F 1224 (.B (3855,6,[257,514,1285,3840])) (.B (27568,6,[272,2816,8736,24576]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg63:yM 65535 15846 stg63=true:=by decide +kernel
def stg73:TreeB:=(.F 1309 (.F 1275 (.F 1258 (.B (48059,6,[2457,2816,4369,8882,45602])) (.B (47883,5,[2816,8706,40970,45056]))) (.F 1292 (.B (53661,6,[144,4369,4369,16644,53248])) (.B (3003,6,[176,273,2457,2816])))) (.F 1343 (.F 1326 (.B (28700,5,[4112,8208,24596,28672])) (.B (53469,5,[153,208,4113,53248]))) (.F 1360 (.B (56797,6,[4369,17620,19780,53248])) (.F 1377 (.B (53456,5,[208,16448,20560])) (.B (2865,4,[273,560,2816]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg73:yM 65535 15846 stg73=true:=by decide +kernel
def stg82:TreeB:=(.F 1462 (.F 1428 (.F 1411 (.B (20560,3,[4112,20480])) (.B (20632,4,[4112,16528,20480]))) (.F 1445 (.B (816,3,[272,768])) (.B (20636,5,[144,4112,16532,20624])))) (.F 1496 (.F 1479 (.B (20700,6,[208,16452,20480,20564])) (.B (61597,6,[144,4113,8336,16388,61440]))) (.F 1513 (.B (47883,5,[2313,2816,8706,43530])) (.F 1530 (.B (944,5,[544,768,816])) (.B (2970,5,[400,514,2816,2832]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg82:yM 65535 15846 stg82=true:=by decide +kernel
def stg91:TreeB:=(.F 1615 (.F 1581 (.F 1564 (.B (53469,5,[4113,4305,20565,53248])) (.B (4095,5,[273,546,754,3908]))) (.F 1598 (.B (45873,5,[768,4369,8752,45056])) (.B (53469,5,[4113,16452,49164,53248])))) (.F 1649 (.F 1632 (.B (45827,4,[768,4353,8962,45056])) (.B (3738,5,[514,1168,3584,3600]))) (.F 1666 (.B (3003,6,[546,690,819,2816])) (.F 1683 (.B (45977,6,[144,409,768,4369,13073])) (.B (2831,6,[257,514,2816,2821]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg91:yM 65535 15846 stg91=true:=by decide +kernel
def stg100:TreeB:=(.F 1768 (.F 1734 (.F 1717 (.B (2827,5,[257,771,2816,2817])) (.B (3003,5,[176,273,546,2816,2850]))) (.F 1751 (.B (2778,6,[16,208,722,2624])) (.B (56797,5,[4369,19780,19924,53248])))) (.F 1802 (.F 1785 (.B (61695,6,[4113,8434,16628,61440])) (.B (56797,5,[3549,4369,19780,19924]))) (.F 1819 (.B (48059,6,[2816,4369,8738,39177,45056])) (.F 1836 (.B (61455,5,[4097,16388,53261,61440])) (.B (65295,6,[15,7937,8706,17412,61440]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg100:yM 65535 15846 stg100=true:=by decide +kernel
def stg109:TreeB:=(.F 1921 (.F 1887 (.F 1870 (.B (53469,5,[4305,16452,20565,53248])) (.B (16560,3,[48,16416]))) (.F 1904 (.B (24732,4,[16,8336,16388,24576])) (.B (61455,5,[4097,12291,16388,61440])))) (.F 1955 (.F 1938 (.B (65295,6,[7937,8706,17412,28422,61440])) (.B (48059,6,[176,2816,4369,11042,45602,45875]))) (.F 1972 (.B (45825,3,[4353,8960,45056])) (.F 1989 (.B (60942,5,[14,3584,8706,58372])) (.B (48059,7,[2816,2992,8738,43690,45056]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg109:yM 65535 15846 stg109=true:=by decide +kernel
def stg118:TreeB:=(.F 2074 (.F 2040 (.F 2023 (.B (65295,7,[3840,7937,8706,17412,61440])) (.B (65295,6,[4353,8706,45067,61440]))) (.F 2057 (.B (53469,6,[208,4112,16452,53456])) (.B (37020,4,[144,4112,36868,36880])))) (.F 2108 (.F 2091 (.B (45243,5,[176,4113,37017,45056])) (.B (45825,3,[768,4353,8704,45056]))) (.F 2125 (.B (48059,6,[2816,4369,13235,45602])) (.F 2142 (.B (60942,5,[512,3584,8706,17412,57344])) (.B (53464,6,[16448,16592,20560,53248]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg118:yM 65535 15846 stg118=true:=by decide +kernel
def stg127:TreeB:=(.F 2227 (.F 2193 (.F 2176 (.B (3002,6,[432,546,818,2816])) (.B (819,5,[48,273,546,816]))) (.F 2210 (.B (54545,5,[4369,17424,17680,53248])) (.B (61439,7,[240,273,3840,8738,17476,57890])))) (.F 2261 (.F 2244 (.B (3002,6,[272,818,2816,2992])) (.B (65295,7,[3840,3855,4353,8706,26118]))) (.F 2278 (.B (4095,6,[240,273,546,1638,3840])) (.F 2295 (.B (65295,7,[3840,7937,17412,26118,61440])) (.B (56797,5,[7441,17620,19780,53248]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg127:yM 65535 15846 stg127=true:=by decide +kernel
def stg136:TreeB:=(.F 2397 (.F 2346 (.F 2329 (.B (61439,7,[240,3840,3857,8738,17476,57344])) (.B (48059,6,[2457,2816,4369,4529,8738]))) (.F 2363 (.B (65295,7,[15,3840,4353,8706,17412])) (.F 2380 (.B (65039,7,[7681,8706,11778,17412,61440])) (.B (56797,5,[208,4369,19924,53248]))))) (.F 2431 (.F 2414 (.B (61695,6,[16,4113,8434,16452,61440])) (.B (3003,4,[176,546,2833,2850]))) (.F 2448 (.B (56797,5,[4369,4561,16384,19780,53248])) (.F 2465 (.B (56797,6,[208,3536,4369,17476,53248])) (.B (47883,6,[2816,2827,6913,8706]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg136:yM 65535 15846 stg136=true:=by decide +kernel
def tc584:TreeB:=(.F 1241 (.F 612 (.F 306 (.F 153 stg0 stg9) (.F 459 stg18 stg27)) (.F 918 (.F 765 stg36 stg45) (.F 1071 stg54 stg63))) (.F 1853 (.F 1547 (.F 1394 stg73 stg82) (.F 1700 stg91 stg100)) (.F 2159 (.F 2006 stg109 stg118) (.F 2312 stg127 stg136))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc584:yM 65535 15846 tc584=true:=(yO (a:=1241) (yO (a:=612) (yO (a:=306) (yO (a:=153) ostg0 ostg9) (yO (a:=459) ostg18 ostg27)) (yO (a:=918) (yO (a:=765) ostg36 ostg45) (yO (a:=1071) ostg54 ostg63))) (yO (a:=1853) (yO (a:=1547) (yO (a:=1394) ostg73 ostg82) (yO (a:=1700) ostg91 ostg100)) (yO (a:=2159) (yO (a:=2006) ostg109 ostg118) (yO (a:=2312) ostg127 ostg136))))
abbrev coreR:List St:=(((yA 65535 15846 [(53469,6)] J20).sublists.filter (okRoot N37 32 36 10)).map (fun l=>⟨0,Nat.sub 36 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL 65535 N37 32 9)
abbrev funR (i:Nat) (z:St):Bool:= !yN (speedB tc584 (yL tc584)) 65535 15846 49689 N37 32 i z.ls z.pz z.ws
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 10).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece10:((kidsR.drop 10).take 2).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece12:((kidsR.drop 12).take 3).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece15:((kidsR.drop 15).take 8).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece23:((kidsR.drop 23).take 1).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece24:((kidsR.drop 24).take 4).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece28:((kidsR.drop 28).take 7).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece35:((kidsR.drop 35).take 11).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece46:(kidsR.drop 46).all (funR 9)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 10)=true:=expandV (speedB tc584 (yL tc584)) 65535 15846 49689 N37 32 7 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 9) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 9) (d:=10) piece10 (glueSlice (xs:=kidsR) (p:=funR 9) (d:=12) piece12 (glueSlice (xs:=kidsR) (p:=funR 9) (d:=15) piece15 (glueSlice (xs:=kidsR) (p:=funR 9) (d:=23) piece23 (glueSlice (xs:=kidsR) (p:=funR 9) (d:=24) piece24 (glueSlice (xs:=kidsR) (p:=funR 9) (d:=28) piece28 (glueSlice (xs:=kidsR) (p:=funR 9) (d:=35) piece35 piece46))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z584:G 15846 65535 J20 10:=ePX (Tz:=15846) (Uz:=49689) (mQ:=N37) (Gz:=32) (Iz:=36) (Lz:=[(53469,6)]) (yK (yL tc584) oc584) (by decide +kernel) (bc (H 0xc90080873c33023813863c4 z98) Nz) wholer
end Layer584
open Layer584 (z584)
lemma z585:V 56922430784 5381768448 (inpA 2029) 10:=H 0x2c41812832028d078d88f80e4487854078865cc48958b50a z584
lemma sol2029:root 2029:=killP (Ms:=56922430784) (Ks:=10) (by decide +kernel) z585
lemma z586:V 24702186944 5373781248 (inpA 3949) 10:=H 0x1c41812832027d078d88f80e8087854078864cc48958b50a z584
lemma sol3949:root 3949:=killP (Ms:=24702186944) (Ks:=10) (by decide +kernel) z586
abbrev us3565:List Nat:=[4329327034431,4329327292416,16515072,N49,N33,N42,N34,N43,N23]
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z594:G 98 255 [195,240,170] 6:=ePV (Tz:=98) (Uz:=157) (mQ:=32767) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z595:V 3510 1284 J7 6:=H 0x1032870411c51442c82c2206 z594
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z596:G 1285 4095 J7 7:=ePV (Tz:=1285) (Uz:=2810) (mQ:=N40) (Gz:=32) (Iz:=32) (Lz:=[(3510,7)]) (by decide +kernel) (bc z595 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z602:G 3333 4095 J7 7:=ePV (Tz:=3333) (Uz:=762) (mQ:=N9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z610:G 1357 4095 J7 7:=ePV (Tz:=1357) (Uz:=2738) (mQ:=N0) (Gz:=32) (Iz:=32) (Lz:=[(3510,7)]) (by decide +kernel) (bc z595 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z612:G 9 15 [15,12,5] 3:=ePV (Tz:=9) (Uz:=6) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z614:G 37 63 [51,60,21] 4:=ePV (Tz:=37) (Uz:=26) (mQ:=511) (Gz:=32) (Iz:=32) (Lz:=[(51,4)]) (by decide +kernel) (bc (H 0x144103 z612) Nz) (by decide +kernel)
lemma z617:V 1560 1032 J13 3:=H 0x1020c1284243 z0
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z623:G 3405 4095 J7 7:=ePV (Tz:=3405) (Uz:=690) (mQ:=N9) (Gz:=32) (Iz:=34) (Lz:=[(1731,5)]) (by decide +kernel) (bc (H 0x2861c4245183 z614) Nz) (by decide +kernel)
lemma z638:V N14 101089600 J0 7:=H 0x1c314c2061896c164a7046874423cb485408 z84
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z642:G 37 255 [195,204,48,85] 5:=ePV (Tz:=37) (Uz:=218) (mQ:=32767) (Gz:=32) (Iz:=33) (Lz:=[(51,4)]) (by decide +kernel) (bc (H 0x43144102 z103) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z646:G 183 255 [195,240,85,170] 5:=ePV (Tz:=183) (Uz:=72) (mQ:=4095) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z648:G 19789 32767 J13 8:=ePV (Tz:=19789) (Uz:=12978) (mQ:=N45) (Gz:=2080) (Iz:=2212) (Lz:=[(1560,4),(20845,6)]) (by decide +kernel) (bc z617 (bc (H 0x3070c3305388144142206 z646) Nz)) (by decide +kernel)
lemma z650:V 24672 16416 J6 3:=H 0x182141384343 z0
lemma z651:V 15790320 3199136 J6 7:=H 0x18310c1c61c958150a5c454738230b3c5348 z84
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z673:G 2454 4095 J32 5:=ePV (Tz:=2454) (Uz:=1641) (mQ:=N0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z675:G 40013 65535 [61455,65280,4369,17476,34952] 7:=ePV (Tz:=40013) (Uz:=25522) (mQ:=N44) (Gz:=32) (Iz:=33) (Lz:=[(61166,6)]) (by decide +kernel) (bc (H 0x34a14404134738b3450823883cc3863833c9 z673) Nz) (by decide +kernel)
lemma z677:V 983295 65613 J1 6:=H 0x1441c310118244c4cb40948a188147 z197
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z678:G 105549 N1 J1 9:=ePV (Tz:=105549) (Uz:=943026) (mQ:=N24) (Gz:=133152) (Iz:=141411) (Lz:=[(52428,6),(65535,8),(983295,7)]) (by decide +kernel) (bc (H 0x3873833812853c83c43c22c6 z646) (bc (H 0x0 z675) (bc z677 Nz))) (by decide +kernel)
lemma z690:V N18 101613915 J0 10:=H 0x1ca1c96d475365071269170f6ce64b74d68c085084 z228
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z694:G 35371 65535 [61455,65280,4369,8738,34952] 7:=ePV (Tz:=35371) (Uz:=30164) (mQ:=N36) (Gz:=32) (Iz:=33) (Lz:=[(61166,6)]) (by decide +kernel) (bc (H 0x38a18408128734b1453883cc3863433c9 z673) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z696:G 4389 32767 J23 7:=ePV (Tz:=4389) (Uz:=28378) (mQ:=1125899906842623) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z697:V 14487005 1050761 J6 7:=H 0x48b18548858e08240a18420750d4cc4864c95cf4c3 z696
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z698:G 19 511 [455,504,73,146] 4:=ePV (Tz:=19) (Uz:=492) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z700:G 339 4095 [3591,3640,448,585,1170] 7:=ePV (Tz:=339) (Uz:=3756) (mQ:=N9) (Gz:=8521760) (Iz:=8796386) (Lz:=[(3647,5),(390,4),(432,4),(3510,6)]) (by decide +kernel) (bc (H 0x2c9247288 z698) (bc (H 0x2040411c2 z103) (bc (H 0x1432041011c2 z103) (bc (H 0x2c80821442062870811032c5 z642) Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z702:G 3201707 16777215 J6 10:=ePV (Tz:=3201707) (Uz:=13575508) (mQ:=N57) (Gz:=8521760) (Iz:=9054374) (Lz:=[(24672,4),(15790320,8),(14487005,8),(489223,8)]) (by decide +kernel) (bc z650 (bc z651 (bc z697 (bc (H 0x48c28638940a38430744b405348 z700) Nz)))) (by decide +kernel)
lemma z704:V 7576583 165891 J0 7:=H 0x58c30644950a2843c754b585408 z700
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z706:G 183 1023 J33 6:=ePV (Tz:=183) (Uz:=840) (mQ:=16777215) (Gz:=32) (Iz:=32) (Lz:=[(255,6)]) (by decide +kernel) (bc (H 0x0 z646) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z709:G 6405 32767 J23 6:=ePV (Tz:=6405) (Uz:=26362) (mQ:=1125899906842623) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z710:V 768955 100361 J1 6:=H 0x14534b24844e14430a20740d4063cc3c94cf403 z709
lemma z711:V 489335 66629 J1 7:=H 0x34b14524844e30a14420740d38c20644948f z696
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z712:G 101453 N1 J1 9:=ePV (Tz:=101453) (Uz:=947122) (mQ:=N26) (Gz:=N4) (Iz:=562698402) (Lz:=[(838860,7),(983295,7),(65535,8),(768955,7),(489335,8)]) (by decide +kernel) (bc (H 0x3873834893812853c83c44ca3c22c6 z706) (bc z677 (bc (H 0x14734f24b043 z694) (bc z710 (bc z711 Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z716:G 34 255 [195,240,170] 4:=ePV (Tz:=34) (Uz:=221) (mQ:=4095) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z717:V 3510 260 J7 4:=H 0x1032870411c51442c82c2206 z716
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z718:G 261 4095 J7 6:=ePV (Tz:=261) (Uz:=3834) (mQ:=134217727) (Gz:=32) (Iz:=33) (Lz:=[(3510,5)]) (by decide +kernel) (bc z717 Nz) (by decide +kernel)
lemma z719:V 22042293 16401 J0 6:=H 0x1c558b30808214450a58750660c389303 z718
lemma z720:V 25014 260 J13 4:=H 0x1033470411c5144388382206 z716
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z721:G 3405 32767 J13 8:=ePV (Tz:=3405) (Uz:=29362) (mQ:=N45) (Gz:=2080) (Iz:=2276) (Lz:=[(1560,4),(25014,5)]) (by decide +kernel) (bc z617 (bc z720 Nz)) (by decide +kernel)
lemma z722:V 23812822 673874 J0 8:=H 0x58e1c508230844b54d1840812c740a60f4065436094cc z721
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z724:G 107 255 [51,48,192,85,170] 6:=ePV (Tz:=107) (Uz:=148) (mQ:=32767) (Gz:=32) (Iz:=34) (Lz:=[(204,4)]) (by decide +kernel) (bc (H 0x1811c2 z103) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z732:G 427 1023 J33 6:=ePV (Tz:=427) (Uz:=596) (mQ:=16777215) (Gz:=32) (Iz:=31) (Lz:=[(975,7)]) (by decide +kernel) (bc (H 0x1c6248185207 z724) Nz) (by decide +kernel)
lemma z734:V 48059 2057 J1 6:=H 0x14534b24814430a2073063cc3c9303 z718
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z736:G 1430 32767 [3591,4032,28672,9362,18724] 7:=ePV (Tz:=1430) (Uz:=31337) (mQ:=18014398509481983) (Gz:=32) (Iz:=34) (Lz:=[(2925,5)]) (by decide +kernel) (bc (H 0xc32472451442c8142206 z716) Nz) (by decide +kernel)
lemma z737:V 978670 19532 J1 7:=H 0x14434a44d0413471c63cc4cf1c33c93454cb48e1c24c8 z736
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z738:G 85069 N1 J1 9:=ePV (Tz:=85069) (Uz:=963506) (mQ:=N26) (Gz:=8521760) (Iz:=8792226) (Lz:=[(349525,7),(48059,7),(983295,7),(978670,8)]) (by decide +kernel) (bc (H bQ8 z732) (bc z734 (bc z677 (bc z737 Nz)))) (by decide +kernel)
lemma z739:V N25 41967897 J0 9:=H 0x1c658e6d230a08230861075438c10430550d6512892875cf71358b503 z738
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z740:G 110029147 N3 J0 12:=ePV (Tz:=110029147) (Uz:=963712676) (mQ:=N68) (Gz:=N17) (Iz:=36013488421) (Lz:=[(22042293,7),(N14,8),(23812822,9),(7576583,8),(N25,10),(N18,11)]) (by decide +kernel) (bc z719 (bc z638 (bc z722 (bc z704 (bc z739 (bc z690 Nz)))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z742:G 406 4095 J32 5:=ePV (Tz:=406) (Uz:=3689) (mQ:=N9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z744:G 68685 N1 J1 9:=ePV (Tz:=68685) (Uz:=979890) (mQ:=N60) (Gz:=8521760) (Iz:=8792227) (Lz:=[(61166,6),(48059,7),(983295,7),(489335,8)]) (by decide +kernel) (bc (H 0x34a1440413473cc1c61c33c938b3451c2388 z742) (bc z734 (bc z677 (bc z711 Nz)))) (by decide +kernel)
lemma z745:V N25 33579289 J0 9:=H 0x58e1c66d230a08261030875438c10450d5056512895cf28771358b503 z744
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z746:G 101640539 N3 J0 12:=ePV (Tz:=101640539) (Uz:=972101284) (mQ:=bQ37) (Gz:=N23) (Iz:=2304863246629) (Lz:=[(22042293,7),(N14,8),(519552495,11),(23812822,9),(7576583,8),(N25,10),(N18,11)]) (by decide +kernel) (bc z719 (bc z638 (bc (H 0x5931c730b6d744f5111453096553cd5d43c834c7186d05526c634a69664e z702) (bc z722 (bc z704 (bc z745 (bc z690 Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z748:G 7501 32767 J13 7:=ePV (Tz:=7501) (Uz:=25266) (mQ:=N45) (Gz:=2080) (Iz:=2211) (Lz:=[(1560,4),(25014,5)]) (by decide +kernel) (bc z617 (bc z720 Nz)) (by decide +kernel)
lemma z750:V 24672 16416 J8 3:=H 0x182141384343 z0
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z752:G 186923 N1 J8 9:=ePV (Tz:=186923) (Uz:=861652) (mQ:=N58) (Gz:=133152) (Iz:=141665) (Lz:=[(978670,8),(24672,4),(855517,7)]) (by decide +kernel) (bc (H 0x18548e08228838b14444d08124748a3864cf4c32c93cc z748) (bc z750 (bc (H 0x18548b48808218440a2074864cc4c94c3 z718) Nz))) (by decide +kernel)
lemma z753:V 24895223 2803795 J0 9:=H 0x1c759330b44f1455113093cd1c65522ca50e2c861454c544610 z752
lemma z755:V 1542 1026 J18 3:=H 0x284041242 z103
lemma z756:V 1632 1056 J18 3:=H 0x183284141242 z103
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z758:G 941 4095 [3591,3640,448,585,2340] 6:=ePV (Tz:=941) (Uz:=3154) (mQ:=N9) (Gz:=32) (Iz:=34) (Lz:=[(195,4)]) (by decide +kernel) (bc (H 0x431c4182 z103) Nz) (by decide +kernel)
lemma z759:V 61166 11434 J18 6:=H 0x38b08218538834a0811443473cc1433863c9 z758
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z761:G 485 4095 [3591,3640,448,585,2340] 5:=ePV (Tz:=485) (Uz:=3610) (mQ:=N0) (Gz:=32) (Iz:=32) (Lz:=[(3647,5)]) (by decide +kernel) (bc (H 0x2892472c8106043 z698) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z763:G 11691 65535 J18 8:=ePV (Tz:=11691) (Uz:=53844) (mQ:=N36) (Gz:=N4) (Iz:=579225891) (Lz:=[(53469,5),(1542,4),(1632,4),(61166,7),(56797,6)]) (by decide +kernel) (bc (H 0x3893073c83061043c53c2 z698) (bc z755 (bc z756 (bc z759 (bc (H 0x38b18508238830a1842073cc3862033c9 z761) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z765:G 3332779 16777215 J6 10:=ePV (Tz:=3332779) (Uz:=13444436) (mQ:=N61) (Gz:=8521760) (Iz:=8792230) (Lz:=[(24672,4),(15790320,8),(14487005,8),(1048335,9)]) (by decide +kernel) (bc z650 (bc z651 (bc z697 (bc (H 0x48f40d4d044e2872052c824648b4094cc44a z763) Nz)))) (by decide +kernel)
lemma z766:V 519552495 103197003 J0 10:=H 0x5931c730b6d744f5111453096553cd5d43c834c7186d05526c634a69664e z765
lemma z767:V 16235535 2533387 J0 8:=H 0x58f50d5d054e5072855482c644b5c948c40a z763
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z770:G 126301 N1 J45 9:=ePV (Tz:=126301) (Uz:=922274) (mQ:=N26) (Gz:=2080) (Iz:=2341) (Lz:=[(12336,4),(658090,5)]) (by decide +kernel) (bc (H 0x142101344303 z0) (bc (H 0x1434470412451c44c84c22c6 z716) Nz)) (by decide +kernel)
lemma z771:V 32472030 3041626 J0 9:=H 0x5921c608230a58e5511850812c954d61454818438c6105d338738358b5cf z770
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z772:G 103737691 N3 J0 12:=ePV (Tz:=103737691) (Uz:=970004132) (mQ:=N68) (Gz:=N46) (Iz:=147510157256997) (Lz:=[(22042293,7),(N14,8),(24895223,10),(519552495,11),(N25,10),(16235535,9),(32472030,10),(N18,11)]) (by decide +kernel) (bc z719 (bc z638 (bc z753 (bc z766 (bc z745 (bc z767 (bc z771 (bc z690 Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z774:G 773 4095 J7 6:=ePV (Tz:=773) (Uz:=3322) (mQ:=N40) (Gz:=32) (Iz:=33) (Lz:=[(3510,5)]) (by decide +kernel) (bc z717 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z779:G 3398187 16777215 J6 10:=ePV (Tz:=3398187) (Uz:=13379028) (mQ:=N61) (Gz:=8521760) (Iz:=8796578) (Lz:=[(978670,8),(24672,4),(855517,7),(15790335,9)]) (by decide +kernel) (bc (H 0x18548e08228838b14444d08124748a3864cf4c32c93cc z748) (bc z650 (bc (H 0x18548b48808218440a2074864cc4c94c3 z774) (bc (H 0x1821c41031415865c850754538e30f54a5cc58b509 z127) Nz)))) (by decide +kernel)
lemma z780:V 796647159 104515667 J0 10:=H 0x1c75936d730b44f24861475844c10461014551165530960d24655269668a64e z779
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z781:G 15787 65535 J18 8:=ePV (Tz:=15787) (Uz:=49748) (mQ:=N37) (Gz:=133152) (Iz:=137508) (Lz:=[(1542,4),(1632,4),(61166,7)]) (by decide +kernel) (bc z755 (bc z756 (bc z759 Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z784:G 363 1023 J33 6:=ePV (Tz:=363) (Uz:=660) (mQ:=16777215) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z788:G 72781 N1 J1 9:=ePV (Tz:=72781) (Uz:=975794) (mQ:=N26) (Gz:=8521760) (Iz:=9054498) (Lz:=[(349525,7),(43690,5),(48059,7),(983295,7)]) (by decide +kernel) (bc (H bQ8 z784) (bc (H 0x1433470412451c43c83c22c6 z716) (bc (H 0x14534b24814430a2073063cc3c9303 z774) (bc z677 Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z791:G 252587 N1 J8 8:=ePV (Tz:=252587) (Uz:=795988) (mQ:=N26) (Gz:=32) (Iz:=31) (Lz:=[(1048335,9)]) (by decide +kernel) (bc (H 0x48f4d040d44e2872c820524648b4cc40944a z781) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z794:G 3398315 16777215 J6 10:=ePV (Tz:=3398315) (Uz:=13378900) (mQ:=N69) (Gz:=8521760) (Iz:=9070817) (Lz:=[(N1,9),(10029465,7),(24672,4),(15790320,8)]) (by decide +kernel) (bc (H 0x0 z791) (bc (H 0x1034072055091c44c82c65ca4c2 z784) (bc z650 (bc z651 Nz)))) (by decide +kernel)
lemma z795:V 519552495 104245579 J0 10:=H 0x1c759330b6d744f1455113096553cd3c85d434c7186d06c655234a69664e z794
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z796:G 104786267 N3 J0 12:=ePV (Tz:=104786267) (Uz:=968955556) (mQ:=N64) (Gz:=N46) (Iz:=147440364558629) (Lz:=[(22042293,7),(N14,8),(796647159,11),(16235535,9),(32472030,10),(N25,10),(519552495,11),(N18,11)]) (by decide +kernel) (bc (H 0x1c558b30808214450a58750660c389303 z774) (bc z638 (bc z780 (bc (H 0x58f5d050d54e5075482852c644b48c5c940a z781) (bc z771 (bc (H 0x58e1c66d230a08261030875438c1045cf20771358b10350d505651589 z788) (bc z795 (bc z690 Nz)))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z799:G 128842 N1 [992,31744,1015808,33825,67650,270600,541200] 9:=ePV (Tz:=128842) (Uz:=919733) (mQ:=N24) (Gz:=32) (Iz:=33) (Lz:=[(506895,8)]) (by decide +kernel) (bc (H 0xc0c60494413ca484407302345448 z84) Nz) (by decide +kernel)
lemma z800:V 1041235936 101640512 J0 9:=H 0x1c32451412041826d275465071369130838a2863492c76cd74f64b70e68c z799
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z805:G 650589 N1 J45 9:=ePV (Tz:=650589) (Uz:=397986) (mQ:=N60) (Gz:=8521760) (Iz:=9320676) (Lz:=[(28784,5),(45243,6),(48048,6),(921326,6)]) (by decide +kernel) (bc (H 0x142104186341303385 z54) (bc (H 0x1431c11023463c43053093c7 z82) (bc (H 0x1431c11023463c43052492c7248 z82) (bc (H 0x44a14404144748b4450824884cc4864834c9 z673) Nz)))) (by decide +kernel)
lemma z806:V 32472030 19818842 J0 9:=H 0x5921c608230a58e5511850812c954d5d32c70c358b5cf6145482c45cc610 z805
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z807:G 711211 N1 J8 9:=ePV (Tz:=711211) (Uz:=337364) (mQ:=N24) (Gz:=32) (Iz:=37) (Lz:=[(24672,4)]) (by decide +kernel) (bc z750 Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z809:G 120514907 N3 J0 12:=ePV (Tz:=120514907) (Uz:=953226916) (mQ:=N64) (Gz:=N23) (Iz:=2304829438050) (Lz:=[(1041235936,10),(519552495,11),(16235535,9),(N25,10),(32472030,10),(24895223,10),(N18,11)]) (by decide +kernel) (bc z800 (bc z766 (bc z767 (bc (H 0x58e1c630a6d208250d1c52896515cf28758b7130c36105085cc754504 z712) (bc z806 (bc (H 0x1c759330b44f1455113093cd1c65522ca50e2c861454c544610 z807) (bc z690 Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z813:G 1942 4095 J32 7:=ePV (Tz:=1942) (Uz:=2153) (mQ:=N9) (Gz:=32) (Iz:=32) (Lz:=[(2925,7)]) (by decide +kernel) (bc (H 0xc32472451442c8142206 z594) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z816:G 33 63 [51,48,21] 4:=ePV (Tz:=33) (Uz:=30) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(51,4)]) (by decide +kernel) (bc (H 0x144103 z612) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z818:G 7461 32767 J23 8:=ePV (Tz:=7461) (Uz:=25306) (mQ:=N45) (Gz:=32) (Iz:=35) (Lz:=[(1563,5)]) (by decide +kernel) (bc (H 0x104286103245 z816) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z820:G 93261 N1 J1 10:=ePV (Tz:=93261) (Uz:=955314) (mQ:=N24) (Gz:=133152) (Iz:=137378) (Lz:=[(48059,8),(61166,8),(489335,9)]) (by decide +kernel) (bc (H 0x14534b24814430a2073063cc3c9303 z596) (bc (H 0x14434a0413471c63cc1c33c934538b1c2388 z813) (bc (H 0x14534b24844e14430a20740d20638c44948f z818) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z826:G 60202 65535 [61455,65280,4369,8738,34952] 8:=ePV (Tz:=60202) (Uz:=5333) (mQ:=N36) (Gz:=32) (Iz:=32) (Lz:=[(56797,8)]) (by decide +kernel) (bc (H 0x18538b08838218430a0072010863cc3c3 z602) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z833:G 917 1023 [771,816,192,341] 5:=ePV (Tz:=917) (Uz:=106) (mQ:=16777215) (Gz:=32) (Iz:=33) (Lz:=[(207,4)]) (by decide +kernel) (bc (H 0xc20c61c4081085183 z80) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z837:G 32077 32767 J13 8:=ePV (Tz:=32077) (Uz:=690) (mQ:=1125899906842623) (Gz:=133152) (Iz:=141474) (Lz:=[(14043,6),(3647,6),(4088,6)]) (by decide +kernel) (bc (H 0x10434a1c6288103309185347 z833) (bc (H 0x1031410c22862c42452c9247288 z82) (bc (H 0x1031410c22862c42451c91c7 z82) Nz))) (by decide +kernel)
lemma z867:V 20992660 4210704 J0 6:=H 0x1c35871c1305244608302386 z594
def tc868:TreeB:=(.F 160 (.F 80 (.F 40 (.B (24582,3,J11)) (.B (26112,3,J12))) (.F 120 (.B (13056,3,[8704,12288])) (.B (24582,3,[16388,24576])))) (.F 240 (.F 200 (.B (30583,6,[8738,13107,28679,30464])) (.B (26118,5,[6,8706,24582]))) (.F 280 (.B (589968,3,[524416,589824])) (.F 320 (.B (26118,5,[1536,8706,26112])) (.B (716430,7,[57358,60928,139778,655360,699018]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc868:yM N1 252587 tc868=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z868:G 252587 N1 J46 9:=ePX (Tz:=252587) (Uz:=795988) (mQ:=N26) (Gz:=0) (Iz:=0) (Lz:=[]) (yK (yL tc868) oc868) (by decide +kernel) Nz (by decide +kernel)
def tc870:TreeB:=(.F 120 (.F 40 (.B (196800,3,J4)) (.F 80 (.B (6291462,3,[2097154,6291456])) (.B (6488070,5,[2162690,6291456,6291462])))) (.F 200 (.F 160 (.B (1007616960,6,J14)) (.B (235110624,6,J9))) (.F 240 (.B (22042293,6,[660,N7,22020117])) (.B (964715288,5,[25165848,25190400,956318224])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc870:yM N3 115272027 tc870=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z870:G 115272027 N3 J0 12:=ePX (Tz:=115272027) (Uz:=958469796) (mQ:=N65) (Gz:=8521760) (Iz:=8792420) (Lz:=[(N14,8),(20992660,7),(519060975,10),(N18,11)]) (yK (yL tc870) oc870) (by decide +kernel) (bc z638 (bc z867 (bc (H 0x1c758f30b6d314550d5096515085d034c71450654e54a692 z868) (bc z690 Nz)))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z912:G 2770 32767 [28679,29120,3584,4681,9362] 7:=ePV (Tz:=2770) (Uz:=29997) (mQ:=18014398509481983) (Gz:=32) (Iz:=31) (Lz:=[(32711,8)]) (by decide +kernel) (bc (H 0x38c08620338930a00418130734b0451c2348 z700) Nz) (by decide +kernel)
lemma z938:V 65514246013 5383652661 J24 10:=H 0x2c91862882c78548d379089281154f5ce8cb58d50c0c5504503502 z228
lemma z946:V 23812822 2771026 J0 7:=H 0x1c558e08230844b18454d0812c740a40660f5436094cc z748
lemma z947:V 968913820 8413464 J0 7:=H 0x1c458a6cd0816c758660c74f1037497455cb70e1c2708 z736
def tc948:TreeB:=(.F 440 (.F 200 (.F 80 (.F 40 (.B (24582,3,J11)) (.B (26112,3,J12))) (.F 120 (.B (12336,3,[8224,12288])) (.F 160 (.B (9437328,3,[8388736,9437184])) (.B (24672,3,[96,8224]))))) (.F 320 (.F 240 (.B (24672,3,[16448,24576])) (.F 280 (.B (6316032,3,[24576,2105344])) (.B (489335,6,[28672,69905,139810,460544,467495])))) (.F 360 (.B (11776,3,[8704,10240])) (.F 400 (.B (10526880,4,[40960,2105376,10485760])) (.B (24629,5,[5,8224,24576,24593])))))) (.F 680 (.F 560 (.F 480 (.B (9437328,3,[1048592,9437184])) (.F 520 (.B (14221320,4,[589824,1114112,8388608,8912904])) (.B (9437341,5,[13,8388744,8388748,9437184])))) (.F 600 (.B (14487005,6,[851981,855296,855517,1114385,8915080])) (.F 640 (.B (6316128,5,[2105376,6291456,6316032])) (.B (991791,6,[65537,139810,532488,983552]))))) (.F 800 (.F 720 (.B (10543328,6,[0,57344,2105376,10485760,10526880])) (.F 760 (.B (6317056,4,[24576,2106368,6299648])) (.B (14487005,6,[855296,1114385,8915080,9242765,13631488])))) (.F 840 (.B (209715,5,[12288,139810,197376,205347])) (.F 880 (.B (14487005,6,[851981,1114385,8915080,9244040,13631488])) (.B (14487005,6,[851981,1114385,8915080,13631488,14486784])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc948:yM 16777215 3857067 tc948=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z948:G 3857067 16777215 J6 10:=ePX (Tz:=3857067) (Uz:=12920148) (mQ:=N69) (Gz:=133152) (Iz:=145574) (Lz:=[(24672,4),(15790320,8),(10027161,7)]) (yK (yL tc948) oc948) (by decide +kernel) (bc z650 (bc z651 (bc (H 0x1c44c65c85c2103405507 z724) Nz))) (by decide +kernel)
lemma z949:V 519552495 111585611 J0 10:=H 0x1c759330b6d744f1455113096553cd3c85d434c7186d06c655234a69664e z948
def tc950:TreeB:=(.F 240 (.F 120 (.F 40 (.B (196800,3,J4)) (.F 80 (.B (N7,3,[16777232,16793600])) (.B (588269105,6,J47)))) (.F 160 (.B (196806,5,J25)) (.F 200 (.B (202752,3,[67584,196608])) (.B (229600,5,J26))))) (.F 360 (.F 280 (.B (196800,3,[192,65600])) (.F 320 (.B (1014720,5,[30720,67648,991488,1008384])) (.B (N7,3,[16896,16793600])))) (.F 440 (.F 400 (.B (235110624,6,J9)) (.B (196614,3,[6,65538]))) (.F 480 (.B (25191192,5,J34)) (.B (32448798,6,[2162690,9380104,17301520,31457310,31465472]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc950:yM N3 112126299 tc950=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z950:G 112126299 N3 J0 12:=ePX (Tz:=112126299) (Uz:=961615524) (mQ:=N64) (Gz:=N46) (Iz:=147440397863268) (Lz:=[(23812822,8),(22042293,7),(N14,8),(24895223,10),(968913820,8),(N25,10),(519552495,11),(N18,11)]) (yK (yL tc950) oc950) (by decide +kernel) (bc z946 (bc z719 (bc z638 (bc z753 (bc z947 (bc z739 (bc z949 (bc z690 Nz)))))))) (by decide +kernel)
def tc953:TreeB:=(.F 200 (.F 80 (.F 40 (.B (196800,3,J4)) (.B (25191192,5,[8397064,N7,25165848,25190400]))) (.F 120 (.B (196806,5,J25)) (.F 160 (.B (311436585,6,[9437193,9446400,276832520,301989888])) (.B (335872320,4,[327680,268697856,335544320]))))) (.F 280 (.F 240 (.B (196800,3,[192,65600])) (.B (235110624,6,J9))) (.F 320 (.B (311436585,6,[9437193,9446400,276832520,311427081])) (.F 360 (.B (196614,3,[6,65538])) (.B (301990177,5,[268435712,301989888,301990176]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc953:yM N3 121563483 tc953=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z953:G 121563483 N3 J0 12:=ePX (Tz:=121563483) (Uz:=952178340) (mQ:=N65) (Gz:=N17) (Iz:=35996182756) (Lz:=[(N14,8),(777975,9),(N25,10),(32472030,10),(519552495,11),(N18,11)]) (yK (yL tc953) oc953) (by decide +kernel) (bc z638 (bc (H 0x1c21442431813062883872c544e4cf40d4cc4cb4c9 z127) (bc (H 0x1c658e6d230a08230861075438c10430550d6512892875cf71358b503 z678) (bc z806 (bc z795 (bc z690 Nz)))))) (by decide +kernel)
def tc955:TreeB:=(.F 200 (.F 80 (.F 40 (.B (196800,3,J4)) (.B (N7,3,[16777232,16793600]))) (.F 120 (.B (196614,3,[6,65538])) (.F 160 (.B (235110624,6,J9)) (.B (25191192,5,J34))))) (.F 280 (.F 240 (.B (18893394,5,[N7,18874386,18892800])) (.B (1007616960,6,J14))) (.F 320 (.B (21102612,5,[16777232,20971520,20971540])) (.F 360 (.B (22042293,6,[660,N7,22020117])) (.B (588269105,6,J35))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc955:yM N3 117369179 tc955=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z955:G 117369179 N3 J0 12:=ePX (Tz:=117369179) (Uz:=956372644) (mQ:=N66) (Gz:=133152) (Iz:=137572) (Lz:=[(N14,8),(20992660,7),(N18,11)]) (yK (yL tc955) oc955) (by decide +kernel) (bc z638 (bc z867 (bc z690 Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z959:G 23396 65535 [61440,61680,3840,4369,8738,17476] 8:=ePV (Tz:=23396) (Uz:=42139) (mQ:=N44) (Gz:=32) (Iz:=36) (Lz:=[(3084,4)]) (by decide +kernel) (bc (H 0xc20812c4283 z0) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z966:G 300 4095 [448,504,3584,585,2340] 5:=ePV (Tz:=300) (Uz:=3795) (mQ:=N40) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z968:G 175546 N1 [61440,61680,3840,983040,69905,139810,559240] 9:=ePV (Tz:=175546) (Uz:=873029) (mQ:=N24) (Gz:=2080) (Iz:=2277) (Lz:=[(1542,4),(905437,6)]) (by decide +kernel) (bc (H 0x82081284243 z0) (bc (H 0x8238848b18530740a3043033c94cc386 z966) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z970:G 6568 65535 [3840,4080,61440,4369,8738,34952] 8:=ePV (Tz:=6568) (Uz:=58967) (mQ:=N37) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z972:G 5959380 N8 [1015808,1016800,31744,32505856,1082401,2164802,4329604,17318416] 11:=ePV (Tz:=5959380) (Uz:=27595051) (mQ:=N67) (Gz:=N4) (Iz:=579217639) (Lz:=[(12300,4),(30438429,8),(507375,9),(32472030,10),(29197179,9)]) (by decide +kernel) (bc (H 0xc2081344303 z0) (bc (H 0xc300c1060c95c150a604587342385308 z84) (bc (H 0x49040e48d44f20818618520740c40a28948b z959) (bc (H 0xc348f5d320734b04140d5512052c92c44d06142485cc5c244e59224654a z968) (bc (H 0xc310448b40a3c94cc5cf54e50d610607606605408 z970) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z975:G 4869 32767 J23 7:=ePV (Tz:=4869) (Uz:=27898) (mQ:=1125899906842623) (Gz:=32) (Iz:=32) (Lz:=[(4095,7)]) (by decide +kernel) (bc (H 0x0 z774) Nz) (by decide +kernel)
lemma z994:V 978670 576042 J8 8:=H 0x48e18508228838b44d14408124748a4cf4c64c32c93cc z648
def tc995:TreeB:=(.F 600 (.F 280 (.F 120 (.F 40 (.B (24672,3,[8224,24576])) (.F 80 (.B (658090,5,[131618,526472,655370,657920])) (.B (24582,3,J11)))) (.F 200 (.F 160 (.B (12336,3,[8224,12288])) (.B (26112,3,J12))) (.F 240 (.B (24672,3,[96,8224])) (.B (24672,3,[16448,24576]))))) (.F 440 (.F 360 (.F 320 (.B (12341,5,[5,8224,12288,12305])) (.B (41120,3,[8224,40960]))) (.F 400 (.B (659086,6,[3712,131586,526472,658944])) (.B (197376,3,[131584,196608])))) (.F 520 (.F 480 (.B (44192,5,J36)) (.B (209715,6,J37))) (.F 560 (.B (921326,6,[238,131618,526472,917518])) (.B (155654,5,J38)))))) (.F 920 (.F 760 (.F 680 (.F 640 (.B (485120,6,[24576,65792,139776,458752,460544])) (.B (978670,7,[57344,139810,559240,917518,921088]))) (.F 720 (.B (658090,5,[170,131618,526472,655370])) (.B (658090,5,[2720,131618,526472,657920])))) (.F 840 (.F 800 (.B (489335,7,[28672,94481,139810,458759,460544])) (.B (41132,5,[12,8224,40960,41096]))) (.F 880 (.B (987135,7,[65809,526472,855517,983055,986880])) (.B (977038,6,[57344,139266,559240,917518,919552]))))) (.F 1080 (.F 1000 (.F 960 (.B (987135,7,[131618,197427,526472,983055,986880])) (.B (24748,5,[136,8224,8236,24576]))) (.F 1040 (.B (12337,5,[8224,12288,12336])) (.B (28725,6,[4113,8224,28672,28720])))) (.F 1160 (.F 1120 (.B (921326,6,[131618,394854,917518,921088])) (.B (921326,6,[131618,657546,917518,921088]))) (.F 1200 (.B (467462,5,[73728,139778,458758,459264])) (.B (723899,6,[526472,592281,720907,723712])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc995:yM N1 645675 tc995=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z995:G 645675 N1 J8 10:=ePX (Tz:=645675) (Uz:=402900) (mQ:=N24) (Gz:=2080) (Iz:=2146) (Lz:=[(987135,8),(978670,9)]) (yK (yL tc995) oc995) (by decide +kernel) (bc (H 0x18648e40d4d044f28a082 z675) (bc z994 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1000:G 26 255 [51,60,192,170] 5:=ePV (Tz:=26) (Uz:=229) (mQ:=32767) (Gz:=32) (Iz:=33) (Lz:=[(51,4)]) (by decide +kernel) (bc (H 0x104143002 z612) Nz) (by decide +kernel)
lemma z1001:V 3510 164 J39 5:=H 0x1c52870411c32062c82c2204 z1000
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1002:G 741 4095 J39 7:=ePV (Tz:=741) (Uz:=3354) (mQ:=N0) (Gz:=133152) (Iz:=137443) (Lz:=[(390,4),(432,4),(3510,6)]) (by decide +kernel) (bc (H 0x1c4203201 z612) (bc (H 0x1c4203102141 z612) (bc z1001 Nz))) (by decide +kernel)
lemma z1005:V 23812822 23742546 J0 8:=H 0x1c558e08230844b18454d0812c740a40660f5436094cc z837
def tc1006:TreeB:=(.F 240 (.F 120 (.F 40 (.B (196800,3,J4)) (.F 80 (.B (25191192,5,[8397064,N7,25165848,25190400])) (.B (12582924,3,[8388616,12582912])))) (.F 160 (.B (9446400,3,[8396800,9437184])) (.F 200 (.B (196800,3,[192,65600])) (.B (235110624,6,J9))))) (.F 360 (.F 280 (.B (503644256,6,J48)) (.F 320 (.B (1007616960,6,J14)) (.B (12713996,5,[8388616,12582912,12582924])))) (.F 440 (.F 400 (.B (12595212,5,[12,8396808,12582924])) (.B (311436585,6,[9437193,9446400,276832520,301989888]))) (.F 480 (.B (311460905,6,[9437193,9438208,276856840,311427081])) (.B (29389724,7,[N7,25191192,29360156,29388800]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1006:yM N3 125757787 tc1006=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1006:G 125757787 N3 J0 12:=ePX (Tz:=125757787) (Uz:=947984036) (mQ:=N66) (Gz:=N4) (Iz:=562972964) (Lz:=[(N14,8),(449852429,8),(29389724,8),(23812822,9),(N18,11)]) (yK (yL tc1006) oc1006) (by decide +kernel) (bc z638 (bc (H 0x5886cb3050825c970c3460c350764a6c4 z1002) (bc (H 0x1c558b08230824660c3033893845ca381347 z623) (bc z1005 (bc z690 Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1009:G 105097 N1 J46 8:=ePV (Tz:=105097) (Uz:=943478) (mQ:=N26) (Gz:=32) (Iz:=31) (Lz:=[(1048560,9)]) (by decide +kernel) (bc (H 0x1831421011c438b34a3093cc48f44e40d4d04874464054c8 z970) Nz) (by decide +kernel)
def tc1011:TreeB:=(.F 1120 (.F 560 (.F 280 (.F 120 (.F 40 (.B (17825845,3,[21,32,1048609,17825808])) (.F 80 (.B (9437472,3,[1048608,9437184])) (.B (9437472,3,[8388864,9437184])))) (.F 200 (.F 160 (.B (101376,3,[33792,98304])) (.B (8389005,3,[13,385,8388621,8388872]))) (.F 240 (.B (8389404,3,[28,528,768,8388872])) (.B (101376,3,[67584,98304]))))) (.F 400 (.F 320 (.B (17941,3,[21,1025,16912,17408])) (.F 360 (.B (8718656,3,[2368,329728,8651008,8716288])) (.B (154128,4,[16912,131088,133136,153600])))) (.F 480 (.F 440 (.B (773648,6,[33792,67584,608784,753680,773120])) (.B (13631917,5,[1048609,8388872,13631488,13631904]))) (.F 520 (.B (253456,6,[16912,33792,67584,229392,252928])) (.B (8796160,3,[14336,395264,8658944,8781824])))))) (.F 840 (.F 680 (.F 600 (.B (30409532,6,[28,1048608,8388872,16777744,30408732])) (.F 640 (.B (26215349,6,[21,1048609,8388864,16777744,26214400])) (.B (1014750,6,[67650,338250,541200,983070,1013760])))) (.F 760 (.F 720 (.B (253456,6,[16912,33792,185872,229392,252928])) (.B (8722752,4,[6464,67648,333824,8651008,8716288]))) (.F 800 (.B (777216,5,[33792,67584,574464,753664])) (.B (9437485,4,[13,288,1048609,8388872,9437184]))))) (.F 960 (.F 880 (.B (88592,5,[65552,67584,71680,88064])) (.F 920 (.B (23360,3,[2368,17152,22528])) (.B (9437485,4,[13,288,1048609,9437448])))) (.F 1040 (.F 1000 (.B (744150,5,[726,67650,541200,720918])) (.B (777975,6,[67650,541200,744150,753687,777216]))) (.F 1080 (.B (9437229,3,[13,1048609,8388616,9437184])) (.B (8788288,4,[6464,393216,399360,8651008,8783936]))))))) (.F 1680 (.F 1400 (.F 1240 (.F 1160 (.B (31680,4,[2112,16896,25344,30720])) (.F 1200 (.B (23812822,4,[23232,743424,2820182,17318416,23789590])) (.B (30439328,6,[29696,1049632,8397056,17843744,30408704])))) (.F 1320 (.F 1280 (.B (8826880,3,[45056,425984,8658944,8814592])) (.B (8730624,3,[14336,67584,327680,8658944]))) (.F 1360 (.B (154192,4,[16912,23104,133200,153600])) (.B (8460608,5,[65536,71680,8388864,8456256]))))) (.F 1520 (.F 1440 (.B (30409661,6,[29,1048609,8388872,30409232])) (.F 1480 (.B (8389404,4,[28,528,8388636,8388872])) (.B (777975,6,[24288,33825,67650,541200,777216])))) (.F 1600 (.F 1560 (.B (9437501,5,[29,288,1048609,8388872,9437200])) (.B (8718656,3,[2368,327680,329728,8651008]))) (.F 1640 (.B (9437485,4,[13,1048609,1048865,8388872,9437184])) (.B (9437485,5,[13,8388872,8388876,9437184])))))) (.F 1960 (.F 1800 (.F 1720 (.B (8389021,4,[29,385,8388624,8388637,8388872])) (.F 1760 (.B (506880,5,[33792,67584,236544,491520])) (.B (8722752,5,[67648,333824,8651008,8716288])))) (.F 1880 (.F 1840 (.B (8796160,3,[14336,393216,8658944,8783872])) (.B (506880,5,[33792,67584,304128,491520]))) (.F 1920 (.B (8895488,6,[33792,67584,491520,8388608,8658944])) (.B (1661504,4,[67648,541184,612352,1071680,1638400]))))) (.F 2080 (.F 2000 (.B (32472030,7,[983070,1013760,8659208,17318416,31524930])) (.F 2040 (.B (8718656,4,[327680,329728,8651008,8716288])) (.B (1014750,7,[67650,338250,541200,983070,1013760])))) (.F 2160 (.F 2120 (.B (32472030,7,[983070,1013760,2164802,8659208,31998480])) (.B (17825845,3,[21,37,1048609,17825808]))) (.F 2200 (.B (154128,4,[16912,20992,131088,153600])) (.B (30409532,6,[28,800,1048608,8388872,16777744]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1011:yM N8 1894681 tc1011=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1011:G 1894681 N8 J49 10:=ePX (Tz:=1894681) (Uz:=31659750) (mQ:=N67) (Gz:=32) (Iz:=33) (Lz:=[(16236015,9)]) (yK (yL tc1011) oc1011) (by decide +kernel) (bc (H 0x1c744f59330b1c640e5522ca1c53cd5113c93c85905d450c z1009) Nz) (by decide +kernel)
def tc1013:TreeB:=(.F 560 (.F 280 (.F 120 (.F 40 (.B (3146496,3,[1048832,3145728])) (.F 80 (.B (18253873216,3,[17180131328,N51])) (.B (3145740,3,[12,1048580])))) (.F 200 (.F 160 (.B (3194880,3,[1064960,3145728])) (.B (3145740,3,[1048580,3145728]))) (.F 240 (.B (15978240,5,[245760,1065216,15795200,15928320])) (.B (18257805376,3,[1073741888,N51]))))) (.F 400 (.F 320 (.B (3146496,3,[768,1048832])) (.F 360 (.B (50343936,3,[33562624,50331648])) (.B (184725504,5,[16781312,33562624,184549376,184594432])))) (.F 480 (.F 440 (.B (13962052416,6,J50)) (.B (52628495424,5,[200704,17194877952,51554749440,N52]))) (.F 520 (.B (184727584,6,[133152,16781312,33562624,184549408,184725504])) (.B (307290112,6,[1064960,273678336,301989888,307240960])))))) (.F 840 (.F 680 (.F 600 (.B (N19,6,J51)) (.F 640 (.B (511304720,6,[34086912,68173824,276366352,503316496,511247376])) (.B (204521472,5,[68173824,201326592,204472320])))) (.F 760 (.F 720 (.B (3187072,5,[40960,1048832,3145728,3154048])) (.B (3146508,5,[12,1048836,3145740]))) (.F 800 (.B (16510848,6,[253952,1065216,16319488,16327808,16452608])) (.B (50343936,3,[16781312,50331648]))))) (.F 1000 (.F 920 (.F 880 (.B (18257805376,3,[4194368,17184063488])) (.B (12888047628,5,[12,3145740,4296015876]))) (.F 960 (.B (N19,6,J52)) (.B (65514245952,6,[N5,13958644544,18269602880,51555601408,65498251264])))) (.F 1080 (.F 1040 (.B (52628495424,5,[200704,N47,17194877952,N52])) (.B (33294124992,6,[N5,18261738560,19335480448,33285996544]))) (.F 1120 (.B (20408251584,6,J53)) (.B (511304720,5,[68173824,276366352,503848976,511247376])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1013:yM N0 6273590581 tc1013=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1013:G 6273590581 N0 J24 13:=ePX (Tz:=6273590581) (Uz:=62445886154) (mQ:=bQ40) (Gz:=N4) (Iz:=579483749) (Lz:=[(N19,8),(33814345664,12),(N16,10),(65514246013,11),(64340868859,11)]) (yK (yL tc1013) oc1013) (by decide +kernel) (bc (H 0x24318c28684178a88480754248b585508 z84) (bc (H bQ38 z972) (bc (H 0x2476d30cb3c354f1c56510493414cd0466923ca54250e2c875454c6845d0 z807) (bc z938 (bc (H 0x2482472ca2c62896d26517546107138577d68d97958980c32c52c48cd34c6cf8cb64e z1011) Nz))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1016:G 3856939 16777215 J6 10:=ePV (Tz:=3856939) (Uz:=12920276) (mQ:=N61) (Gz:=32) (Iz:=32) (Lz:=[(N1,10)]) (by decide +kernel) (bc (H 0x0 z807) Nz) (by decide +kernel)
def tc1018:TreeB:=(.F 720 (.F 360 (.F 160 (.F 80 (.F 40 (.B (10379,3,[139,2184,8203,10241])) (.B (458871,4,[7,65553,458752,458820]))) (.F 120 (.B (489335,5,[119,30471,69905,279620,458752])) (.B (10379,4,[2184,8203,10240,10241])))) (.F 240 (.F 200 (.B (626699,4,[11,36864,69633,557064,589824])) (.B (10393,3,[17,2184,8201,10257]))) (.F 280 (.B (589851,3,[11,27,65553,589832])) (.F 320 (.B (327760,3,[16,65552,327680])) (.B (327767,5,[7,262212,262214,327680])))))) (.F 520 (.F 440 (.F 400 (.B (327760,3,[262208,327680])) (.B (255,4,[15,17,136,204]))) (.F 480 (.B (487505,6,[28672,28673,69649,278592,458752])) (.B (458871,5,[65553,262212,458752,458864])))) (.F 600 (.F 560 (.B (327763,3,[3,83,65553,327744])) (.B (6283,5,[4097,4099,4107,6144]))) (.F 640 (.B (6299,4,[155,2184,4107,4113,6161])) (.F 680 (.B (629145,5,[36873,39168,69905,589824])) (.B (489335,6,[28679,30464,96017,279620,458752]))))))) (.F 1080 (.F 880 (.F 800 (.F 760 (.B (487505,6,[28672,69649,278592,290881,458752])) (.B (983295,5,[15,65553,262212,983176,983244]))) (.F 840 (.B (265920,4,[2176,3584,263232,265728])) (.B (628889,6,[36873,38912,559240,589824])))) (.F 960 (.F 920 (.B (48059,5,[2992,4369,34952,47872])) (.B (768137,6,[47104,69633,559240,720896,765961]))) (.F 1000 (.B (983295,5,[15,119,65553,262212,983176])) (.F 1040 (.B (282691,3,[67,4097,20480,278592])) (.B (460656,5,[1792,65808,263232,459024,460544])))))) (.F 1280 (.F 1160 (.F 1120 (.B (983295,5,[15,65553,983040,983108,983176])) (.B (331861,6,[4096,4101,69649,327680]))) (.F 1200 (.B (489335,4,[119,30471,69905,279620,476228])) (.F 1240 (.B (983295,6,[15,65553,262212,983040,983176])) (.B (768955,7,[45067,69905,559240,720896,768768]))))) (.F 1360 (.F 1320 (.B (768955,6,[45067,47872,48059,69905,559240])) (.B (487509,6,[28672,28677,69649,278596,487429]))) (.F 1400 (.B (356435,6,[28672,28675,69649,327680,344128])) (.F 1440 (.B (489335,6,[69905,279620,292676,292679,458752])) (.B (487505,6,[28672,28673,28753,69649,278592]))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1018:yM N1 117837 tc1018=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1018:G 117837 N1 J1 9:=ePX (Tz:=117837) (Uz:=930738) (mQ:=N24) (Gz:=2080) (Iz:=2210) (Lz:=[(983295,7),(768955,7)]) (yK (yL tc1018) oc1018) (by decide +kernel) (bc z677 (bc z710 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1020:G 1899597 16777215 [983055,986880,61440,15728640,1118481,4473924,8947848] 10:=ePV (Tz:=1899597) (Uz:=14877618) (mQ:=N61) (Gz:=32) (Iz:=32) (Lz:=[(16715775,10)]) (by decide +kernel) (bc (H 0x44e55240d5114d05d448f593 z1018) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1023:G 28240219 N8 [32505887,32537600,1015808,1082401,2164802,8659208,17318416] 10:=ePV (Tz:=28240219) (Uz:=5314212) (mQ:=N57) (Gz:=32) (Iz:=32) (Lz:=[(24895223,10)]) (by decide +kernel) (bc (H 0x1c759330b44f1455113093cd1c65522ca50e2c861454c544610 z807) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1026:G 4024667 N8 J49 10:=ePV (Tz:=4024667) (Uz:=29529764) (mQ:=N67) (Gz:=32) (Iz:=32) (Lz:=[(31389629,10)]) (by decide +kernel) (bc (H 0x1c644e30a5920821c53cd2895113c84d038c61460428748f58b5d3603 z1018) Nz) (by decide +kernel)
def tc1028:TreeB:=(.F 520 (.F 240 (.F 120 (.F 40 (.B (196800,3,J4)) (.F 80 (.B (79872,3,[67584,73728])) (.B (98400,3,[32800,98304])))) (.F 160 (.B (196614,3,[65538,196608])) (.F 200 (.B (196800,3,[192,65600])) (.B (229600,5,J26))))) (.F 360 (.F 280 (.B (588269105,5,J47)) (.F 320 (.B (610880,5,[20480,65600,589824,606720])) (.B (196614,3,[6,65538])))) (.F 440 (.F 400 (.B (301990176,3,[268435712,301989888])) (.B (98400,3,[65600,98304]))) (.F 480 (.B (196806,5,J25)) (.B (1007616960,6,J14)))))) (.F 760 (.F 640 (.F 560 (.B (436535520,6,[65600,33554464,167772384,268763136,436207616])) (.F 600 (.B (301990176,3,[33554464,301989888])) (.B (588269105,5,J35)))) (.F 680 (.B (3247203,6,[98304,1082401,3145731,3148800])) (.F 720 (.B (311436585,6,[9437193,9446400,34604065,301989888])) (.B (113664,5,[33792,101376,106496]))))) (.F 880 (.F 800 (.B (1065493,5,[1048577,1048581,1048597,1064960])) (.F 840 (.B (744128,6,[22528,67648,202944,720896])) (.B (588268081,6,[17825809,17842176,553665040,570425344])))) (.F 960 (.F 920 (.B (30439357,6,[9446697,17825809,17843761,30438400])) (.B (16228623,6,[1081345,2162690,8888584,16228616]))) (.F 1000 (.B (721600,5,[524800,590400,720896])) (.B (235110624,6,J9)))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1028:yM N3 128903515 tc1028=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1028:G 128903515 N3 J0 12:=ePX (Tz:=128903515) (Uz:=944838308) (mQ:=N65) (Gz:=N23) (Iz:=2304812390497) (Lz:=[(519552495,11),(796647159,11),(1004468157,11),(N8,11),(1072726015,11),(1041235936,10),(N18,11)]) (yK (yL tc1028) oc1028) (by decide +kernel) (bc z949 (bc (H 0x1c759330b6d744f1455113096553cd24861444c75814461024655254a69664e z1016) (bc (H 0x1c659230a6d608258e1c55112896553cd3c861438c7583c461028775358b71760374f z1020) (bc (H 0x0 z1023) (bc (H 0x5925106145d35516d7655759718696 z1026) (bc z800 (bc z690 Nz))))))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1031:G 226 255 [195,240,170] 3:=ePV (Tz:=226) (Uz:=29) (mQ:=65535) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1034:G 3990 32767 [3591,4032,28672,9362,18724] 6:=ePV (Tz:=3990) (Uz:=28777) (mQ:=N45) (Gz:=32) (Iz:=34) (Lz:=[(2925,4)]) (by decide +kernel) (bc (H 0xc32472451442c8142206 z1031) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1036:G 130125 N1 J1 8:=ePV (Tz:=130125) (Uz:=918450) (mQ:=N24) (Gz:=133152) (Iz:=137316) (Lz:=[(43690,4),(983295,7),(978670,7)]) (by decide +kernel) (bc (H 0x1433470412451c43c83c22c6 z1031) (bc z677 (bc (H 0x14434a44d0413471c63cc4cf1c33c93454cb48e1c24c8 z1034) Nz))) (by decide +kernel)
lemma z1037:V N25 63987993 J0 8:=H 0x1c658e6d230a08230861075438c10430550d6512892875cf71358b503 z1036
def tc1038:TreeB:=(.F 480 (.F 240 (.F 120 (.F 40 (.B (1632,3,[544,1536])) (.F 80 (.B (1542,3,[514,1536])) (.B (816,3,[544,768])))) (.F 160 (.B (43690,5,[2570,2720,8738,34952])) (.F 200 (.B (4912,5,[544,768,816])) (.B (56540,5,[3084,3280,4112,34952]))))) (.F 360 (.F 280 (.B (1632,3,[1088,1536])) (.F 320 (.B (1638,5,[6,546,1542])) (.B (52974,6,[546,3598,3808,34952])))) (.F 400 (.B (1638,5,[96,546,1632])) (.F 440 (.B (22320,6,[544,1792,1840,4368])) (.B (56797,6,[3341,3536,4369,34952])))))) (.F 720 (.F 600 (.F 520 (.B (1904,5,[272,816,1792])) (.F 560 (.B (33996,3,[1036,1216,32768,32904])) (.B (1911,6,[273,546,1792,1904])))) (.F 640 (.B (1911,6,[546,819,1799,1904])) (.F 680 (.B (1542,3,[1028,1536])) (.B (36590,7,[546,3598,3808,34952]))))) (.F 840 (.F 760 (.B (30583,7,[1799,1904,4369,8738])) (.F 800 (.B (41608,4,[520,640,8704])) (.B (43690,5,[2570,2720,8738,40960])))) (.F 920 (.F 880 (.B (53469,4,[208,4113,32904,53248])) (.B (38092,4,[1036,5312,32904,36864]))) (.F 960 (.B (1911,5,[546,819,1792,1799])) (.B (1542,3,[6,514])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1038:yM 65535 15787 tc1038=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1038:G 15787 65535 [3855,4080,61440,4369,8738,34952] 9:=ePX (Tz:=15787) (Uz:=49748) (mQ:=N37) (Gz:=0) (Iz:=0) (Lz:=[]) (yK (yL tc1038) oc1038) (by decide +kernel) Nz (by decide +kernel)
def tc1040:TreeB:=(.F 320 (.F 160 (.F 80 (.F 40 (.B (394752,3,[131584,393216])) (.B (8738,3,[8194,8224]))) (.F 120 (.B (26214,6,[8738,24582,24672])) (.B (24672,3,[8224,24576])))) (.F 240 (.F 200 (.B (12592,5,[8224,12288,12336])) (.B (657920,3,[131584,655360]))) (.F 280 (.B (24582,3,J11)) (.B (543948,6,[16396,16576,524288,526472]))))) (.F 480 (.F 400 (.F 360 (.B (13107,6,[8738,12291,12336])) (.B (24672,3,[16448,24576]))) (.F 440 (.B (394848,5,[96,1632,131616])) (.B (26214,6,[17476,24582,24672])))) (.F 560 (.F 520 (.B (26212,5,[1540,8736,24580])) (.B (25700,5,[1120,8224,24672]))) (.F 600 (.B (356400,6,[8224,28672,28720,69648])) (.F 640 (.B (61166,7,[8738,43690,57358,57568])) (.B (921102,6,[14,131586,526344,917504])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1040:yM N1 253355 tc1040=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1040:G 253355 N1 [61455,61680,3840,983040,69905,139810,559240] 10:=ePX (Tz:=253355) (Uz:=795220) (mQ:=N60) (Gz:=32) (Iz:=32) (Lz:=[(1044735,10)]) (yK (yL tc1040) oc1040) (by decide +kernel) (bc (H 0x38b34a3093cc48f44e40d4d0 z1038) Nz) (by decide +kernel)
def tc1042:TreeB:=(.F 520 (.F 240 (.F 120 (.F 40 (.B (6291462,3,[2097154,6291456])) (.F 80 (.B (590400,3,[65600,589824])) (.B (98400,3,[65600,98304])))) (.F 160 (.B (196800,3,J4)) (.F 200 (.B (18893394,5,[2099266,N7,18874386,18892800])) (.B (335872320,4,[327680,N13,335544320]))))) (.F 360 (.F 280 (.B (6291462,3,[4194308,6291456])) (.F 320 (.B (6488070,5,[2162690,6291456,6291462])) (.B (3247203,6,[98304,2164802,3145731,3148800])))) (.F 440 (.F 400 (.B (168001632,6,[65600,229376,229472,33587232])) (.B (23091926,6,[21120,2099266,N7,23068694,23091200]))) (.F 480 (.B (3148800,3,[1049600,3145728])) (.B (4215316,4,[16912,20992,4214784])))))) (.F 760 (.F 640 (.F 560 (.B (23091798,7,[2099266,18893394,23068694,23091200])) (.F 600 (.B (3148800,3,[2099200,3145728])) (.B (1007616960,6,J14)))) (.F 680 (.B (196806,5,[6,65602,131204,196614])) (.F 720 (.B (470221248,6,[458752,N13,335872320,469762048])) (.B (6297606,5,[6,2099202,6291462,6293510]))))) (.F 880 (.F 800 (.B (335741312,5,[196608,67174400,335609856,335610112])) (.F 840 (.B (1038121950,7,[14694862,31457310,31488000,69208130,346040650])) (.B (242228455,6,[5248165,7340039,7347200,103812195,236980290])))) (.F 960 (.F 920 (.B (242228455,6,[5248165,7340039,40901665,69208130])) (.B (622872594,5,[18892800,69208066,603998208,620773392]))) (.F 1000 (.B (6291470,5,[2097154,6291456,6291462])) (.B (761289430,6,[6297798,23068694,23091200,692081300])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1042:yM N3 132049243 tc1042=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1042:G 132049243 N3 J0 12:=ePX (Tz:=132049243) (Uz:=941692580) (mQ:=N66) (Gz:=N4) (Iz:=562444578) (Lz:=[(1041235936,10),(23091926,8),(N25,9),(N18,11),(519552015,11)]) (yK (yL tc1042) oc1042) (by decide +kernel) (bc z800 (bc (H 0x1c558b08230824660c30338918454a301607 z623) (bc z1037 (bc z690 (bc (H 0x58f3076d344b54e2c669240a50d6856513c95d05487146cc z1040) Nz))))) (by decide +kernel)
def tc1045:TreeB:=(.F 600 (.F 280 (.F 120 (.F 40 (.B (24672,3,[8224,24576])) (.F 80 (.B (658090,5,[131618,526472,655370,657920])) (.B (12336,3,[8224,12288])))) (.F 200 (.F 160 (.B (24582,3,J11)) (.B (26112,3,J12))) (.F 240 (.B (24672,3,[96,8224])) (.B (12341,5,[5,8224,12288,12305]))))) (.F 440 (.F 360 (.F 320 (.B (24672,3,[16448,24576])) (.B (41120,3,[8224,40960]))) (.F 400 (.B (209715,6,J37)) (.B (44192,5,J36)))) (.F 520 (.F 480 (.B (659086,6,[3712,131586,526472,658944])) (.B (921326,6,[238,131618,526472,917518]))) (.F 560 (.B (157184,5,[131072,132608,139776])) (.B (723865,5,[131584,526472,720905,723712])))))) (.F 920 (.F 760 (.F 680 (.F 640 (.B (155654,5,J38)) (.B (987135,7,[65809,526472,855517,983055,986880]))) (.F 720 (.B (41132,5,[12,8224,40960,41096])) (.B (978670,7,[57344,139810,559240,917518,921088])))) (.F 840 (.F 800 (.B (921326,6,[131618,394854,917518,921088])) (.B (987135,7,[131618,526472,983055,986880,986897]))) (.F 880 (.B (28725,6,[4113,8224,28672,28720])) (.B (24748,5,[136,8224,8236,24576]))))) (.F 1080 (.F 1000 (.F 960 (.B (489335,7,[28672,94481,139810,458759,460544])) (.B (658090,5,[170,131618,526472,655370]))) (.F 1040 (.B (12337,5,[8224,12288,12336])) (.B (157186,5,[24576,131074,132608,139778])))) (.F 1160 (.F 1120 (.B (197393,4,[65809,196609,197376])) (.B (724877,7,[65793,131584,526472,720909,724736]))) (.F 1200 (.B (28791,6,[7,8226,24678,28672])) (.B (723853,7,[131584,197377,526472,720909,723712])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1045:yM N1 580139 tc1045=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1045:G 580139 N1 J8 10:=ePX (Tz:=580139) (Uz:=468436) (mQ:=N58) (Gz:=2080) (Iz:=2146) (Lz:=[(489335,8),(978670,9)]) (yK (yL tc1045) oc1045) (by decide +kernel) (bc (H 0x48f18628328948c40d10428128740a44e28540240844b z912) (bc z994 Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1049:G 23629 65535 [61455,65280,4369,17476,34952] 7:=ePV (Tz:=23629) (Uz:=41906) (mQ:=N44) (Gz:=32) (Iz:=32) (Lz:=[(48059,7)]) (by decide +kernel) (bc (H 0x14534b24814430a2073063cc3c9303 z774) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1051:G 89165 N1 J1 9:=ePV (Tz:=89165) (Uz:=959410) (mQ:=N24) (Gz:=8521760) (Iz:=8792161) (Lz:=[(768955,8),(65535,8),(983295,7),(978670,8)]) (by decide +kernel) (bc (H 0x14534b44e2482463cc4cf3c90c324430a40d3c7 z975) (bc (H 0x0 z1049) (bc z677 (bc z737 Nz)))) (by decide +kernel)
def tc1053:TreeB:=(.F 400 (.F 200 (.F 80 (.F 40 (.B (196800,3,J4)) (.B (N7,3,[16777232,16793600]))) (.F 120 (.B (17843728,5,[1049600,17825808,17843200])) (.F 160 (.B (196806,5,J25)) (.B (18893394,5,[N7,18874386,18892800]))))) (.F 280 (.F 240 (.B (25191192,5,J34)) (.B (229600,5,J26))) (.F 320 (.B (196800,3,[192,65600])) (.F 360 (.B (333824,3,[67584,327680])) (.B (22042132,6,[1049600,5248004,N7,22020116,22041600])))))) (.F 600 (.F 480 (.F 440 (.B (235110624,6,J9)) (.B (1007616960,6,J14))) (.F 520 (.B (588269105,6,J35)) (.F 560 (.B (22042293,6,[22176,1049633,N7,22041600])) (.B (22042293,6,[N7,20992660,22020117,22041600]))))) (.F 720 (.F 640 (.B (22042132,6,[532,1049600,N7,22020116])) (.F 680 (.B (201523392,5,[N13,201326592,201523200])) (.B (196614,3,[6,65538])))) (.F 760 (.B (1014720,5,[30720,67648,991488,1008384])) (.F 800 (.B (196614,3,[65538,196608])) (.B (22038032,5,[N7,17843200,22020112])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1053:yM N3 113174875 tc1053=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1053:G 113174875 N3 J0 12:=ePX (Tz:=113174875) (Uz:=960566948) (mQ:=N65) (Gz:=N17) (Iz:=36013480228) (Lz:=[(23812822,8),(N14,8),(796647159,11),(968913820,8),(N25,10),(N18,11)]) (yK (yL tc1053) oc1053) (by decide +kernel) (bc z946 (bc z638 (bc z780 (bc z947 (bc (H 0x1c658e6d230a08230861075438c10430550d6512892875cf71358b503 z1051) (bc z690 Nz)))))) (by decide +kernel)
namespace Layer1055
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 31)) l
def yBv (rep mask p q r s t u hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor (Nat.sub hi (Nat.xor v u)) (Nat.lor flat a))))) 25)
def yDv (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def yCv (rep mask p q r s t u lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (yDv (yBv rep mask p q r s t u (Nat.shiftLeft rep 30)) ws))
def yL (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>stT (col 5) fun u=>
 stT (packC (fun b=>b.2.1) a) fun k=>yCv rep m p q r s t u k
lemma yO {t u:TreeB} {a:Nat} (x:yM N3 N10 t=true) (y:yM N3 N10 u=true):
 yM N3 N10 (.F a t u)=true:=by rw [yM,x,y];rfl
def stg0:TreeB:=(.F 124 (.F 62 (.F 31 (.B (4215316,3,[16912,4194324,4214784])) (.B (4215316,4,[4194324,4198404,4214784]))) (.F 93 (.B (590400,3,[65600,589824])) (.B (196800,3,J4)))) (.F 186 (.F 155 (.B (4215316,4,[16912,20992,4214784])) (.B (968913820,6,[12595596,29360156,29388800,276832520]))) (.F 217 (.B (541086228,5,[4214784,536870912,536887824,541065236])) (.F 248 (.B (4215316,4,[532,16912,4194324])) (.B (470221248,6,[458752,N13,335872320,469762048]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg0:yM N3 N10 stg0=true:=by decide +kernel
def stg9:TreeB:=(.F 403 (.F 341 (.F 310 (.B (470221248,6,[458752,N13,268697856,470220800])) (.B (590400,3,[524800,589824]))) (.F 372 (.B (1007616960,6,[983040,N13,268697856,1007157760,1007223360])) (.B (196614,3,[65538,196608])))) (.F 465 (.F 434 (.B (235110624,5,[164000,229376,33587232,N13])) (.B (269287872,6,[65600,851968,268959744,269287680]))) (.F 496 (.B (973079485,7,[29,33554465,268435720,436208045,973078528])) (.F 527 (.B (838861749,7,[33554465,268435712,536871440,838860800,838861728])) (.B (974029757,7,[29,33587233,269385992,537395728,973603344]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg9:yM N3 N10 stg9=true:=by decide +kernel
def stg18:TreeB:=(.F 682 (.F 620 (.F 589 (.B (65550,3,[65538,65544])) (.B (196800,3,[131200,196608]))) (.F 651 (.B (4215572,5,[16912,4194324,4214784,4215316])) (.B (973079357,7,[29,268435720,301990185,536871440,973078528])))) (.F 744 (.F 713 (.B (235110437,6,[163877,229376,33587233,67174405,234946560])) (.B (98400,3,[65600,98304]))) (.F 775 (.B (470221120,3,[N13,268894464,469827648])) (.F 806 (.B (335741312,5,[196608,67174400,335609856,335610112])) (.B (726685365,6,[22020117,22041600,553665040,588269105,704643072]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg18:yM N3 N10 stg18=true:=by decide +kernel
def stg27:TreeB:=(.F 961 (.F 899 (.F 868 (.B (973109152,7,[29696,268443904,536887808,570443296,973078528])) (.B (503644256,6,J48))) (.F 930 (.B (196709,5,[33,65600,65605,196608])) (.B (754423,7,[23,98403,524816,590418,753664])))) (.F 1023 (.F 992 (.B (984000,6,[65600,590400,787200,983040])) (.B (196800,3,[192,65600]))) (.F 1054 (.B (973079356,6,[28,33554464,268435720,536871440,973078556])) (.F 1085 (.B (23812822,7,[2164802,17318416,17515024,23068694,23812096])) (.B (590656,5,[65600,589824,590400]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg27:yM N3 N10 stg27=true:=by decide +kernel
def stg36:TreeB:=(.F 1240 (.F 1178 (.F 1147 (.B (604569856,4,[65792,589824,67174400])) (.B (973079485,7,[29,268435720,536871440,939525020,973078528]))) (.F 1209 (.B (N14,7,[491520,34045984,N13,268697856,503316480])) (.B (335872256,5,[327680,67174400,335872000])))) (.F 1302 (.F 1271 (.B (272659220,6,[16912,4194324,4222976,268435456,268443904])) (.B (984000,6,[65600,524800,787200,983040]))) (.F 1333 (.B (973079485,6,[268435720,268435741,301990185,536871440,973078528])) (.F 1364 (.B (235110624,6,J9)) (.B (201523200,3,[196608,67174400]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg36:yM N3 N10 stg36=true:=by decide +kernel
def stg45:TreeB:=(.F 1519 (.F 1457 (.F 1426 (.B (335872320,4,[327680,N13,335544320])) (.B (839647797,6,[21,33554465,269221888,537395728,805831184,838860800]))) (.F 1488 (.B (852928,6,[65600,524800,851968,852736])) (.B (604832064,5,[851968,N13,604504064])))) (.F 1581 (.F 1550 (.B (79872,3,[67584,73728])) (.B (974029757,6,[29,33587233,704643765,806257432,973078528]))) (.F 1612 (.B (101376,3,[67584,98304])) (.F 1643 (.B (196614,3,[6,65538])) (.B (1007616960,6,[983040,N13,268697856,1007157760,1007616512]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg45:yM N3 N10 stg45=true:=by decide +kernel
def stg54:TreeB:=(.F 1798 (.F 1736 (.F 1705 (.B (838861749,6,[21,33554465,268435712,536871440,838860800])) (.B (N25,6,[63992865,63992893,276832520,553665040,1003487261]))) (.F 1767 (.B (974029757,6,[29,269385992,302940457,806257432,973078528])) (.B (202752,3,[67584,196608])))) (.F 1860 (.F 1829 (.B (301990176,3,[268435712,301989888])) (.B (235077728,6,[196608,N13,201523264,234881024]))) (.F 1891 (.B (23812822,7,[2164802,17318416,17515024,23091200,23789590])) (.F 1922 (.B (873005056,4,[67174400,269025280,537460736])) (.B (301990176,3,[288,268435712]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg54:yM N3 N10 stg54=true:=by decide +kernel
def stg63:TreeB:=(.F 2077 (.F 2015 (.F 1984 (.B (29389724,5,[N7,25191192,29360156,29388800])) (.B (302022688,3,[268468224,301989888]))) (.F 2046 (.B (201523200,3,[67174400,201326592])) (.B (1014720,7,[67648,96320,541184,811776,983040])))) (.F 2139 (.F 2108 (.B (470221248,6,[N13,268697856,469762048,469762496])) (.B (449852845,7,[13631501,13644800,34604065,276832520,449852416]))) (.F 2170 (.B (762010326,7,[720896,21648020,23068694,90265666,554189328,740362306])) (.F 2201 (.B (N14,6,[33587232,N13,268927232,436634016,503316480])) (.B (4936276,7,[65600,541200,720896,4194324,4214784]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg63:yM N3 N10 stg63=true:=by decide +kernel
def stg72:TreeB:=(.F 2356 (.F 2294 (.F 2263 (.B (974029757,6,[29,33587233,268435485,269385992,537395728,973078528])) (.B (503808495,7,[33587233,67174466,268927240,268927247,503316480]))) (.F 2325 (.B (873268032,6,[851968,N13,335872320,872415232])) (.B (1014720,5,[67648,96320,991488,1008384])))) (.F 2418 (.F 2387 (.B (6494406,5,[196608,2164802,6291462,6363202])) (.B (98400,3,[96,65600]))) (.F 2449 (.B (197056,5,[65600,196608,196800])) (.F 2480 (.B (N14,6,[491520,33587232,N13,234881248,503316480])) (.B (590784,5,[65600,589824,590336,590592]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg72:yM N3 N10 stg72=true:=by decide +kernel
def stg81:TreeB:=(.F 2635 (.F 2573 (.F 2542 (.B (196709,5,[5,65600,196608,196641])) (.B (79872,3,[6144,67584]))) (.F 2604 (.B (610880,5,[20480,65600,589824,606720])) (.B (973079485,6,[33554465,268435741,536871440,704643765,973078528])))) (.F 2697 (.F 2666 (.B (973079356,6,[28,800,33554464,268435720,536871440])) (.B (32472030,7,[9380104,17318416,31457310,31524958,31553602]))) (.F 2728 (.B (646752,5,[56352,67648,541184,622592])) (.F 2759 (.B (503578656,5,[262176,33554464,268697600,335806464])) (.B (229607,5,[32801,65607,164005,229376]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg81:yM N3 N10 stg81=true:=by decide +kernel
def stg90:TreeB:=(.F 2914 (.F 2852 (.F 2821 (.B (503808495,7,[491520,67174479,100761699,268697864,503316480])) (.B (14768724,7,[16912,2164800,8454144,14745620,14768128]))) (.F 2883 (.B (744128,6,[541184,608832,720896,743424])) (.B (4397060,5,[67584,131076,196608,4194308])))) (.F 2976 (.F 2945 (.B (604570368,5,[589824,67174400,604045312,604045568])) (.B (202752,3,[6144,67584]))) (.F 3007 (.B (772342325,7,[21,524853,589824,33554465,67174400,537461264])) (.F 3038 (.B (974029757,6,[29,33587233,268435464,269385992,537395728,973078557])) (.B (852672,5,[524800,589824,590400,851968]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg90:yM N3 N10 stg90=true:=by decide +kernel
def stg99:TreeB:=(.F 3193 (.F 3131 (.F 3100 (.B (721622,6,[524816,590418,720896,720918])) (.B (449852845,6,[13631501,34604065,173020325,282080520,436207616]))) (.F 3162 (.B (470221248,6,[458752,N13,134348928,469762048])) (.B (N14,6,[34045984,N13,234881248,268927232,503316480])))) (.F 3255 (.F 3224 (.B (470090268,6,[28,528,67174400,268763144,469827612])) (.B (301990176,3,[33554464,301989888]))) (.F 3286 (.B (15555092,7,[541200,2164736,9240576,14680084,15554560])) (.F 3317 (.B (7576615,5,[229376,2164738,7340039,7380001])) (.B (23812822,6,[720896,18942034,19483218,23091200,23136342]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg99:yM N3 N10 stg99=true:=by decide +kernel
def stg108:TreeB:=(.F 3472 (.F 3410 (.F 3379 (.B (121344,5,[16896,67584,88064,98304])) (.B (503808495,7,[15,67174466,234881255,302481705,503316480]))) (.F 3441 (.B (196806,5,[6,65602,131204,196614])) (.B (503808495,7,[33587233,67174466,268927240,336036175,503316480])))) (.F 3534 (.F 3503 (.B (503808495,6,[426413,33587233,67174466,268927240,268927247])) (.B (32472030,7,[2164802,9380104,17318416,31553602,32448798]))) (.F 3565 (.B (470221248,6,[458752,268697856,335872320,469762048])) (.F 3596 (.B (973079485,6,[29,33554465,436208045,805307160,973078528])) (.B (98400,3,[32800,98304]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg108:yM N3 N10 stg108=true:=by decide +kernel
def stg117:TreeB:=(.F 3751 (.F 3689 (.F 3658 (.B (N14,6,[N13,201326784,268927232,503316480])) (.B (N14,7,[480,491520,33587232,N13,268697856]))) (.F 3720 (.B (642656,6,[19456,67648,101472,622592])) (.B (973079485,5,[29,429,33554465,805307160])))) (.F 3813 (.F 3782 (.B (N14,7,[491520,100761696,335872320,503316480])) (.B (197204,5,[528,65600,65620,196608]))) (.F 3844 (.B (201529344,5,[6144,202752,67176448])) (.F 3875 (.B (23812822,7,[720896,4329604,17318416,23068694,23091200])) (.B (1041235936,6,[33618976,67176512,336570688,806347520,1040187392]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg117:yM N3 N10 stg117=true:=by decide +kernel
def stg126:TreeB:=(.F 4030 (.F 3968 (.F 3937 (.B (973109152,6,[29696,268443904,436221344,570443296,973078528])) (.B (436506624,3,[33591296,134479872,268730368,436207616]))) (.F 3999 (.B (6494406,6,[198,196608,2164802,6291462])) (.B (772506359,7,[23,688821,753664,100761699,537395728])))) (.F 4092 (.F 4061 (.B (23812822,7,[2164802,17318416,23068694,23789590,23812096])) (.B (N18,6,[31,951229,100761699,269451528,806322968]))) (.F 4123 (.B (6494406,5,[196608,4329604,6291462,6363202])) (.F 4154 (.B (6494406,6,[2164802,6291462,6363202,6488070])) (.B (436634016,5,[33587232,268697856,436207616,436208032]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg126:yM N3 N10 stg126=true:=by decide +kernel
def stg135:TreeB:=(.F 4340 (.F 4247 (.F 4216 (.B (492015,5,[65602,98403,491784,491791])) (.B (98656,5,[65600,98304,98400]))) (.F 4278 (.B (590784,5,[192,65600,589824,590336])) (.F 4309 (.B (436208045,5,[33554465,268435720,436207616,436208032])) (.B (229600,5,J26))))) (.F 4402 (.F 4371 (.B (196614,3,[131076,196608])) (.B (1006632990,4,[30,268435464,335544330,536870928]))) (.F 4433 (.B (503808495,7,[34045985,67174466,268927240,268927247,503316480])) (.F 4464 (.B (503644576,7,[327680,33882144,67174400,302317856,503316480])) (.B (229607,6,[7,65602,98403,229383]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg135:yM N3 N10 stg135=true:=by decide +kernel
def tc1055:TreeB:=(.F 2232 (.F 1116 (.F 558 (.F 279 stg0 stg9) (.F 837 stg18 stg27)) (.F 1674 (.F 1395 stg36 stg45) (.F 1953 stg54 stg63))) (.F 3348 (.F 2790 (.F 2511 stg72 stg81) (.F 3069 stg90 stg99)) (.F 3906 (.F 3627 stg108 stg117) (.F 4185 stg126 stg135))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1055:yM N3 N10 tc1055=true:=(yO (a:=2232) (yO (a:=1116) (yO (a:=558) (yO (a:=279) ostg0 ostg9) (yO (a:=837) ostg18 ostg27)) (yO (a:=1674) (yO (a:=1395) ostg36 ostg45) (yO (a:=1953) ostg54 ostg63))) (yO (a:=3348) (yO (a:=2790) (yO (a:=2511) ostg72 ostg81) (yO (a:=3069) ostg90 ostg99)) (yO (a:=3906) (yO (a:=3627) ostg108 ostg117) (yO (a:=4185) ostg126 ostg135))))
abbrev coreR:List St:=(((yA N3 N10 [(N14,8),(N25,9),(23812822,9),(N18,11)] J0).sublists.filter (okRoot N62 8521760 8796388 12)).map (fun l=>⟨0,Nat.sub 8796388 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL N3 N62 8521760 11)
abbrev funR (i:Nat) (z:St):Bool:= !yN (speedB tc1055 (yL tc1055)) N3 N10 939595428 N62 8521760 i z.ls z.pz z.ws
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 5).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece5:((kidsR.drop 5).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece7:((kidsR.drop 7).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece8:((kidsR.drop 8).take 3).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece11:((kidsR.drop 11).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece12:((kidsR.drop 12).take 7).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece19:(kidsR.drop 19).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 12)=true:=expandV (speedB tc1055 (yL tc1055)) N3 N10 939595428 N62 8521760 9 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 11) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=5) piece5 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=7) piece7 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=8) piece8 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=11) piece11 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=12) piece12 piece19))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1055:G N10 N3 J0 12:=ePX (Tz:=N10) (Uz:=939595428) (mQ:=N62) (Gz:=8521760) (Iz:=8796388) (Lz:=[(N14,8),(N25,9),(23812822,9),(N18,11)]) (yK (yL tc1055) oc1055) (by decide +kernel) (bc z638 (bc z1037 (bc z1005 (bc z690 Nz)))) wholer
end Layer1055
open Layer1055 (z1055)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1058:G 1555860 16777215 [4032,258048,16515072,266305,532610,1065220,4260880,8521760] 10:=ePV (Tz:=1555860) (Uz:=15221355) (mQ:=N61) (Gz:=32) (Iz:=32) (Lz:=[(8255455,10)]) (by decide +kernel) (bc (H bQ30 z799) Nz) (by decide +kernel)
def tc1071:TreeB:=(.F 520 (.F 240 (.F 120 (.F 40 (.B (21013,3,[21,16912,20481])) (.F 80 (.B (17941,3,[21,1025,16912,17408])) (.B (23060,3,[2068,16912,22528])))) (.F 160 (.B (21013,3,[21,4101,16912,20481])) (.F 200 (.B (295200,3,[262400,294912])) (.B (23058,3,[18,2050,16912,22528]))))) (.F 360 (.F 280 (.B (957,4,[29,33,528,792])) (.F 320 (.B (951100,6,[28,32800,262408,524816,950300])) (.B (951229,6,[29,32801,262408,524816,950800])))) (.F 440 (.F 400 (.B (21013,3,[21,532,16912,20481])) (.B (295213,4,[13,288,32801,262408,294912]))) (.F 480 (.B (951229,5,[29,32801,787224,950800])) (.B (295213,5,[13,262408,262412,294912])))))) (.F 760 (.F 640 (.F 560 (.B (1014750,6,[30,30720,270600,541200,985154])) (.F 600 (.B (710325,5,[21504,33825,541200,688128,688149])) (.B (426413,4,[13,32801,425984,426248])))) (.F 680 (.B (23060,3,[20,2068,16912,22528])) (.F 720 (.B (951229,6,[29,32801,262408,426413,950272])) (.B (426413,5,[32801,262408,425984,426400]))))) (.F 880 (.F 800 (.B (821,3,[21,33,293,784])) (.F 840 (.B (295200,3,[32,32800,294912])) (.B (951229,5,[32801,262408,524816,950301,950305])))) (.F 960 (.F 920 (.B (951229,6,[29,32801,524816,787224,950272])) (.B (820149,6,[21,949,32801,262400,524816]))) (.F 1000 (.B (951229,6,[29,32801,524816,688821,950272])) (.B (23360,3,[2368,17152,22528])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1071:yM N1 59673 tc1071=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1071:G 59673 N1 [31,31744,1015808,33825,67650,270600,541200] 9:=ePX (Tz:=59673) (Uz:=988902) (mQ:=N26) (Gz:=32) (Iz:=34) (Lz:=[(951229,7)]) (yK (yL tc1071) oc1071) (by decide +kernel) (bc (H 0x1c424314120244c4cb3c948a488107145486 z197) Nz) (by decide +kernel)
def tc1075:TreeB:=(.F 1800 (.F 880 (.F 440 (.F 200 (.F 80 (.F 40 (.B (25113,3,[25,16912,24577])) (.B (168960,3,[135168,163840]))) (.F 120 (.B (17945,3,[25,1025,16912,17408])) (.F 160 (.B (12976128,3,[393216,4325376])) (.B (196800,3,[131200,196608]))))) (.F 320 (.F 240 (.B (393228,3,[131076,393216])) (.F 280 (.B (656000,3,[131200,655360])) (.B (27216,3,[2128,16912,26624])))) (.F 360 (.B (405504,3,[135168,393216])) (.F 400 (.B (164000,3,J17)) (.B (17825849,3,[25,1048609,17825808])))))) (.F 640 (.F 520 (.F 480 (.B (426413,5,[131204,164005,425984,425997])) (.B (980925,7,[29,135300,541200,950272,980001]))) (.F 560 (.B (393600,3,[262400,393216])) (.F 600 (.B (207040,5,[10240,131200,196608,198720])) (.B (28340091,5,[27,27648,1049633,N7,28313666]))))) (.F 760 (.F 680 (.B (393600,3,[384,131200])) (.F 720 (.B (947100,6,[28,135324,159876,541200,917504])) (.B (14024736,5,[393216,1048608,4325376,13762560])))) (.F 800 (.B (980925,7,[29,135300,193701,541200,950272])) (.F 840 (.B (947100,6,[135300,541200,917504,917532,946176])) (.B (9601184,5,[131200,163840,1212448,9437184]))))))) (.F 1320 (.F 1080 (.F 960 (.F 920 (.B (393600,3,[131200,393216])) (.B (407616,5,[2112,135168,145408,393216]))) (.F 1000 (.B (21626880,3,[655360,4325376])) (.F 1040 (.B (196614,3,[131076,196608])) (.B (393261,5,[33,131076,131085,393216]))))) (.F 1200 (.F 1120 (.B (393228,3,[131076,131084,393216])) (.F 1160 (.B (6488064,3,[196608,4325376])) (.B (656000,3,[640,131200])))) (.F 1240 (.B (1014750,7,[30720,135300,541200,983040,985182])) (.F 1280 (.B (12976128,3,[393216,8650752])) (.B (680576,5,[24576,131200,655360,672256])))))) (.F 1560 (.F 1440 (.F 1360 (.B (14057888,5,[295200,425984,1081376,4325504])) (.F 1400 (.B (656000,3,[131072,524800,655360])) (.B (393385,5,[131200,131209,393216,393249])))) (.F 1480 (.B (951229,6,[29,131204,950305,950800])) (.F 1520 (.B (980925,7,[62497,135300,135325,541200,950272])) (.B (25113,3,[25,536,16912,24577]))))) (.F 1680 (.F 1600 (.B (196800,3,[192,131200])) (.F 1640 (.B (25113,3,[25,8201,16912,24577])) (.B (656000,3,[131200,655360,655872])))) (.F 1720 (.B (426157,5,[13,32801,131085,131204,425984])) (.F 1760 (.B (12976128,3,[4325376,12582912])) (.B (393376,3,[131200,393216,393248])))))))) (.F 2720 (.F 2240 (.F 2000 (.F 1880 (.F 1840 (.B (947100,6,[135300,135324,541200,917504,946176])) (.B (393228,3,[12,131072,131076]))) (.F 1920 (.B (947100,6,[135300,135324,159876,541200,917504])) (.F 1960 (.B (918400,5,[524800,656000,917504])) (.B (17825849,3,[25,1048609,16777232,17825808]))))) (.F 2120 (.F 2040 (.B (405504,3,[135168,143360,393216])) (.F 2080 (.B (393612,5,[12,131204,393228])) (.B (918428,5,[131204,656020,917504,917532])))) (.F 2160 (.B (951229,6,[29,131204,164005,656020,950272])) (.F 2200 (.B (196800,3,J4)) (.B (393228,3,[262152,393216])))))) (.F 2480 (.F 2360 (.F 2280 (.B (27160,3,[24,2072,16912,26624])) (.F 2320 (.B (407616,5,[135168,145408,393216,395328])) (.B (682688,6,[26624,131200,655360,657472,672256])))) (.F 2400 (.B (14024736,5,[393216,1441824,4325376,13762560])) (.F 2440 (.B (942592,4,[24576,541184,672256,917504])) (.B (27154,4,[2050,16912,26624,27136]))))) (.F 2600 (.F 2520 (.B (164000,3,[32800,163840])) (.F 2560 (.B (17945,4,[25,1025,1033,17408])) (.B (1014750,7,[30720,135300,202974,541200,983040])))) (.F 2640 (.B (29208,3,[4120,16912,28672])) (.F 2680 (.B (164000,3,[160,131200])) (.B (405504,3,[270336,393216]))))))) (.F 3160 (.F 2920 (.F 2800 (.F 2760 (.B (947072,5,[28672,541184,676480,917504,921728])) (.B (947072,6,[28672,135296,405888,917504]))) (.F 2840 (.B (684544,5,[135168,159744,655360,672256])) (.F 2880 (.B (14057888,5,[425984,4325504,5406880,14057472])) (.B (980925,7,[62497,135300,541200,950272,950301]))))) (.F 3040 (.F 2960 (.B (14057901,6,[425984,1081377,4325517,13762692])) (.F 3000 (.B (473536,5,[135296,202944,458752,473088])) (.B (524857,3,[25,524321,524816])))) (.F 3080 (.B (405504,3,[12288,135168])) (.F 3120 (.B (946816,5,[28672,135296,541184,672256,917504])) (.B (146443,6,[1025,2050,131072,135168,146432])))))) (.F 3400 (.F 3280 (.F 3200 (.B (947072,5,[135296,676480,917504,946176])) (.F 3240 (.B (393600,3,[384,262400])) (.B (30409661,5,[29,1048609,16777744,26215225,30408704])))) (.F 3320 (.B (426413,5,[13,32801,131204,425997,426116])) (.F 3360 (.B (947100,6,[135300,159876,541200,917504,917532])) (.B (420544,6,[26624,131200,133312,148096,393216]))))) (.F 3520 (.F 3440 (.B (1014750,7,[67678,135300,161924,541200,983040])) (.F 3480 (.B (980925,7,[29,62497,135300,950272,967184])) (.B (13631529,3,[1048609,4194313,13631488])))) (.F 3560 (.B (14057888,5,[425984,4325504,12583296,13631488])) (.F 3600 (.B (146443,6,[1025,2050,131072,135168,135179])) (.B (164009,5,[9,131200,163840,163873])))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1075:yM N8 6150293 tc1075=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1075:G 6150293 N8 [31,31744,1015808,32505856,1082401,2164802,4329604,17318416] 11:=ePX (Tz:=6150293) (Uz:=27404138) (mQ:=bQ29) (Gz:=2080) (Iz:=2210) (Lz:=[(1014750,9),(31359933,9)]) (yK (yL tc1075) oc1075) (by decide +kernel) (bc (H 0x2021842431c118620810724548e4104cf44d48a4cb449 z127) (bc (H 0x2022441431c15c660850758548e4d04cf44d58c60b5c9 z127) Nz)) (by decide +kernel)
namespace Layer1077
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 37)) l
def yBv (rep mask p q r s t u hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 36))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor (Nat.sub hi (Nat.xor v u)) (Nat.lor flat a))))) 31)
def yDv (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def yCv (rep mask p q r s t u lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (yDv (yBv rep mask p q r s t u (Nat.shiftLeft rep 36)) ws))
def yL (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>stT (col 5) fun u=>
 stT (packC (fun b=>b.2.1) a) fun k=>yCv rep m p q r s t u k
lemma yO {t u:TreeB} {a:Nat} (x:yM N0 N2 t=true) (y:yM N0 N2 u=true):
 yM N0 N2 (.F a t u)=true:=by rw [yM,x,y];rfl
def stg0:TreeB:=(.F 185 (.F 74 (.F 37 (.B (1573248,3,[1048832,1572864])) (.B (3146496,3,[1048832,3145728]))) (.F 111 (.B (1311040,3,[1048832,1310720])) (.F 148 (.B (44745013995,6,[33562754,721420331,721596416,N20,N27,44023414784])) (.B (21482178304,6,[7340032,N5,21474836480,N55]))))) (.F 259 (.F 222 (.B (34527643682,5,[33554434,167903232,34359738368,34359871520,34527510562])) (.B (17185638144,6,[1048832,5767168,17180393472,17185637376]))) (.F 296 (.B (3187072,5,[40960,1048832,3145728,3154048])) (.F 333 (.B (18253612096,3,[17179870208,N51])) (.B (61203521088,7,[233472,N28,34359871488,35433617472,N11]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg0:yM N0 N2 stg0=true:=by decide +kernel
def stg10:TreeB:=(.F 444 (.F 407 (.B (3194880,3,[1064960,3145728])) (.B (46892497643,5,[721420331,721596416,N20,N27,46204461186]))) (.F 481 (.B (17193502464,6,[1048832,13631488,17188257792,17193501696])) (.F 518 (.B (61218229881,7,[57,N15,17194812432,34368129056,61211674656])) (.B (N16,8,[12058624,45621378,N6,N4,771751982,771940352])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg10:yM N0 N2 stg10=true:=by decide +kernel
def stg15:TreeB:=(.F 666 (.F 592 (.B (470810624,3,[68157440,269484032])) (.F 629 (.B (N16,8,[12058624,34087042,N6,N4,771940352,783810606])) (.B (3145740,3,[12,1048580])))) (.F 703 (.B (699816224,8,[1065216,11796480,17043456,N4,687865888,699813888])) (.F 740 (.B (30070015488,6,[5242880,4296015872,17185113088,30070013952])) (.B (N16,8,[12058624,34087042,N6,N4,771940352,772817198])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg15:yM N0 N2 stg15=true:=by decide +kernel
def stg21:TreeB:=(.F 851 (.F 814 (.B (154161152,5,[1064960,3145728,19927040,150994944])) (.B (167905314,3,[133152,33554434,167772194,167903232]))) (.F 888 (.B (30072112896,6,[7340032,N5,30064771072,30068966400])) (.F 925 (.B (46892497643,7,[721420331,721596416,N20,2181046402,11995755211,46170898432])) (.B (18253612096,3,[1073741888,N51])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg21:yM N0 N2 stg21=true:=by decide +kernel
def stg26:TreeB:=(.F 1073 (.F 999 (.B (17616251954,7,[133152,33562626,436207666,436379648,17448305680,17616076850])) (.F 1036 (.B (N16,8,[12058624,34087042,N6,549062688,771751982,771940352])) (.B (35433480297,3,[41,N22,35433480224])))) (.F 1110 (.B (12888047616,3,[3145728,4296015872])) (.F 1147 (.B (N16,8,[12058624,34087042,N6,613566756,771751982,771940352])) (.B (766958445,8,[11796480,17043521,N6,N4,754974765,755159040])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg26:yM N0 N2 stg26=true:=by decide +kernel
def stg32:TreeB:=(.F 1258 (.F 1221 (.B (30070014976,5,[5242880,4296015872,N30,30070013952])) (.B (15732480,6,[1048832,8390656,12585984,15728640]))) (.F 1295 (.B (52613353065,7,[N22,17179870208,N41,N52,52613353024])) (.F 1332 (.B (17185112832,5,[17179869184,17184064000,17185112064])) (.B (32220120960,6,[7864320,N5,N30,32212779136,32213827968])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg32:yM N0 N2 stg32=true:=by decide +kernel
def stg37:TreeB:=(.F 1480 (.F 1406 (.B (15732480,6,[1048832,9439488,12585984,15728640])) (.F 1443 (.B (11537152,5,[8390656,9439488,11534336])) (.B (13962052416,5,[2359872,3407872,N39,N5])))) (.F 1517 (.B (61203287161,7,[57,N56,18253612113,N41,N11])) (.F 1554 (.B (36121483296,6,[687865888,1090523136,N27,35433480192,36121481216])) (.B (9439488,3,[8390656,9437184])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg37:yM N0 N2 stg37=true:=by decide +kernel
def stg43:TreeB:=(.F 1776 (.F 1665 (.F 1628 (.B (3145740,3,[1048580,3145728])) (.B (1331200,3,[1064960,1310720]))) (.F 1702 (.B (170917894,5,[1048580,3145728,36700162,167772160])) (.F 1739 (.B (3203200,5,[8320,1064960,1105920,3145728])) (.B (11717376,6,[180224,1065216,3195648,11534336]))))) (.F 1850 (.F 1813 (.B (1311040,3,[262208,1310720])) (.B (28991141568,7,[110592,N47,2147491968,N28,28991139840]))) (.F 1887 (.B (N48,6,[57,N22,N56,61203286048])) (.F 1924 (.B (N48,7,[57,N22,N56,26843547225,N11])) (.B (N31,7,[29,N32,17187472400,18261214289,N12]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg43:yM N0 N2 stg43=true:=by decide +kernel
def stg53:TreeB:=(.F 2035 (.F 1998 (.B (9440512,5,[1048832,9437184,9439488])) (.B (21477983744,5,[3145728,4296015872,21475885056,21475886080]))) (.F 2072 (.B (N16,8,[12058624,N6,102261126,N4,771751982,771940352])) (.F 2109 (.B (13962052416,6,J50)) (.B (3408704,5,[262208,1311040,3407872])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg53:yM N0 N2 stg53=true:=by decide +kernel
def stg58:TreeB:=(.F 2257 (.F 2183 (.B (3146496,3,[768,1048832])) (.F 2220 (.B (30072112896,6,[N5,N30,30064771072,30064772864])) (.B (N48,7,[57,N22,18253612113,N41,N11])))) (.F 2294 (.B (46892497643,7,[721420331,721596416,721599211,N20,2181046402,N27])) (.F 2331 (.B (N48,6,[57,1625,N22,N56,N41])) (.B (52613353065,6,[41,N22,17179870208,N41,N52])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg58:yM N0 N2 stg58=true:=by decide +kernel
def stg64:TreeB:=(.F 2442 (.F 2405 (.B (N16,7,[12058624,N6,579479714,613566756,771751982,771940352])) (.B (1572870,3,[1048580,1572864]))) (.F 2479 (.B (13961789504,5,[3145728,1073741888,4296015872,13959692288])) (.F 2516 (.B (11717376,5,[180224,183040,1065216,11667456])) (.B (11537196,6,[1048836,8390688,11534336,11537152])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg64:yM N0 N2 stg64=true:=by decide +kernel
def stg69:TreeB:=(.F 2664 (.F 2590 (.B (3146508,5,[12,1048836,3145740])) (.F 2627 (.B (9439488,3,[1048832,9437184,9439232])) (.B (N19,6,J51)))) (.F 2701 (.B (64440241920,6,[15728640,N5,N30,64432900096,64433948928])) (.F 2738 (.B (N48,7,[57,N56,N41,60129545784,N11])) (.B (1107072,5,[1049600,1057920,1064960,1105920])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg69:yM N0 N2 stg69=true:=by decide +kernel
def stg75:TreeB:=(.F 2849 (.F 2812 (.B (9603328,5,[163840,1048832,9437184,9570304])) (.B (3146057,5,[65,1048832,1048841,3145728]))) (.F 2886 (.B (61102862010,6,[33562754,973078586,973316096,17448371216,60666546208])) (.F 2923 (.B (766958445,8,[11796480,28577857,N6,N4,754974765,755159040])) (.B (61203521088,6,[233472,N47,N28,35433617472,N11])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg75:yM N0 N2 stg75=true:=by decide +kernel
def stg80:TreeB:=(.F 3071 (.F 2997 (.B (N19,6,[N39,N5,17187472384,N12,31146116096])) (.F 3034 (.B (714737954,7,[1048832,9961472,34078722,546965536,704643106,714735616])) (.B (27262989312,6,[419430400,419442688,1090523136,17448305664,26843553792])))) (.F 3108 (.B (36155043938,7,[721420322,721563648,1090523200,34896740384,35433480192,36121481312])) (.F 3145 (.B (9963942,6,[38,1048836,1573254,9961472])) (.B (721599211,5,[16781377,33562754,570566818,721420331,721596416])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg80:yM N0 N2 stg80=true:=by decide +kernel
def stg86:TreeB:=(.F 3367 (.F 3256 (.F 3219 (.B (46892497643,7,[721420331,721596416,N20,2181046402,35987265633,46170898432])) (.B (11799405,7,[45,1311045,8390688,9439524,11796480]))) (.F 3293 (.B (N19,6,[7602176,N39,N5,17187472384,N12])) (.F 3330 (.B (1048856,3,[264,1048832])) (.B (3728256,5,[57344,58240,1065216,3678336]))))) (.F 3441 (.F 3404 (.B (204472320,3,[3145728,68157440])) (.B (1171456,4,[1056768,1064960,1114112]))) (.F 3478 (.B (52613553216,4,[17180070912,51539807232,N52])) (.F 3515 (.B (1311040,3,[320,1048832])) (.B (12249984,6,[188416,1065216,12058624,12066944,12191744]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg86:yM N0 N2 stg86=true:=by decide +kernel
def stg96:TreeB:=(.F 3626 (.F 3589 (.B (N19,7,[7602176,N39,N5,N30,N12,31146115072])) (.B (3194880,3,[49152,1064960]))) (.F 3663 (.B (704788515,6,[4097,33566723,537004064,704643107,704786432])) (.F 3700 (.B (697325600,7,[1064960,16781312,546310176,687865888,697323520])) (.B (31143757632,6,[1073741888,N5,17185113088,N12,31143755776])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg96:yM N0 N2 stg96=true:=by decide +kernel
def stg101:TreeB:=(.F 3848 (.F 3774 (.B (9439488,3,[2304,1048832])) (.F 3811 (.B (61218229881,6,[57,17194812432,18268554321,51554552880,N11])) (.B (31632775005,7,[486539293,N21,4782674180,17455973392,31206686980,31481742612])))) (.F 3885 (.B (3146496,3,[2097664,3145728])) (.F 3922 (.B (3728256,5,[49920,57344,1065216,3670016])) (.B (30072112896,6,[7340032,N30,25776096768,30064771072])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg101:yM N0 N2 stg101=true:=by decide +kernel
def stg107:TreeB:=(.F 4033 (.F 3996 (.B (504381726,5,[N6,269484048,303038482,503332864])) (.B (9619456,5,[1064960,1228800,9437184,9570304]))) (.F 4070 (.B (63250345658,6,[973078586,973316096,17448371216,N27,62310588546])) (.F 4107 (.B (766958445,8,[11796480,N6,85217605,N4,754974765,755159040])) (.B (766958445,8,[11796480,17043521,N6,548800544,754974765,755159040])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg107:yM N0 N2 stg107=true:=by decide +kernel
def stg112:TreeB:=(.F 4255 (.F 4181 (.B (18168393402,6,[34087042,N4,973078586,973316096,17179869184,17463575568])) (.F 4218 (.B (5243264,3,[1048832,5242880,5243008])) (.B (3728256,6,[57344,1065216,3195648,3670016])))) (.F 4292 (.B (766958445,8,[11796480,17043521,N4,698784361,754974765,755159040])) (.F 4329 (.B (1163264,3,[1064960,1114112])) (.B (1573248,3,[384,1048832])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg112:yM N0 N2 stg112=true:=by decide +kernel
def stg118:TreeB:=(.F 4440 (.F 4403 (.B (62159822457,8,[956301369,956534784,N20,17448371216,35987265633,N11])) (.B (1163264,3,[49152,1064960]))) (.F 4477 (.B (33294251968,8,[1074008128,2148016256,4296032512,17188062208,17188123648,33285996544])) (.F 4514 (.B (35433480297,4,[41,73,N22])) (.B (62159822457,6,[956534784,17448371216,N27,35987128353,N11])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg118:yM N0 N2 stg118=true:=by decide +kernel
def stg123:TreeB:=(.F 4662 (.F 4588 (.B (52625934441,6,[41,N22,17192452096,34368129056,51547998240,N52])) (.F 4625 (.B (5243648,3,[768,4194816])) (.B (13962051657,6,[2359369,3407872,N15,4296015881,13959692288])))) (.F 4699 (.B (1056698302,8,[34087042,N6,N4,771943342,1040187454,1040441344])) (.F 4736 (.B (N19,7,[7602176,N39,1081344064,N5,N30,N12])) (.B (18161993762,7,[973078562,973209600,17213947906,17457217536,17725261856])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg123:yM N0 N2 stg123=true:=by decide +kernel
def stg129:TreeB:=(.F 4847 (.F 4810 (.B (N31,7,[N15,4296016157,17187472400,31139561732])) (.B (3146057,5,[9,1048832,3145728,3145793]))) (.F 4884 (.B (64356335355,7,[989855803,N21,18185434128,19644884114,52360580144,63350767616])) (.F 4921 (.B (7604032,6,[262208,1048832,4457536,7602176])) (.B (18262136832,5,[135168,1073745920,17188257792,N51])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg129:yM N0 N2 stg129=true:=by decide +kernel
def stg134:TreeB:=(.F 5069 (.F 4995 (.B (N16,8,[12058624,34087042,N6,N4,771751982,772989188])) (.F 5032 (.B (3728256,6,[532608,1065216,3670016,3670912])) (.B (3194880,3,[2129920,3145728])))) (.F 5106 (.B (52613553216,5,[200704,N28,51539807232,N52])) (.F 5143 (.B (1056698302,7,[34087042,N6,351880468,821759024,1040187454,1040441344])) (.B (N31,7,[N15,N32,17187472400,17187472413,N12])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg134:yM N0 N2 stg134=true:=by decide +kernel
def stg140:TreeB:=(.F 5254 (.F 5217 (.B (704817834,4,[174720,33562754,537004064,704815104])) (.B (766958445,8,[11796480,17043521,N6,N4,754974765,756207876]))) (.F 5291 (.B (28991141568,6,[110592,N47,3221237952,N28,28991029248])) (.F 5328 (.B (30072112896,6,[7340032,N5,N30,30072111104])) (.B (12888047616,3,[4296015872,12884901888])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg140:yM N0 N2 stg140=true:=by decide +kernel
def stg145:TreeB:=(.F 5476 (.F 5402 (.B (50176125870,8,[12058624,771751982,771940352,N35,49426210946,49971603618])) (.F 5439 (.B (61203519488,6,[17179934720,17180102656,34359871488,35433617408,N11])) (.B (63366237947,7,[59,N15,17195336720,19342820498,53702560946,63350767616])))) (.F 5513 (.B (11717376,6,[8521728,9586944,11534336,11714560])) (.F 5550 (.B (13635328,6,[1048832,8390656,13631488,13634560])) (.B (32220243840,7,[7864320,4296032512,4296139008,17184130048,32212787328])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg145:yM N0 N2 stg145=true:=by decide +kernel
def stg151:TreeB:=(.F 5661 (.F 5624 (.B (21482702592,6,[7864320,N5,N30,21475360768,21482700800])) (.B (46892497643,5,[721420331,721596416,N20,N27,37077788834,46170898432]))) (.F 5698 (.B (17185112076,5,[17179869184,17184063496,17185112064])) (.F 5735 (.B (15975424,4,[1064960,15795200,15859712])) (.B (62159822457,7,[956301369,N20,18136405008,N27,44711451241,N11])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg151:yM N0 N2 stg151=true:=by decide +kernel
def stg156:TreeB:=(.F 5883 (.F 5809 (.B (1574272,5,[1048832,1572864,1573248])) (.F 5846 (.B (N19,6,[7602176,N39,N5,13958644544,N12])) (.B (64440241920,7,[15728640,N5,34375469056,51555339264,64424509440])))) (.F 5920 (.B (1048604,3,[1048580,1048592])) (.F 5957 (.B (N55,4,[5242880,N5,21474836480])) (.B (46892497643,7,[721420331,N20,N27,37077788834,46170898432,46892494848])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg156:yM N0 N2 stg156=true:=by decide +kernel
def stg162:TreeB:=(.F 6068 (.F 6031 (.B (61218229881,6,[57,N15,44023417449,51554552880,N11])) (.B (30072112896,6,[7340032,N30,N55,30064771072]))) (.F 6105 (.B (7604061,5,[29,262209,1048861,7603216,7603476])) (.F 6142 (.B (21482178304,6,[7340032,N5,21479031808,21482176512])) (.B (N48,6,[3648,N22,N56,N41,N11])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg162:yM N0 N2 stg162=true:=by decide +kernel
def stg167:TreeB:=(.F 6290 (.F 6216 (.B (N19,7,[1081344064,N5,N30,N12,31146115072])) (.F 6253 (.B (1573248,3,[524416,1572864])) (.B (52622171200,7,[167936,1074008128,17188520960,35442268224,N52])))) (.F 6327 (.B (15978240,5,[1065216,9586944,15795200,15975424])) (.F 6364 (.B (52613351017,6,[41,N22,34359738400,35433480809,N52])) (.B (11538176,5,[1048832,8391680,11534336,11536384])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg167:yM N0 N2 stg167=true:=by decide +kernel
def stg173:TreeB:=(.F 6586 (.F 6475 (.F 6438 (.B (9439528,5,[40,1048832,9437184,9439264])) (.B (61203521088,6,[233472,N28,26843649600,35433617472,N11]))) (.F 6512 (.B (61218229881,6,[57,N15,17179869241,17194812432,34368129056,N11])) (.F 6549 (.B (N16,8,[12058624,45621378,N6,N4,771940352,783818926])) (.B (N19,6,J52))))) (.F 6660 (.F 6623 (.B (3728256,5,[532608,1106176,2663040,3670016])) (.B (N19,6,[N39,1081344064,N5,17187472384,N12]))) (.F 6697 (.B (55834574904,4,[56,17179869200,21474836496,34359738400])) (.F 6734 (.B (973319866,6,[302064786,570566818,973078586,973316096])) (.B (21480081152,5,[5242880,N5,21474836480,21480080384]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg173:yM N0 N2 stg173=true:=by decide +kernel
def stg183:TreeB:=(.F 6845 (.F 6808 (.B (21490566912,6,[15728640,N5,N30,21483225088,21490565120])) (.B (33294251968,7,[1074008128,4296032512,17188123648,19335554176,33285996544]))) (.F 6882 (.B (30070016312,7,[56,2080,N5,17185112080,30064771128])) (.F 6919 (.B (3408717,5,[262209,1048845,2359881,3407872])) (.B (61203521088,6,[233472,237120,N47,N28,35433617472])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg183:yM N0 N2 stg183=true:=by decide +kernel
def stg188:TreeB:=(.F 7067 (.F 6993 (.B (238551054,5,[37224450,68157444,234881024,234881038])) (.F 7030 (.B (255652815,7,[3932160,20713537,34087042,N6,251658255,251981889])) (.B (46171077312,6,[176128,3221237952,35433617472,46170898432])))) (.F 7104 (.B (15732540,5,[60,8390688,9439524,15729680,15729940])) (.F 7141 (.B (8562816,3,[172032,8396928,8521728])) (.B (11537196,5,[44,780,1048836,11534336])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg188:yM N0 N2 stg188=true:=by decide +kernel
def stg194:TreeB:=(.F 7252 (.F 7215 (.B (31632775005,7,[486539293,N21,17455973392,21969098004,31206686980])) (.B (33294251968,7,[126976,1074008128,4296032512,19335554176,21483046144,33285996544]))) (.F 7289 (.B (3728256,5,[1065216,1597824,3670016,3727360])) (.F 7326 (.B (14180159552,7,[3407872,153358400,218103808,1090785344,4514123776,14026801152])) (.B (766958445,8,[2925,11796480,17043521,N6,N4,754974765])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg194:yM N0 N2 stg194=true:=by decide +kernel
def stg199:TreeB:=(.F 7474 (.F 7400 (.B (31632775005,6,[486539293,N21,17455973392,21969098004,31206686980,31481742612])) (.F 7437 (.B (1056698302,6,[34087042,N6,284754960,888884532,1040441344,1056523582])) (.B (3147520,5,[1048832,3145728,3146496])))) (.F 7511 (.B (64340868859,8,[989855803,990097408,N20,37077788834,52345113648,63350767616])) (.F 7548 (.B (9701752,6,[1048888,1311040,9699344,9701424])) (.B (N19,7,[7602176,7604032,N39,N5,N55])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg199:yM N0 N2 stg199=true:=by decide +kernel
def stg205:TreeB:=(.F 7659 (.F 7622 (.B (255652815,8,[3932160,17043521,51130563,N6,251658255,251719680])) (.B (9963904,5,[8390656,9439488,9961472]))) (.F 7696 (.B (61218229881,6,[57,6555225,N15,17194812432,N11])) (.F 7733 (.B (3408717,5,[13,845,1048836,3407937])) (.B (63351013056,6,[241664,N47,N28,63350900736,63350913216])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg205:yM N0 N2 stg205=true:=by decide +kernel
def stg210:TreeB:=(.F 7881 (.F 7807 (.B (15732540,5,[1048836,1048892,15729680,15731760])) (.F 7844 (.B (5244800,5,[1048832,5242880,5243008,5244032])) (.B (28991141568,6,[110592,N47,N28,26843649600,28991029248])))) (.F 7918 (.B (16510848,6,[253952,1065216,1597824,16319488,16452608])) (.F 7955 (.B (61218229881,6,[57,N15,17194812432,18253873217,34368129056,N11])) (.B (62159822457,7,[956301369,956538489,N20,2030276673,17448371216,N27])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg210:yM N0 N2 stg210=true:=by decide +kernel
def stg216:TreeB:=(.F 8066 (.F 8029 (.B (18253847552,6,[1073745920,1073879040,1073975296,N28,N51])) (.B (766958445,7,[11796480,17043521,613566756,754974765,756207876]))) (.F 8103 (.B (N48,6,[57,N22,26843547225,51539610672,N11])) (.F 8140 (.B (52244384800,6,[704774144,17179870208,N27,51573161984,52244250656])) (.B (48318519296,5,[135168,1073745920,34359738368,38654838784,48318382080])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg216:yM N0 N2 stg216=true:=by decide +kernel
def stg221:TreeB:=(.F 8288 (.F 8214 (.B (3145741,5,[1048580,3145728,3145740])) (.F 8251 (.B (766958445,7,[11796480,17043521,613566756,755159040,756039981])) (.B (N16,7,[34087042,N6,549062688,771940352,783810606])))) (.F 8325 (.B (61203287616,5,[35433482304,51539610624,N11])) (.F 8362 (.B (19210115104,7,[537004064,956301344,1090523136,17448370176,18136371200,N51])) (.B (64340868859,7,[989855803,990097408,N20,52345113648,63921334434])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg221:yM N0 N2 stg221=true:=by decide +kernel
def stg227:TreeB:=(.F 8473 (.F 8436 (.B (33294251968,7,[1074008128,4296143104,6444048768,17188062208,33285996544])) (.B (61218229881,6,[57,N15,17179869200,17194812432,34368129056,61203284025]))) (.F 8510 (.B (255652815,7,[3932160,34087042,N6,85217605,251658255,251981889])) (.F 8547 (.B (32220120960,6,[7864320,N5,32213827968,32217498880])) (.B (N31,8,[7602176,N15,N32,4296016157,17184064528,N12])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg227:yM N0 N2 stg227=true:=by decide +kernel
def stg232:TreeB:=(.F 8695 (.F 8621 (.B (30072227584,7,[7454720,4296032512,17184130048,30072111104])) (.F 8658 (.B (23628088704,6,[5767168,N5,N55,23622320128])) (.B (9701696,5,[8390656,9439488,9699328])))) (.F 8732 (.B (204472320,3,[68157440,201326592])) (.F 8769 (.B (32220243840,7,[7864320,7987200,4296032512,17184130048,32212787328])) (.B (26843547225,5,[N22,9663676992,N56,26843545600])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg232:yM N0 N2 stg232=true:=by decide +kernel
def stg238:TreeB:=(.F 8880 (.F 8843 (.B (N16,7,[45621378,N6,582625442,771751982,783998976])) (.B (55848209664,6,[13631488,N5,N55,55834574848]))) (.F 8917 (.B (11799405,6,[45,1048836,11796545,11798560])) (.F 8954 (.B (38168312035,6,[587202595,587345920,N20,3271569603,37580963840])) (.B (18253612096,3,[1088,1073741888])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg238:yM N0 N2 stg238=true:=by decide +kernel
def stg243:TreeB:=(.F 9102 (.F 9028 (.B (64440241920,6,[15728640,N5,64429753600,64433948928])) (.F 9065 (.B (688011299,6,[8194,16789507,537004064,687865891,688009216])) (.B (688036457,4,[537004064,671255080,687865897,688033792])))) (.F 9139 (.B (48330181485,7,[45,10750569,11796480,5370020165,34368129056,48319430916])) (.F 9176 (.B (62159822457,7,[N20,17448371216,18136237113,18136405008,N27,N11])) (.B (255652815,7,[3932160,20713537,51130563,N6,251658255,251719680])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg243:yM N0 N2 stg243=true:=by decide +kernel
def stg249:TreeB:=(.F 9287 (.F 9250 (.B (61203521088,6,[233472,18253681728,35433617472,N11])) (.B (63351013056,7,[241664,N47,3221237952,N28,63350900736]))) (.F 9324 (.B (N31,8,[7602176,7602205,N15,N32,17184064528,N12])) (.F 9361 (.B (12249984,7,[188416,8521728,9586944,12058624,12066944])) (.B (766958445,8,[10750569,11796480,17043521,N6,N4,754974765])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg249:yM N0 N2 stg249=true:=by decide +kernel
def stg254:TreeB:=(.F 9509 (.F 9435 (.B (11537196,6,[8390688,9439524,11534336,11534380])) (.F 9472 (.B (65514495808,7,[249856,1074008128,4296032512,21490910464,51555798016,65498251264])) (.B (N31,7,[7602176,4296016157,5370020165,17184064528,N12])))) (.F 9546 (.B (255652815,7,[3932160,85217605,102261126,251658255,251719680])) (.F 9583 (.B (N31,6,[N32,17187472413,18261214289,N12])) (.B (1056698302,7,[N6,318317714,351880468,N4,1040187454,1040441344])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg254:yM N0 N2 stg254=true:=by decide +kernel
def stg260:TreeB:=(.F 9805 (.F 9694 (.F 9657 (.B (28998219456,7,[110592,1074008128,3222024384,17187013632,28991029248])) (.B (1311065,5,[25,262209,1048592,1048832,1310736]))) (.F 9731 (.B (28991141568,7,[110592,2147491968,3221237952,N28,28991029248])) (.F 9768 (.B (19214243872,7,[537004064,956301344,956436480,1090523136,17452498944,N51])) (.B (741480736,7,[3145728,68161792,537004064,738332672,739246368]))))) (.F 9879 (.F 9842 (.B (47416248608,8,[3670016,167936000,N5,34359871520,47278718976,47412936736])) (.B (N31,7,[N15,N32,4296016157,17187472400,N12]))) (.F 9916 (.B (12249984,7,[188416,1597824,9586944,12058624])) (.F 9953 (.B (741476384,6,[3145728,68157440,537004064,739246112,739377152])) (.B (N31,7,[7602205,N15,N32,17187472400,N12]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg260:yM N0 N2 stg260=true:=by decide +kernel
def stg270:TreeB:=(.F 10064 (.F 10027 (.B (30072112896,6,[7340032,N5,8592032256,30064771072])) (.B (21476410496,5,[1572864,4296015872,21475885056,21475886080]))) (.F 10101 (.B (419567648,5,[133152,16781312,151132192,419430432,419565568])) (.F 10138 (.B (N19,7,[1856,7602176,N39,N5,N30])) (.B (13962052429,7,[3407885,N15,N32,13958643712,13962051584])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg270:yM N0 N2 stg270=true:=by decide +kernel
def stg275:TreeB:=(.F 10286 (.F 10212 (.B (31144019776,7,[5505024,N39,5370020160,17185375232,N12])) (.F 10249 (.B (N16,7,[12058624,N6,549062688,582625442,771751982,771940352])) (.B (21480079360,3,[4296015872,21474836480])))) (.F 10323 (.B (64340868859,7,[453097179,989855803,990097408,N20,17448371216,63384330370])) (.F 10360 (.B (13962052416,6,[3407872,N5,12888048384,13958643712])) (.B (783435810,7,[45088770,68173824,N4,771751970,783433728])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg275:yM N0 N2 stg275=true:=by decide +kernel
def stg281:TreeB:=(.F 10471 (.F 10434 (.B (28991141568,6,[110592,N47,N28,25769903616,28991029248])) (.B (18253722752,6,[1073745920,1073754240,1073852416,N28,N51]))) (.F 10508 (.B (N48,6,[57,2665,N22,N41,N11])) (.F 10545 (.B (3670912,5,[524416,1573248,3670016])) (.B (1572870,3,[6,1048580])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg281:yM N0 N2 stg281=true:=by decide +kernel
def stg286:TreeB:=(.F 10693 (.F 10619 (.B (N48,6,[N56,17179870265,18253612113,N41,N11])) (.F 10656 (.B (N16,7,[12058624,102261126,N4,772989188,773349806])) (.B (766958445,7,[28577857,N6,N4,755159040,766771245])))) (.F 10730 (.B (1835456,5,[262208,1311040,1835008])) (.F 10767 (.B (29451204315,7,[426088025,452984859,453095424,N21,17455449104,28991029248])) (.B (16510848,6,[58240,253952,1065216,16327808])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg286:yM N0 N2 stg286=true:=by decide +kernel
def stg292:TreeB:=(.F 10878 (.F 10841 (.B (32220120960,7,[7864320,2155348096,N5,19335218304,32212254720])) (.B (N31,7,[N15,N32,17187472400,21482439965,N12]))) (.F 10915 (.B (801045487,8,[12320768,85217605,102261126,N4,788721664,790127023])) (.F 10952 (.B (511247390,5,[68157444,276366352,309920786,504430596])) (.B (791812386,8,[19927040,36700162,68157696,537004064,788529186,791810048])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg292:yM N0 N2 stg292=true:=by decide +kernel
def stg297:TreeB:=(.F 11100 (.F 11026 (.B (N19,6,[7602176,1081344064,N5,17187472384,N12])) (.F 11063 (.B (255652815,7,[20713537,37494914,N6,251658255,251719680])) (.B (1573254,5,[6,1048836,1572870])))) (.F 11137 (.B (1864128,6,[28672,1065216,1331520,1835008])) (.F 11174 (.B (3408717,6,[13,1048836,3146508,3407872])) (.B (3728256,5,[532608,1065216,2622080,3670016])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg297:yM N0 N2 stg297=true:=by decide +kernel
def stg303:TreeB:=(.F 11285 (.F 11248 (.B (20401108160,6,[12288,N47,3221237952,20401094656])) (.B (766958445,7,[17043521,N6,548800544,755159040,766771245]))) (.F 11322 (.B (N16,7,[12058624,102261126,N4,771751982,772989188])) (.F 11359 (.B (238551054,6,[3670016,68157444,204472332,234881024])) (.B (N16,7,[45621378,N6,N4,783818926,783998976])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg303:yM N0 N2 stg303=true:=by decide +kernel
def stg308:TreeB:=(.F 11507 (.F 11433 (.B (N48,6,[57,N22,N41,51539610672,N11])) (.F 11470 (.B (20408251584,6,J53)) (.B (14713805677,5,[537004064,754974765,N20,5050126596,14025769220])))) (.F 11544 (.B (15978240,6,[1065216,12782592,15861760,15974400])) (.F 11581 (.B (65514246013,8,[N15,N32,17195861008,17195861053,38664145188,65498251264])) (.B (3148072,5,[2080,1048832,1048872,3145728])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg308:yM N0 N2 stg308=true:=by decide +kernel
def stg314:TreeB:=(.F 11692 (.F 11655 (.B (13959692288,3,[1074790400,4296015872])) (.B (52613353065,6,[41,3689,N22,17179870208,N41]))) (.F 11729 (.B (N16,7,[12058624,45621378,N6,582625442,771751982,771940352])) (.F 11766 (.B (11537196,6,[44,1048836,9439524,11534380])) (.B (3993600,6,[266240,798720,1064960,3932160])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg314:yM N0 N2 stg314=true:=by decide +kernel
def stg319:TreeB:=(.F 11914 (.F 11840 (.B (32220120960,7,[7864320,6444024192,N55,32212254720])) (.F 11877 (.B (26849576768,7,[1048832,5506880,6029312,N39,17185899520])) (.B (3408717,5,[262209,1048836,2359872,3407872])))) (.F 11951 (.B (801045487,8,[12320768,85217605,102261126,N4,788529199,790032709])) (.F 11988 (.B (3203200,5,[1064960,1105920,3145728,3194880])) (.B (N19,7,[7602176,5370020160,N55,N12])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg319:yM N0 N2 stg319=true:=by decide +kernel
def stg325:TreeB:=(.F 12099 (.F 12062 (.B (N19,6,[1081344064,N5,13958644544,N12])) (.B (18153081890,6,[537004064,939658272,973078562,973209600,17448305664]))) (.F 12136 (.B (N16,7,[N6,549062688,579479714,771751982,783998976])) (.F 12173 (.B (13962052416,6,[3407872,3408704,1077149760,N5])) (.B (3328000,5,[133120,1228800,2263040,3145728])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg325:yM N0 N2 stg325=true:=by decide +kernel
def stg330:TreeB:=(.F 12321 (.F 12247 (.B (N31,7,[1081344065,N32,17187472400,17187472413,N12])) (.F 12284 (.B (11980800,6,[266240,1064960,8785920,11796480])) (.B (749914924,7,[N6,N4,738197548,739426564,749731884])))) (.F 12358 (.B (14180209485,7,[3407872,218103821,N21,9666036297,14026817796])) (.F 12395 (.B (204521472,5,[68173824,201326592,204472320])) (.B (46892497643,6,[688036457,721420331,721596416,N20,N27])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg330:yM N0 N2 stg330=true:=by decide +kernel
def stg336:TreeB:=(.F 12506 (.F 12469 (.B (3461120,5,[266240,1331200,3407872])) (.B (1039654781,8,[N6,85217605,284492816,N4,1023660032,1039467581]))) (.F 12543 (.B (N31,8,[7602176,N15,N32,21480080660,21480080669,N12])) (.F 12580 (.B (38168312035,7,[587202595,587345920,N27,35987265633,37580963840])) (.B (13962052416,6,[832,N39,N5,13958643712])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg336:yM N0 N2 stg336=true:=by decide +kernel
def stg341:TreeB:=(.F 12728 (.F 12654 (.B (7604032,6,[1311040,4457536,7602176])) (.F 12691 (.B (3408717,6,[13,1048836,1311045,3407885])) (.B (721599211,6,[50344131,570566818,721420331,721596416])))) (.F 12765 (.B (8255424,6,[1331520,1597824,8193024,8254464])) (.F 12802 (.B (48531692364,7,[11796480,201510912,1085542464,N35,35442268224,48318382080])) (.B (N31,7,[29,N15,N32,17187472413,21482439956,N12])))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma ostg341:yM N0 N2 stg341=true:=by decide +kernel
def tc1077:TreeB:=(.F 6401 (.F 3182 (.F 1591 (.F 777 (.F 370 stg0 (.F 555 stg10 stg15)) (.F 1184 (.F 962 stg21 stg26) (.F 1369 stg32 stg37))) (.F 2368 (.F 1961 stg43 (.F 2146 stg53 stg58)) (.F 2775 (.F 2553 stg64 stg69) (.F 2960 stg75 stg80)))) (.F 4773 (.F 3959 (.F 3552 stg86 (.F 3737 stg96 stg101)) (.F 4366 (.F 4144 stg107 stg112) (.F 4551 stg118 stg123))) (.F 5587 (.F 5180 (.F 4958 stg129 stg134) (.F 5365 stg140 stg145)) (.F 5994 (.F 5772 stg151 stg156) (.F 6179 stg162 stg167))))) (.F 9620 (.F 7992 (.F 7178 (.F 6771 stg173 (.F 6956 stg183 stg188)) (.F 7585 (.F 7363 stg194 stg199) (.F 7770 stg205 stg210))) (.F 8806 (.F 8399 (.F 8177 stg216 stg221) (.F 8584 stg227 stg232)) (.F 9213 (.F 8991 stg238 stg243) (.F 9398 stg249 stg254)))) (.F 11211 (.F 10397 (.F 9990 stg260 (.F 10175 stg270 stg275)) (.F 10804 (.F 10582 stg281 stg286) (.F 10989 stg292 stg297))) (.F 12025 (.F 11618 (.F 11396 stg303 stg308) (.F 11803 stg314 stg319)) (.F 12432 (.F 12210 stg325 stg330) (.F 12617 stg336 stg341))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1077:yM N0 N2 tc1077=true:=(yO (a:=6401) (yO (a:=3182) (yO (a:=1591) (yO (a:=777) (yO (a:=370) ostg0 (yO (a:=555) ostg10 ostg15)) (yO (a:=1184) (yO (a:=962) ostg21 ostg26) (yO (a:=1369) ostg32 ostg37))) (yO (a:=2368) (yO (a:=1961) ostg43 (yO (a:=2146) ostg53 ostg58)) (yO (a:=2775) (yO (a:=2553) ostg64 ostg69) (yO (a:=2960) ostg75 ostg80)))) (yO (a:=4773) (yO (a:=3959) (yO (a:=3552) ostg86 (yO (a:=3737) ostg96 ostg101)) (yO (a:=4366) (yO (a:=4144) ostg107 ostg112) (yO (a:=4551) ostg118 ostg123))) (yO (a:=5587) (yO (a:=5180) (yO (a:=4958) ostg129 ostg134) (yO (a:=5365) ostg140 ostg145)) (yO (a:=5994) (yO (a:=5772) ostg151 ostg156) (yO (a:=6179) ostg162 ostg167))))) (yO (a:=9620) (yO (a:=7992) (yO (a:=7178) (yO (a:=6771) ostg173 (yO (a:=6956) ostg183 ostg188)) (yO (a:=7585) (yO (a:=7363) ostg194 ostg199) (yO (a:=7770) ostg205 ostg210))) (yO (a:=8806) (yO (a:=8399) (yO (a:=8177) ostg216 ostg221) (yO (a:=8584) ostg227 ostg232)) (yO (a:=9213) (yO (a:=8991) ostg238 ostg243) (yO (a:=9398) ostg249 ostg254)))) (yO (a:=11211) (yO (a:=10397) (yO (a:=9990) ostg260 (yO (a:=10175) ostg270 ostg275)) (yO (a:=10804) (yO (a:=10582) ostg281 ostg286) (yO (a:=10989) ostg292 ostg297))) (yO (a:=12025) (yO (a:=11618) (yO (a:=11396) ostg303 ostg308) (yO (a:=11803) ostg314 ostg319)) (yO (a:=12432) (yO (a:=12210) ostg325 ostg330) (yO (a:=12617) ostg336 ostg341))))))
abbrev coreR:List St:=(((yA N0 N2 [(67662512064,11),(12250030,9),(65514246013,11),(63351013115,10),(50478382063,12)] J24).sublists.filter (okRoot N63 N4 562964770 13)).map (fun l=>⟨0,Nat.sub 562964770 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL N0 N63 N4 12)
abbrev funR (i:Nat) (z:St):Bool:= !yN (speedB tc1077 (yL tc1077)) N0 N2 62412331722 N63 N4 i z.ls z.pz z.ws
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 7).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece7:((kidsR.drop 7).take 3).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece10:((kidsR.drop 10).take 3).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece13:((kidsR.drop 13).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece14:((kidsR.drop 14).take 6).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece20:((kidsR.drop 20).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece21:((kidsR.drop 21).take 3).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece24:((kidsR.drop 24).take 9).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece33:((kidsR.drop 33).take 2).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece35:((kidsR.drop 35).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece36:((kidsR.drop 36).take 6).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma piece42:(kidsR.drop 42).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 13)=true:=expandV (speedB tc1077 (yL tc1077)) N0 N2 62412331722 N63 N4 10 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 12) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=7) piece7 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=10) piece10 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=13) piece13 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=14) piece14 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=20) piece20 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=21) piece21 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=24) piece24 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=33) piece33 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=35) piece35 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=36) piece36 piece42)))))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1077:G N2 N0 J24 13:=ePX (Tz:=N2) (Uz:=62412331722) (mQ:=N63) (Gz:=N4) (Iz:=562964770) (Lz:=[(67662512064,11),(12250030,9),(65514246013,11),(63351013115,10),(50478382063,12)]) (yK (yL tc1077) oc1077) (by decide +kernel) (bc (H 0x2441c22c61812852038567d48d87938978153ca34844c30740b3898507ce8d278d89180f z1058) (bc (H 0x2421c42c32011c62482472c554e4d05cf50d4ca54c44b5c9 z127) (bc z938 (bc (H 0x2482472ca2c62898527d18d47908930c32c52c478d34c84f78b7ce z1071) (bc (H 0x2491c72ca1c62c88587d68d97958172c53ce3cc44f30b44d7d34d18547d0792 z1075) Nz))))) wholer
end Layer1077
open Layer1077 (z1077)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1172:G 1398 32767 [455,504,28672,9362,18724] 8:=ePV (Tz:=1398) (Uz:=31369) (mQ:=N45) (Gz:=32) (Iz:=32) (Lz:=[(4095,8)]) (by decide +kernel) (bc (H 0x24518b0020c82c620c18418a z623) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1176:G 685 4095 J39 7:=ePV (Tz:=685) (Uz:=3410) (mQ:=N0) (Gz:=133152) (Iz:=137443) (Lz:=[(195,4),(216,4),(3510,6)]) (by decide +kernel) (bc (H 0x1c4183 z612) (bc (H 0x1c41831021c1 z612) (bc z1001 Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1178:G 6829 32767 J40 7:=ePV (Tz:=6829) (Uz:=25938) (mQ:=N45) (Gz:=32) (Iz:=31) (Lz:=[(29183,8)]) (by decide +kernel) (bc (H 0x34b38c30a z1176) Nz) (by decide +kernel)
def tc1181:TreeB:=(.F 240 (.F 120 (.F 40 (.B (816,3,[272,768])) (.F 80 (.B (1542,3,[1028,1536])) (.B (52428,5,[3084,3264,34952])))) (.F 160 (.B (1542,3,[6,1028])) (.F 200 (.B (35768,5,[272,2824,2992,35720])) (.B (1632,3,[96,1088]))))) (.F 360 (.F 280 (.B (812618,6,[1546,1600,279616,786440])) (.F 320 (.B (39321,5,[2313,2448,34952])) (.B (288352,6,[1536,1632,263776,279616])))) (.F 440 (.F 400 (.B (288262,6,[1536,1542,263686,279556])) (.B (1638,5,[6,1092,1542]))) (.F 480 (.B (484096,6,[768,65792,278528,459520])) (.B (976614,6,[1542,1760,279620,950400]))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1181:yM N1 88797 tc1181=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1181:G 88797 N1 J41 10:=ePX (Tz:=88797) (Uz:=959778) (mQ:=N24) (Gz:=133152) (Iz:=141473) (Lz:=[(978670,9),(489335,8),(48059,8)]) (yK (yL tc1181) oc1181) (by decide +kernel) (bc (H 0x34a34744d0411443cc3c94cf1431c64cb4c848e4c2485 z1172) (bc (H 0x34b24844e14538c44948f18630a44740d444 z1178) (bc (H 0x34524b1483c60c33c93043ca347 z623) Nz))) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1209:G 229 4095 [455,504,585,2340] 7:=ePV (Tz:=229) (Uz:=3866) (mQ:=N9) (Gz:=32) (Iz:=32) (Lz:=[(3510,7)]) (by decide +kernel) (bc (H 0x2831c70412c4208282 z594) Nz) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1290:G 4517 32767 J40 8:=ePV (Tz:=4517) (Uz:=28250) (mQ:=18014398509481983) (Gz:=32) (Iz:=32) (Lz:=[(4095,8)]) (by decide +kernel) (bc (H 0x2851cb24418a2c620c z602) Nz) (by decide +kernel)
def tc1294:TreeB:=(.F 480 (.F 240 (.F 120 (.F 40 (.B (771,3,[257,768])) (.F 80 (.B (348160,3,[69632,327680])) (.B (977582,5,[2574,2720,278532,952456])))) (.F 160 (.B (913419,6,[11,69633,278528,557064,851968])) (.F 200 (.B (771,3,[514,768])) (.B (1044495,6,[15,69633,278532,1015816]))))) (.F 360 (.F 280 (.B (629145,5,[2313,2448,69905,589824])) (.F 320 (.B (771,3,[3,257])) (.B (348167,5,[7,278532,278534,327680])))) (.F 400 (.B (975406,4,[526,544,950280,966668])) (.F 440 (.B (33707,6,[257,779,928,32904])) (.B (589968,3,[144,65552])))))) (.F 720 (.F 600 (.F 520 (.B (348160,3,[278528,327680])) (.F 560 (.B (348160,3,[20480,69632])) (.B (33450,4,[522,32778,32904])))) (.F 640 (.B (1036302,6,[14,69632,278532,557064,983054])) (.F 680 (.B (524970,3,[2,522,672,524424])) (.B (33450,4,[672,32904,32928]))))) (.F 840 (.F 760 (.B (1046519,7,[1799,2032,69905,279620,1015936])) (.F 800 (.B (33450,4,[522,546,672])) (.B (1044720,6,[240,69648,278592,626832,983040])))) (.F 920 (.F 880 (.B (978670,6,[3598,3808,279620,952456])) (.B (30583,6,[1799,1904,4369,21845]))) (.F 960 (.B (864,3,[256,768,800])) (.B (760761,5,[2825,2992,69905,755848])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1294:yM N1 85709 tc1294=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1294:G 85709 N1 J41 10:=ePX (Tz:=85709) (Uz:=962866) (mQ:=N58) (Gz:=133152) (Iz:=137313) (Lz:=[(768955,9),(65535,9),(489335,9)]) (yK (yL tc1294) oc1294) (by decide +kernel) (bc (H 0x34b24814544e30a20714440d3cc3c94064cf403 z1290) (bc (H 0x3473053c838624f20d2d028e2432012c4282 z826) (bc (H 0x34524b14844e30420a44740d38620c44948f z818) Nz))) (by decide +kernel)
def tc1298:TreeB:=(.F 480 (.F 240 (.F 120 (.F 40 (.B (526472,3,[524296,526336])) (.F 80 (.B (24672,3,[8224,24576])) (.B (41120,3,[8224,40960])))) (.F 160 (.B (24582,3,J11)) (.F 200 (.B (526472,3,[136,524296])) (.B (24672,3,[96,8224]))))) (.F 360 (.F 280 (.B (26112,3,J12)) (.F 320 (.B (12336,3,[8224,12288])) (.B (57568,5,[32896,41120,57344])))) (.F 400 (.B (24672,3,[16448,24576])) (.F 440 (.B (855517,6,[3536,65809,526472,855296])) (.B (44192,5,J36)))))) (.F 720 (.F 600 (.F 520 (.B (658090,5,[526472,655370,657920])) (.F 560 (.B (155654,5,J38)) (.B (592128,3,[526336,589824])))) (.F 640 (.B (855517,6,[221,65809,526472,851981])) (.F 680 (.B (699050,6,[40960,139810,655370,657920])) (.B (157184,5,[131072,132608,139776]))))) (.F 840 (.F 760 (.B (209715,6,J37)) (.F 800 (.B (987135,7,[131618,526472,592281,983055,986880])) (.B (855517,6,[65809,329045,851981,855296])))) (.F 920 (.F 880 (.B (24629,5,[5,8224,24576,24593])) (.B (489335,7,[28672,69905,139810,458759,460544]))) (.F 960 (.B (28791,6,[4113,8226,28672,28784])) (.B (419334,5,[24576,139778,393222,394752])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1298:yM N1 121387 tc1298=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1298:G 121387 N1 J8 10:=ePX (Tz:=121387) (Uz:=927188) (mQ:=N58) (Gz:=2080) (Iz:=2147) (Lz:=[(855517,7),(978670,9)]) (yK (yL tc1298) oc1298) (by decide +kernel) (bc (H 0x18548b48808218440a2074864cc4c94c3 z774) (bc (H 0x48e18508228838b44d14408124748a4cf4c64c32c93cc z721) Nz)) (by decide +kernel)
def tc1313:TreeB:=(.F 400 (.F 200 (.F 80 (.F 40 (.B (390,3,[260,384])) (.B (195,3,[65,192]))) (.F 120 (.B (432,3,[288,384])) (.F 160 (.B (23040,3,[18432,20480])) (.B (195,3,[3,65]))))) (.F 280 (.F 240 (.B (23040,3,[4608,20480])) (.B (432,3,[144,384]))) (.F 320 (.B (455,5,[65,195,448])) (.F 360 (.B (511,6,[73,292,455,504])) (.B (455,5,[260,390,448])))))) (.F 600 (.F 480 (.F 440 (.B (12480,3,[192,4160])) (.B (438,5,[6,292,390]))) (.F 520 (.B (29126,6,[448,4160,16644,28672])) (.F 560 (.B (32475,7,[195,216,4681,18432,28672])) (.B (4095,6,[455,504,585,2925]))))) (.F 720 (.F 640 (.B (32711,7,[448,455,4673,18692,28672])) (.F 680 (.B (19846,6,[384,390,16774,18692])) (.B (23405,6,[325,360,4681,18724,20480])))) (.F 760 (.B (432,3,[48,288])) (.F 800 (.B (32695,7,[391,432,4609,18724,28672])) (.B (32640,6,[384,4608,18688,28672])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1313:yM 32767 6309 tc1313=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1313:G 6309 32767 J40 9:=ePX (Tz:=6309) (Uz:=26458) (mQ:=18014398509481983) (Gz:=0) (Iz:=0) (Lz:=[]) (yK (yL tc1313) oc1313) (by decide +kernel) Nz (by decide +kernel)
def tc1354:TreeB:=(.F 320 (.F 160 (.F 80 (.F 40 (.B (1632,3,[1088,1536])) (.B (1542,3,[1028,1536]))) (.F 120 (.B (51336,5,[2056,2176,34952])) (.B (488965,6,[1536,1541,71169,279556,458752])))) (.F 240 (.F 200 (.B (1632,3,[96,1088])) (.B (1638,5,[6,1092,1542]))) (.F 280 (.B (34952,3,[2056,2176])) (.B (288262,6,[1536,1542,263686,279556]))))) (.F 480 (.F 400 (.F 360 (.B (35498,5,[2570,2720,34952])) (.B (460656,6,[1792,1904,65808,263232]))) (.F 440 (.B (488967,7,[1536,1543,69633,279556,458752])) (.B (67168,5,[1088,1536,1632])))) (.F 560 (.F 520 (.B (1638,5,[96,1092,1632])) (.B (43690,6,[2570,2720,8738]))) (.F 600 (.B (43690,6,[2570,34952,40970])) (.F 640 (.B (629145,6,[2313,2448,559240,589824])) (.B (61166,7,[3598,3808,34952,52428])))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma oc1354:yM N1 82893 tc1354=true:=by decide +kernel
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma z1354:G 82893 N1 J41 10:=ePX (Tz:=82893) (Uz:=965682) (mQ:=N24) (Gz:=2080) (Iz:=2210) (Lz:=[(48059,8),(61166,8)]) (yK (yL tc1354) oc1354) (by decide +kernel) (bc (H 0x34b24814530a2071443cc3c9306303 z1209) (bc (H 0x34524b1483c60c33c9384381 z610) Nz)) (by decide +kernel)
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma sol3565:root 3565:=extension 3565 6 us3565 (fun w:Nat=>if w=63 then 4329327034431 else if w=258048 then 4329327292416 else if w=N21 then N33 else if w=2181570690 then N42 else if w=N35 then N34 else if w=N50 then N43 else if w=N17 then N23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (yI (L:=[(N29,1104895493429,12),(N29,5383865653,12),(N29,280261772597,12),(N29,348981249333,12),(N29,2479285028149,12),(3978213695097,1650341381169,10),(N29,1723370784053,12),(N29,1379773400373,12),(N29,2548004504885,12),(N29,1998248690997,12),(3092388436845,2267753627941,10),(N29,3097760318773,12),(4396989546495,3647516665141,13),(N29,3578796655925,12),(N29,3922394039605,12),(3092388436845,2199034151205,10),(N29,1448492877109,12),(N29,4197271946549,12),(4396989546495,3784955618613,13),(4188599992380,2753409794100,10),(3979169992761,3849633071153,10),(3092388436845,68730372389,10),(1745249996825,551098056721,9),(3979169992761,619817664561,10)]) (by decide +kernel) (bc (H 0x9d724885c3cd0c3552a592ca8de54f1455d491518679a3cb49099620781b98c0c2911a1848989d90e4849d3 z740) (bc (H 0x9d724885c3cd0c3552a592ca8de54f1455d491518679a3cb490a1848989d40e1849d39969c781b98c9c2911 z746) (bc (H 0x9d724885c3cd0c3552a592ca8de54f1455d491518679a3cb490a1848989d40e1849d39969c781b98c9c2911 z772) (bc (H 0x9d724885c3cd0c3552a592ca8de54f1455d4a1828989d40e1449d391518679a3cb9d09969c781b98c9c2911 z796) (bc (H 0x9d72483cd85c0c35529151863cb79a490a1848940e89d1049d3a592ca54f8de185a149969c798c81b9c2911 z809) (bc (H 0x2469ce8523ca0c22c8a508d484ca4418590d791909287a0f89378b783 z820) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb49020799681b98c0c2911489a1889d90e4849d3 z870) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb490489a1889d40e1849d39c799681b98c9c2911 z950) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb490489a1889d40e1849d39c799681b98c9c2911 z953) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb490489a1889d40e1849d39c799681b98c9c2911 z955) (bc (H 0x2479d33cb0c354f2459113099cd9c699254a0c250e2c8a5498c9c45d0 z995) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb490489a1889d40e1849d39c799681b98c9c2911 z1006) (bc (H 0x9dc95aa5e919a1d99b z1013) (bc (H 0x2489d73cd85c0c35521869153cb79a4902caa5954f8de1855d4489a1840e89d1849d39c799698c81b9c2911 z1028) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb49020799681b98c0c2911489a1889d90e4849d3 z1042) (bc (H 0x9d32473cb0c354f9112453099cd9929c654a0c250ea542c898c9c45d0 z1045) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb490489a1889d40e1849d39c799681b98c9c2911 z1053) (bc (H 0x2489d785c3cd0c35522caa598de54f1455d418691579a3cb490489a1889d40e1849d39c799681b98c9c2911 z1055) (bc (H 0x9dc95aa5e919a1d99b z1077) (bc (H 0x6ce9ca8520c23c6750a4c8d474484870fa0b89310340768d989811101705 z1181) (bc (H 0x6ce9ca3c68520c260d909605791750a4c8488d474470fa0b787893603 z1294) (bc (H 0x2479d33cb0c354f2459113099cd9c699254a0c250e2c8a5498c9c45d0 z1298) (bc (H 0x6cb9c83c584e0c260a90730478d70ca0940688f3c3 z1313) (bc (H 0x6ce9ca8523c60c2750a4c8d484874460d90979160570fa0b893787603 z1354) Nz)))))))))))))))))))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma h4079:bank gMF 4079 13:=dupB (coverDup (masks:=[2029,3053,3565,3821,3949,4013,4077]) (by decide +kernel) (bc sol2029 (bc sol3053 (bc sol3565 (bc sol3821 (bc sol3949 (bc sol4013 (bc sol4077 Nz))))))))
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma h4093:bank gMF 4093 13:=transportP rot1 (M:=gMF) (A:=inpA 4093) (by decide +kernel) h4079
lemma sol2031:root 2031:=subroot (z:=4079) (by decide +kernel) h4079
lemma sol2045:root 2045:=subroot (z:=4093) (by decide +kernel) h4093
lemma sol3055:root 3055:=subroot (z:=4079) (by decide +kernel) h4079
lemma sol3069:root 3069:=subroot (z:=4093) (by decide +kernel) h4093
lemma sol3567:root 3567:=subroot (z:=4079) (by decide +kernel) h4079
lemma sol3581:root 3581:=subroot (z:=4093) (by decide +kernel) h4093
lemma sol3823:root 3823:=subroot (z:=4079) (by decide +kernel) h4079
lemma sol3837:root 3837:=subroot (z:=4093) (by decide +kernel) h4093
lemma sol3951:root 3951:=subroot (z:=4079) (by decide +kernel) h4079
lemma sol3965:root 3965:=subroot (z:=4093) (by decide +kernel) h4093
lemma sol4015:root 4015:=subroot (z:=4079) (by decide +kernel) h4079
lemma sol4029:root 4029:=subroot (z:=4093) (by decide +kernel) h4093
lemma sol4079:root 4079:=subroot (z:=4079) (by decide +kernel) h4079
lemma sol4093:root 4093:=subroot (z:=4093) (by decide +kernel) h4093
set_option maxRecDepth 99999 in
set_option maxHeartbeats 0 in
lemma all13:SubRefute gMF 13:=finish (bc sol2015 (bc sol2029 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3053 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3565 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3821 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3949 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4013 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4077 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 Nz))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_124786__k14_aux
namespace PEqualNP.Outside.V_meta_124786__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[5,8]⟩,⟨.or,[5,0]⟩,⟨.or,[7,11]⟩,⟨.and,[14,1]⟩,⟨.or,[15,3]⟩,⟨.or,[10,16]⟩,⟨.and,[0,11]⟩,⟨.and,[17,12]⟩,⟨.and,[13,6]⟩,⟨.or,[20,18]⟩,⟨.or,[17,8]⟩,⟨.or,[21,22]⟩,⟨.not,[19]⟩,⟨.and,[24,23]⟩],25⟩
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
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 5719805365 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_124786__k14_aux
namespace PEqualNP.Outside.V_meta_124786__k14_aux
theorem cross_any:(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5719805365 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5719805365 (6 * i.val + j.val)) C →
  14 ≤ C.size):=by
  refine ⟨PEqualNP.Outside.V_meta_124786__k14_aux.upper14,?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_124786__k14_aux.lower PEqualNP.Outside.V_meta_124786__k14_aux.all13 C hf rb hr
namespace Cross
def W1:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,8]⟩,⟨.or,[5,0]⟩,⟨.or,[7,11]⟩,⟨.and,[14,1]⟩,⟨.or,[15,3]⟩,⟨.or,[10,16]⟩,⟨.and,[0,11]⟩,⟨.and,[17,12]⟩,⟨.and,[13,6]⟩,⟨.or,[20,18]⟩,⟨.or,[17,8]⟩,⟨.or,[21,22]⟩,⟨.not,[19]⟩,⟨.and,[24,23]⟩],25⟩
theorem W1_fan:PEqualNP.MetaComplexity.FanInTwo W1:=by
  intro g hg
  simp only [W1,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem W1_rb:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 W1:=by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel
theorem W1_nc:PEqualNP.NotBracket.notCount W1 ≤ 1:=by decide
theorem W1_sz:W1.size ≤ 14:=by decide
theorem W1_rep:PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5719805365 (6 * i.val + j.val)) W1:=by
  unfold PEqualNP.Represents.Represents
  decide +kernel
end Cross
end PEqualNP.Outside.V_meta_124786__k14_aux
theorem PEqualNP.Outside.V_meta_124786__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5719805365 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5719805365 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  exact ⟨⟨PEqualNP.Outside.V_meta_124786__k14_aux.Cross.W1, PEqualNP.Outside.V_meta_124786__k14_aux.Cross.W1_fan, PEqualNP.Outside.V_meta_124786__k14_aux.Cross.W1_rb, PEqualNP.Outside.V_meta_124786__k14_aux.Cross.W1_nc, PEqualNP.Outside.V_meta_124786__k14_aux.Cross.W1_sz, PEqualNP.Outside.V_meta_124786__k14_aux.Cross.W1_rep⟩,
    fun C hf hrb _ hr => PEqualNP.Outside.V_meta_124786__k14_aux.cross_any.2 C hf hrb hr⟩
