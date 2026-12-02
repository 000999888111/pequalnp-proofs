import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
Native wire conversion adapted from PR #142044,including the projected-wire route replayed by Lycurgus t2q.
-/
namespace PEqualNP.Outside.V_meta_125041__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def build:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>build k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,build k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,build k (insert z av))
def reachAv:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>reachAv u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,reachAv u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,reachAv u (insert z av0) av)
def stepOk (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def liveStep (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,stepOk bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def liveTrace:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',liveStep bop uop s z s'/\liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n:ℕ} {av:Finset α} (h:build bop uop goal k av) (hle:k<=n) :
  build bop uop goal n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem build_subset {k:ℕ} {av1 av2:Finset α} (h:build bop uop goal k av1) (hsub:av1 ⊆ av2) :
  build bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u:ℕ} {av0 av1 av2:Finset α}
  (h:reachAv bop uop u av0 av1) (hsub:av2 ⊆ av1):reachAv bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem reachAv_build {u m:ℕ} {av0 av:Finset α}
  (hr:reachAv bop uop u av0 av) (hb:build bop uop goal m av) :
  build bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using build_subset hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem reachAv_snoc_noop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av) :
  reachAv bop uop (u+1) av0 av:=Or.inl h
theorem reachAv_snoc_bop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  reachAv bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem reachAv_snoc_uop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  reachAv bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem liveStep_reachAv {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:reachAv bop uop u av0 s) (hs:liveStep bop uop s z s') :
  reachAv bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k:ℕ} {av:Finset α} (h:build bop uop goal k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,liveTrace bop uop goal zs s:=by
 induction k generalizing av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
    exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
  . obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
       ⟨{a,b},rest,Or.inl ⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
  . obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
       ⟨{a},rest,Or.inr ⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
  build bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
  have hb:=ih htl
  have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,build_subset hb hsub⟩)
  . exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,build_subset hb hsub⟩)
theorem liveTrace_card {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=ih htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    simp only [List.length_cons];omega
  . simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem liveTrace_separates (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
  obtain ⟨w,hw,hD⟩:=ih htl
  rcases Finset.mem_insert.mp hw with rfl | hw
  . rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
  . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem liveTrace_tight (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=liveTrace_card htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih htl hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def liveStepPor (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,stepOk bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def livePor:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',liveStepPor bop uop ls s z s'/\livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:livePor bop uop goal ls zs s) :
  liveTrace bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma swap_or_shorten {s0 s1 s2:Finset ℕ} {z1 z2:ℕ}
  (h1:liveStep bop uop s0 z1 s1) (h2:liveStep bop uop s1 z2 s2)
  (hnot:¬ liveStepPor bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0,liveStep bop uop s' z1 s2) \/
  (z2 < z1/\∃ sm,liveStep bop uop s0 z2 sm/\liveStep bop uop sm z1 s2):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1 ∉ r1:=fun hm=>hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq:r1=A2 ∪ Q:=by
  ext x
  have hmem:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [hz1_nr1,hz1_nA2,hz1_nQ]
  . simpa [Finset.mem_insert,hx] using hmem
 by_cases hz2_0:z2 ∈ s0
 . left
   have hz2_nr1:z2 ∉ r1:=fun hm=>hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
   have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   . rw [hs0,hr1_eq];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert]
     constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl hz2_A1
       . exact Or.inr h
   . rw [hs2,hr2_eq,Finset.insert_comm]
 . right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
    ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   . rw [hs0,hr1_eq];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact hne he
     . exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [hs2,hr2_eq,Finset.insert_comm]
def listLex:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\listLex xs ys)
 | _,_=>False
lemma listLex_append_left (pfx:List ℕ) {xs ys:List ℕ} (h:listLex xs ys) :
  listLex (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma exists_lex_min:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ listLex ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,hlen,hP⟩
  have hx:xs=[]:=List.eq_nil_of_length_eq_zero hlen
  subst hx
  exact ⟨[],rfl,hP,fun ys hly _=>by rw [List.eq_nil_of_length_eq_zero hly];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have hex_hd:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,hlen,hP⟩
   cases xs with
   | nil=>simp at hlen
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
  let a0:=Nat.find hex_hd
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec hex_hd
  obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl=>P (a0::tl)) ha0
  refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=>?_⟩
  cases ys with
  | nil=>simp at hly
  | cons b yt =>
   rcases hlex with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
   . exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,liveStep bop uop s0 z sm/\traceReach bop uop zs sm s
lemma traceReach_append {p q:List ℕ} {s0 s1 s2:Finset ℕ}
  (h1:traceReach bop uop p s0 s1) (h2:traceReach bop uop q s1 s2) :
  traceReach bop uop (p++q) s0 s2:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma traceReach_snoc {p:List ℕ} {s0 s1 s2:Finset ℕ} {z:ℕ}
  (h1:traceReach bop uop p s0 s1) (h2:liveStep bop uop s1 z s2) :
  traceReach bop uop (p++[z]) s0 s2 :=
 traceReach_append h1 ⟨s2,h2,rfl⟩
lemma traceReach_to_liveTrace {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:traceReach bop uop p s0 s1) (h2:liveTrace bop uop goal q s1) :
  liveTrace bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma traceReach_reachAv {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:traceReach bop uop p s0 s) :
  reachAv bop uop p.length av0 s:=by
 have h0:reachAv bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 s2:Finset ℕ),
   reachAv bop uop u av0 s1->traceReach bop uop p s1 s2->reachAv bop uop (u+p.length) av0 s2:=by
  intro p;induction p with
  | nil=>intro u s1 s2 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm,hst,htr⟩
   have hr':=liveStep_reachAv hr hst
   have res:=ih (u+1) sm s2 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ liveTrace bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,liveTrace bop uop goal ys s')->¬ listLex ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   traceReach bop uop pfx s0 s ->
   liveTrace bop uop goal sfx s ->
   livePor bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next,hst2,htr_tl⟩
  have hpor2:liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:=by
   cases hpeq:pfx.reverse with
   | nil =>
    have hp:pfx=[]:=List.reverse_eq_nil_iff.mp hpeq
    subst hp
    rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
    exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
   | cons z1 prev_rev =>
    have hp:pfx=prev_rev.reverse++[z1]:=by
     have:=congrArg List.reverse hpeq;simpa using this
    have hlast:pfx.getLastD 0=z1:=by rw [hp];simp
    rw [hlast]
    by_contra hnot
    have hsplit:∃ s_prev,traceReach bop uop prev_rev.reverse s0 s_prev/\liveStep bop uop s_prev z1 s:=by
     rw [hp] at hreach
     have go:∀ L s_cur,traceReach bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,traceReach bop uop L s_cur s_prev/\liveStep bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold traceReach at hr
       rcases hr with ⟨sm,hs1,hsm⟩
       unfold traceReach at hsm;subst hsm
       exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm,liveStep bop uop s_cur u sm/\traceReach bop uop (us++[z1]) sm s at hr
       rcases hr with ⟨sm,hsu,htr_u⟩
       obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
       exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
    rcases swap_or_shorten hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:reachAv bop uop prev_rev.reverse.length av0 s' :=
       reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
      have htr_short:liveTrace bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:build bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using liveTrace_to_build htr_short
      have hb_all:build bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       reachAv_build hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=compress_trace hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:liveTrace bop uop goal ys s0 :=
       traceReach_to_liveTrace hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:listLex ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact listLex_append_left prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':traceReach bop uop (pfx++[z2]) s0 s_next:=traceReach_snoc hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem exists_min_por {k:ℕ} {av0:Finset ℕ} (h:build bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,livePor bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=compress_trace h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,liveTrace bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,liveTrace bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ liveTrace bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  exists_lex_min t (fun xs=>∃ s ⊆ av0,liveTrace bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem all_first {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem all_next {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem ball_nil {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem ball_cons {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem singleton_list_map {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma split_two {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl hab
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem hb'
      exact ⟨[],l1,post,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem ha'
      exact ⟨[],l1,post,Or.inr rfl⟩
    . obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,post,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,post,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma lor_eq (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma xor_eq (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem brec {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def laneVal (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma laneVal_eq (x l:ℕ):laneVal x l=(x/64^l) % 64:=by
 unfold laneVal
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma laneVal_zero (x:ℕ):laneVal x 0=x % 64:=by rw [laneVal_eq];simp
lemma laneVal_succ (x l:ℕ):laneVal x (l+1)=laneVal (x/64) l:=by
 rw [laneVal_eq,laneVal_eq,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma laneVal_land (x y l:ℕ):laneVal (x&&&y) l=laneVal x l&&&laneVal y l:=by
 unfold laneVal
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l:ℕ):laneVal (x|||y) l=laneVal x l|||laneVal y l:=by
 unfold laneVal
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_add_packed:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,laneVal x l+laneVal y l < 64) ->
  x+y < 64^L/\∀ l < L,laneVal (x+y) l=laneVal x l+laneVal y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hsum
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,laneVal (x/64) l+laneVal (y/64) l < 64:=fun l hl=>by
   simpa [laneVal_succ] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
    | succ l=>rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,laneVal y l<=laneVal x l) ->
  x - y < 64^L/\∀ l < L,laneVal (x - y) l=laneVal x l - laneVal y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hle
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64<=x % 64:=by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,laneVal (y/64) l<=laneVal (x/64) l:=fun l hl=>by
   simpa [laneVal_succ] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,laneVal b l<=laneVal a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [laneVal_succ] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
  | succ l=>rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*packedGuard L
def packedBInit (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*packedBInit K rest
lemma laneVal_guard_iff:∀ (L x:ℕ),x < 64^L ->
  (x&&&packedGuard L=packedGuard L<->∀ l < L,32<=laneVal x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [packedGuard]
 | succ L ih =>
  intro x hx
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hsplit:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b
   constructor
   . intro h;constructor
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,Bool.true_and];rw [← Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
   . rintro ⟨hlo,hhi⟩
     apply Nat.eq_of_testBit_eq;intro r
     by_cases hr:r < 6
     . have h64:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
       simp only [hr,decide_true,Bool.true_and] at h1
       rw [Nat.testBit_land];exact h1
     . have h64:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
       rw [hr',Nat.testBit_land];exact h1
  rw [hsplit]
  unfold packedGuard
  have hm:(32+64*packedGuard L) % 64=32:=by omega
  have hd:(32+64*packedGuard L)/64=packedGuard L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [laneVal_zero];exact h0
    | succ l=>rw [laneVal_succ];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [laneVal_succ] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  packedBInit K lanes < 64^lanes.length /\
  ∀ l < lanes.length,laneVal (packedBInit K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [packedBInit],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold packedBInit
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [laneVal_zero];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [laneVal_succ]
     have hdiv:((32+K - p.2)+64*packedBInit K rest)/64=packedBInit K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma bit01_and {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma bit01_and_add {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def uopM (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def inAvailM (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma bopM_comm (M a b:ℕ):bopM M a b=bopM M b a:=by
 simp [bopM,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma restrict_and (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:inAvailM M' av (a&&&M')) (hb:inAvailM M' av (b&&&M'))
  (hz:z ∈ bopM M a b) :
  inAvailM M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ bopM M' a' b'):=by
 simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [restrict_and] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,restrict_and];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [restrict_or] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma restrict_step_uop {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:inAvailM M' av (a&&&M')) (hz:z ∈ uopM M a) :
  inAvailM M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ uopM M' a'):=by
 simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [restrict_xor hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def isFlatOn (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma isFlatOn_iff (M' w:ℕ):isFlatOn M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold isFlatOn;simp
theorem liveTrace_proj_submat {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   liveTrace (bopM M) (uopM M) target zs s ->
   (∀ w ∈ s,inAvailM M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>isFlatOn M' w=true)).card<=zs.length /\
    build (bopM M') (uopM M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:isFlatOn M' target=false:=by
   cases h:isFlatOn M' target
   . rfl
   . rcases (isFlatOn_iff M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>isFlatOn M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [hnf]
  refine ⟨0,by simp [hfc],?_⟩
  rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hm
 | cons z zs ih =>
  intro s av htr hinv
  rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hinv_rest:∀ w ∈ rest,inAvailM M' av (w&&&M'):=fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>isFlatOn M' w=true)).card <=
      (rest.filter (fun w=>isFlatOn M' w=true)).card +
      (if isFlatOn M' a=true then 1 else 0)+(if isFlatOn M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>isFlatOn M' w=true))
      (rest.filter (fun w=>isFlatOn M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>isFlatOn M' w=true)).card <=
       (if isFlatOn M' a=true then 1 else 0)+(if isFlatOn M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>isFlatOn M' w=true)).card =
      (rest.filter (fun w=>isFlatOn M' w=true)).card+(if isFlatOn M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:isFlatOn M' a=true->isFlatOn M' b=true->isFlatOn M' z=true:=by
     intro hfa hfb
     rw [isFlatOn_iff] at hfa hfb ⊢
     simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [restrict_and]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [restrict_or]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:isFlatOn M' a=true\/isFlatOn M' b=true\/isFlatOn M' z=true
    . have hz_in:inAvailM M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
         . simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [restrict_and,h0];left;simp
           . rw [restrict_or,h0,Nat.zero_or];exact hb_inv
         . simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [restrict_and,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [restrict_or,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
         . simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [restrict_and,h0];left;simp
           . rw [restrict_or,h0,Nat.or_zero];exact ha_inv
         . simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [restrict_and,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [restrict_or,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,inAvailM M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:isFlatOn M' a <;> cases hfb:isFlatOn M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':isFlatOn M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':isFlatOn M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':isFlatOn M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,inAvailM M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:isFlatOn M' z=isFlatOn M' a:=by
     rw [hzeq,Bool.eq_iff_iff,isFlatOn_iff,isFlatOn_iff,restrict_xor hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>isFlatOn M' w=true)).card <=
      (rest.filter (fun w=>isFlatOn M' w=true)).card+(if isFlatOn M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if isFlatOn M' a=true then {a} else ∅)
      (rest.filter (fun w=>isFlatOn M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>isFlatOn M' w=true)).card =
      (rest.filter (fun w=>isFlatOn M' w=true)).card+(if isFlatOn M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:isFlatOn M' a=true
    . have hz_in:inAvailM M' av (z&&&M'):=by
       rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,inAvailM M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,inAvailM M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
      . have hinv':∀ w ∈ insert z rest,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def enc:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*enc l
theorem testBit_enc (l:List Bool) (i:ℕ):(enc l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [enc]
 | cons b l ih =>
  cases i with
  | zero=>simp only [enc,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [enc];cases b
   . simp
   . simp;omega
def loOf (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=enc (pairs.map fun pq=>w.testBit pq.1)
def hiOf (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=enc (pairs.map fun pq=>w.testBit pq.2)
lemma getD_map_bool {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma testBit_loOf (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (loOf pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [loOf,testBit_enc,getD_map_bool]
lemma testBit_hiOf (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (hiOf pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [hiOf,testBit_enc,getD_map_bool]
lemma loOf_and (pairs:List (ℕ×ℕ)) (a b:ℕ):loOf pairs (a&&&b)=loOf pairs a&&&loOf pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,testBit_loOf,testBit_loOf,testBit_loOf]
 split_ifs <;> simp
lemma loOf_or (pairs:List (ℕ×ℕ)) (a b:ℕ):loOf pairs (a|||b)=loOf pairs a|||loOf pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,testBit_loOf,testBit_loOf,testBit_loOf]
 split_ifs <;> simp
lemma hiOf_and (pairs:List (ℕ×ℕ)) (a b:ℕ):hiOf pairs (a&&&b)=hiOf pairs a&&&hiOf pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,testBit_hiOf,testBit_hiOf,testBit_hiOf]
 split_ifs <;> simp
lemma hiOf_or (pairs:List (ℕ×ℕ)) (a b:ℕ):hiOf pairs (a|||b)=hiOf pairs a|||hiOf pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,testBit_hiOf,testBit_hiOf,testBit_hiOf]
 split_ifs <;> simp
lemma loOf_xor {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  loOf pairs (M^^^a)=(2^pairs.length - 1)^^^loOf pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_loOf,testBit_loOf]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma hiOf_xor {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  hiOf pairs (M^^^a)=(2^pairs.length - 1)^^^hiOf pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_hiOf,testBit_hiOf]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def mkPairs (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma valid_mkPairs (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ mkPairs M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure W where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure St where
 ls:ℕ
 pz:ℕ
 ws:List W
 deriving DecidableEq
section FastEval
def st (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def stT {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem st_eq (n:ℕ) (f:ℕ->Bool):st n f=f n:=by cases n <;> rfl
theorem stT_eq {α:Type} (n:ℕ) (f:ℕ->α):stT n f=f n:=by cases n <;> rfl
def orB (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem orB_eq (x y:Bool):orB x y=(x||y):=by cases x <;> rfl
def porOk (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def porOk1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem porOk_of (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):porOk ls a b s=true:=by
 unfold porOk;simp only [brec]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem porOk1_of (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):porOk1 ls a s=true:=by
 unfold porOk1;simp only [brec]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def wsep (d:Bool) (w:W):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def ncuts (d:Bool) (ws:List W):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d:Bool):ncuts d []=0:=rfl
theorem ncuts_cons (d:Bool) (w:W) (ws:List W):ncuts d (w::ws)=(wsep d w)|||ncuts d ws:=rfl
theorem ncuts_append (d:Bool) (l1 l2:List W):ncuts d (l1++l2)=ncuts d l1|||ncuts d l2:=by
 induction l1 with
 | nil=>simp [ncuts_nil]
 | cons x xs ih=>simp [ncuts_cons,ih,Nat.or_assoc]
theorem testBit_ncuts (d:Bool) (ws:List W) (r:ℕ) :
  (ncuts d ws).testBit r=ws.any (fun w=>(wsep d w).testBit r):=by
 induction ws with
 | nil=>simp [ncuts_nil]
 | cons w ws ih=>simp [ncuts_cons,ih]
def disjPairGo (m60:ℕ) (ws:List W):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   stT (Nat.land w.hi w.s1) (fun wA =>
   stT (ncuts true tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (st (Nat.lor r0 w.s0) (fun r1 =>
      st (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (orB
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def disjPair (m60:ℕ) (ws:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z:ℕ) (ws:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem memW_eq (z:ℕ) (ws:List W):memW z ws=(ws.map W.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (memW z xs) true (Nat.beq z x.tt)=_
  rw [brec,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def isFreshW (cell z:ℕ) (ws:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (memW z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem isFreshW_true {cell z:ℕ} {ws:List W} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map W.tt) :
  isFreshW cell z ws=true:=by
 unfold isFreshW;simp only [brec,memW_eq]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map W.tt).contains z=false:=by
  cases h:(ws.map W.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def revK (xs acc:List W) (k:List W->Bool):Bool :=
 List.rec (motive:=fun _=>List W->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem revK_eq (xs:List W):∀ acc k,revK xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change revK xs (x::acc) k=_;rw [ih];simp
def isGoalW (target:ℕ) (ws:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem isGoalW_eq (target:ℕ) (ws:List W):isGoalW target ws=(ws.map W.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [isGoalW];rfl
  | cons _ _=>simp [isGoalW]
def reach1W (target ngoal:ℕ) (ws:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def reach2W (cell target ngoal:ℕ) (ws:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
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
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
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
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def lenW (ws:List W):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem lenW_eq (ws:List W):lenW ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change lenW _+1=_+1;rw [ih]
def callChk (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List W->Bool) (ls z:ℕ) (c:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (disjPair m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
  chkT
def bOneG (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List W->Bool)
  (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (st (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  st (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  st (Nat.xor zlo zhi) fun zs1 =>
  st (Nat.land zlo zs1) fun zs0 =>
  st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  revK mid post fun m=>revK pre m fun r =>
   orB
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (callChk m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (orB
    (Bool.rec (motive:=fun _=>Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (callChk m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (orB
    (Bool.rec (motive:=fun _=>Bool) false
     (st (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (callChk m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (callChk m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def bOneL (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List W->Bool) (ws:List W)
  (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt:ℕ):Bool :=
 st (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 st (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 st (Nat.lor x y) fun zc =>
 st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (isFreshW cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool) (ws:List W)
  (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool):Bool :=
 st (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool) (ws:List W)
  (a:W) (sa:ℕ) (pre:List W) (rem mid:List W) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List W->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   st (wsep d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def bOuter (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool) (ws:List W)
  (rem pre:List W) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List W->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   st (wsep d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def uOneG (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List W->Bool)
  (a:W) (preCut:ℕ) (pre post:List W) (tt pz0:ℕ):Bool :=
 (st (Nat.xor m60 a.lo) fun zlo =>
  st (Nat.xor m60 a.hi) fun zhi =>
  st (Nat.land a.hi a.s1) fun zs0 =>
  st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 a.s1 d)) fun baseZ =>
  revK pre post fun r =>
   orB
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (callChk m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (callChk m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List W->Bool) (ws:List W)
  (a:W) (preCut:ℕ) (pre post:List W) (tt:ℕ):Bool :=
 st (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
    (isFreshW cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool) (ws:List W)
  (a:W) (preCut:ℕ) (pre post:List W):Bool :=
 st (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
   (porOk1 ls a.tt tt)
def uAux (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool) (ws:List W)
  (rem pre:List W) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List W->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut (wsep d a))) true
    (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def stepF (cell target m60 guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List W->Bool) (ls pz:ℕ) (ws:List W):Bool :=
 st (lenW ws) fun sz =>
  st (Nat.succ nk) fun maxNext =>
   orB (isGoalW target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
        (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
      (Nat.beq (ncuts false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def noptF (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->List W->Bool)
  (fun _ _ ws=>isGoalW target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List W->Bool)
    (fun _ _ ws=>reach1W target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List W->Bool)
      (fun _ _ ws=>reach2W cell target ngoal ws)
      (fun k2 _=>stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
      k1)
    k)
def rOfW (pre mid post:List W):List W:=pre.reverse++(mid.reverse++post)
def keepChk (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List W):List St :=
 if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if disjPair m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem callChk_eq (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List W->Bool) (ls pz:ℕ) (c:List W) :
  callChk m60 chkT chkS next ls pz c=(keepChk m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold callChk keepChk;simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W)
  (a b:W) (sa sb pmCut:ℕ) (r post:List W) (isOr:Bool):List St :=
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
 let nw:W:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then keepChk m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then keepChk m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then keepChk m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then keepChk m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def kidsBInner (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
  List W->List W->ℕ->List St
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=wsep d b
  let r:=rOfW pre mid post
  kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W->List W->ℕ->List St
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=wsep d a
  kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def kidsUOne (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (preCut:ℕ) (r post:List W):List St :=
 let tt:=Nat.xor cell a.tt
 if !porOk1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !isFreshW cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:W:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ:=Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
 (if Nat.ble sz maxNext&&Nat.beq baseZ m60
  then keepChk m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then keepChk m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def kidsU (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W->List W->ℕ->List St
 | [],_,_=>[]
 | a::post,pre,preCut =>
  kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  kidsU cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (wsep d a))
def kidsL (cell m60 guard:ℕ) (nk:ℕ) (st0:St):List St :=
 let sz:=lenW st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem bOne_eq (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool)
  (ws:List W) (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) :
  bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold bOne bOneL bOneG kidsBOne rOfW
 simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases isFreshW cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          if_bool_any,hd,Bool.and_assoc]
 . cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases isFreshW cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          if_bool_any,hd,Bool.and_assoc]
theorem bInner_eq (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool)
  (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
  ∀ rem mid pmCut,
   bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change st (wsep d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [st_eq,brec,brec,ih,bOne_eq,bOne_eq]
  simp only [kidsBInner,List.any_append]
  cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool)
  (ws:List W) :
  ∀ rem pre preCut,
   bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change st (wsep d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [st_eq,brec,ih,bInner_eq]
  simp only [kidsBOuter,List.any_append]
  cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool)
  (ws:List W) (a:W) (preCut:ℕ) (pre post:List W) :
  uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
   (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold uOne uOneL uOneG kidsUOne
 simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases porOk1 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases isFreshW cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,if_bool_any,hd,Bool.and_assoc]
theorem uAux_eq (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List W->Bool)
  (ws:List W) :
  ∀ rem pre preCut,
   uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (uAux cell m60 guard d maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut (wsep d a))) true
   (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post)=_
  rw [brec,ih,uOne_eq]
  simp only [kidsU,List.any_append]
  cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List W->Bool) (st0:St) :
  stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
   (isGoalW target st0.ws||(kidsL cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws)):=by
 unfold stepF kidsL
 simp only [st_eq,orB_eq,brec,bOuter_eq,uAux_eq]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 . simp [List.any_append]
 . cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k:ℕ) (L:List St)
  (h1:L.all (fun s=>!isGoalW target s.ws)=true)
  (h2:(L.flatMap (kidsL cell m60 guard (k+2))).all
   (fun s=>!noptF cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!noptF cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 change !stepF cell target m60 guard (k+2) (noptF cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
 rw [stepF_eq]
 have hng:isGoalW target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(kidsL cell m60 guard (k+2) s).any (fun c=>noptF cell target ngoal m60 guard (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (kidsL cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def sumC (ws:List W):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def okRoot (m60 guard binit k:ℕ) (l:List W):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
 Nat.beq (ncuts (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,laneVal x l<=1/\(laneVal x l=1->P l)
structure WWF (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:W):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=loOf pairs w.tt
 hhi:w.hi=hiOf pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:bitLane w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:bitLane w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma WWF_c_bitLane {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:W}
  (hw:WWF M pairs lanes w) :
  bitLane w.c lanes.length (fun l=>isFlatOn (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,laneVal_lor]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=bit01_or ha1 hb1
 refine ⟨h1,fun he=>(isFlatOn_iff _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:W}
  (hw:WWF M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma WWF_testBit_sA {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:W}
  (hw:WWF M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma WWF_testBit_s1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:W}
  (hw:WWF M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma WWF_and {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:W}
  (ha:WWF M pairs lanes a) (hb:WWF M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  WWF M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [restrict_and,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,loOf_and]
 . rw [ha.hhi,hb.hhi,hiOf_and]
 . refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [laneVal_lor]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=bit01_or u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [restrict_and]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨lt_64_pow_land_left ha.hb.1,fun l hl=>?_⟩
   rw [laneVal_land]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=bit01_and u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [restrict_and,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma WWF_or {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:W}
  (ha:WWF M pairs lanes a) (hb:WWF M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  WWF M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [restrict_or,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,loOf_or]
 . rw [ha.hhi,hb.hhi,hiOf_or]
 . refine ⟨lt_64_pow_land_left ha.ha.1,fun l hl=>?_⟩
   rw [laneVal_land]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=bit01_and u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [restrict_or,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [laneVal_lor]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=bit01_or u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [restrict_or]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]
lemma WWF_not {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:W}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:WWF M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  WWF M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,loOf_xor (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,hiOf_xor (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_loOf,testBit_hiOf]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma flat_binary_closed {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:W}
  (ha:WWF M pairs lanes a) (hb:WWF M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   laneVal (a.c&&&b.c) l<=laneVal zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
 . exact bit01_closed_and h1 h2 h3 h4
 . exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ uopM M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List W} (hwf:∀ w ∈ ws,WWF M pairs lanes w)
  (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
  ncuts true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=liveTrace_separates (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [WWF_testBit_s1 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(wsep true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [WWF_testBit_s1 (hwf w hw)] at hwr;simp [hr] at hwr
lemma ncuts0_of_live {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
  (hwf:∀ w ∈ ws,WWF M pairs lanes w)
  (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  ncuts false ws=2^pairs.length - 1:=by
 have hcard_le:=liveTrace_card h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=liveTrace_tight (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [WWF_testBit_s0 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(wsep false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [WWF_testBit_s0 (hwf w hw)] at hwr;simp [hr] at hwr
theorem liveTrace_slack1_split {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),liveTrace (bopM M) (uopM M) target zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro s htr hc
  rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have htcard:=liveTrace_card htl;rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases hreuse:a ∈ rest\/b ∈ rest
    . have hrc:rest.card>=zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc
       rcases hreuse with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have ht_eq:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem hzr];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=liveTrace_tight (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at hreuse;obtain ⟨ha_nr,hb_nr⟩:=hreuse
      have hsc:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
      have ht_eq:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih (insert z rest) htl ht_eq
      have hsubR:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have hsubS:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases hzR:z ∈ R'
      . have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
        have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
         hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu huS
          rcases Finset.mem_insert.mp hu with rfl | hu1
          . exact ha_nr (hSrest huS)
          . rcases Finset.mem_insert.mp hu1 with rfl | hu2
            . exact hb_nr (hSrest huS)
            . exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
        . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
          . by_cases hwz:w=z
            . subst hwz
              rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
          . exact Or.inr ⟨w,hw,hwA⟩
      . by_cases hzS:z ∈ S'
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu huR
            rcases Finset.mem_insert.mp hu with rfl | hu1
            . exact ha_nr (hRrest huR)
            . rcases Finset.mem_insert.mp hu1 with rfl | hu2
              . exact hb_nr (hRrest huR)
              . exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
          . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            . exact Or.inl ⟨w,hw,hw0⟩
            . by_cases hwz:w=z
              . subst hwz
                rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hs':s=insert a rest:=by rw [hs];ext x;simp
    have ha_nr:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have hsc:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem ha_nr]
    have ht_eq:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    have hzeq:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=liveTrace_tight (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma suf_eq_m60 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List W) (hwf:∀ w ∈ rest,WWF M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map W.tt).toFinset) (hS:S ⊆ (rest.map W.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,lor_eq,lor_eq]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,testBit_ncuts,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [WWF_testBit_s1 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [WWF_testBit_s1 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(wsep true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(wsep true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma disjPairGo_of_split {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List W),(ws.map W.tt).Nodup->(∀ w ∈ ws,WWF M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map W.tt).toFinset->S ⊆ (ws.map W.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->r0.testBit r=false/\sA.testBit r=false) ->
   disjPairGo (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,lor_eq];apply Nat.eq_of_testBit_eq;intro r
  rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < pairs.length
  . simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
    . exact Or.inl h1
    . exact Or.inr h2
    . simp at hw
    . simp at hw
  . simp only [hr,decide_false]
    have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr);simp [h1,h2]
 | cons w rest ih =>
  intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map W.tt/\(rest.map W.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,WWF M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (stT (Nat.land w.hi w.s1) (fun wA=>stT (ncuts true rest) (fun suf =>
   fun r0 sA=>Bool.rec (st (Nat.lor r0 w.s0) (fun r1=>st (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (orB
     (Bool.rec false (disjPairGo (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (disjPairGo (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (disjPairGo (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (disjPairGo (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [stT_eq,st_eq,brec]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map W.tt).toFinset->A.erase w.tt ⊆ (rest.map W.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [lor_eq,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [lor_eq,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor r0 w.s0) r0=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor r0 w.s0=r0:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [lor_eq,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [lor_eq,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,orB_eq,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map W.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map W.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
  (hwf:∀ w ∈ ws,WWF M pairs lanes w)
  (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  disjPair (2^pairs.length - 1) ws=true:=by
 unfold disjPair;rw [brec]
 by_cases h0:Nat.beq (ncuts false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=liveTrace_card h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma reach1W_complete {M target:ℕ} {zs:List ℕ} {ws:List W}
  (hnd:(ws.map W.tt).Nodup)
  (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle:zs.length<=1) :
  reach1W target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=singleton_list_map hnd h
  simp [reach1W,orB_eq,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  change insert z rest={target} at htl
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hr0:rest=∅:=by
   have hc:=congrArg Finset.card htl
   rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst hr0
  have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
  subst hzg
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map W.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
    match ws,hlen,hs' with
    | [x,y],_,hs' =>
     have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [reach1W,orB_eq,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,lor_eq];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map W.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=singleton_list_map hnd hs'
    simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [reach1W,orB_eq,hx,hae]
lemma reach2W_complete {M target:ℕ} {zs:List ℕ} {ws:List W}
  (hnd:(ws.map W.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle:zs.length<=2) :
  reach2W M target (M^^^target) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have hr1:=reach1W_complete hnd h h1
   cases ws with
   | nil=>simp [reach1W] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [reach2W,reach1W] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [reach1W] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=liveTrace_card h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨s2,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
    change insert z2 rest2={target} at htl
    have hzr2:z2 ∉ rest2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
    have hr20:rest2=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr20
    have hz2g:z2=target:=Finset.singleton_injective (by simpa using htl)
    subst z2
    have hs1':insert z1 rest1=A2:=by simpa using hs1
    have hzr1:z1 ∉ rest1:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
    have hws_ne:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,hws_ne with
    | [x],_,_ =>
     have hxfs:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . exfalso
       have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       simp only [Finset.mem_singleton] at ha hb;exact hab (ha.trans hb.symm)
     . have hxa:x.tt=a:=by
        have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
        exact (Finset.mem_singleton.mp ha).symm
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       have hr1_sub:rest1 ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
        simpa [hxa] using this
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . exfalso
         have hsub2:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
         have hu:u=z1\/u=a:=by simpa using hsub2 (by simp)
         have hv:v=z1\/v=a:=by simpa using hsub2 (by simp)
         have huv_pair:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
         simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at this
         have hxt:x.tt=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
         simp [reach2W,orB_eq,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq,xor_eq]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
        rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz1.1
        . rcases hz1.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
         rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
         . right;right;left;rw [h,(habsorb x.tt y.tt).1]
         . left;rw [h,(habsorb x.tt y.tt).2.1]
         . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
         . right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
         . left;rw [h,(habsorb x.tt y.tt).2.2.1]
         . right;right;right;left;rw [h,(habsorb x.tt y.tt).2.2.2]
         . right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
         . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:z1=M^^^target:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rw [← hu_eq] at h1
          have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
         rcases hz1_op with he | he
         . right;right;right;right;left;exact he.symm.trans hz2_eq
         . right;right;right;right;right;left;exact he.symm.trans hz2_eq
     . have ha_xy:a=x.tt\/a=y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
         . exfalso
           have hza:=hcomp_and_or x.tt (hsub x (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases htz with h | h
           . right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
         . rcases htz with h | h
           . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (hz1_eq ▸ h).symm
         . exfalso
           have hza:=hcomp_and_or y.tt (hsub y (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at h1
         have hat:a=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
         rcases ha_xy with rfl | rfl
         . left;exact hat
         . right;left;exact hat
    | [x,y,w],_,_ =>
     have hnd3:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp hnd
      have h2:=List.nodup_cons.mp h1.2
      exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have h3fs:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have hcard3:(A1 ∪ rest1).card=3:=by
      rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
        Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
     . rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
       . have hrcard:rest1.card=1:=by
          have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
         obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
         subst hc_eq
         have huv_pair:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have habc:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
          rw [h3fs];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
         have ha_nc:a≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hb_nc:b≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hperm3:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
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
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq]
         have hl3:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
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
       . exfalso
         have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem hzr1] at hc1
         have hr0:rest1.card=0:=by omega
         have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1
         have h2:=Finset.card_insert_le a {b};simp at h2;omega
     . exfalso
       have hrcard:rest1.card<=1:=by
        rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
        . have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
        . have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def sumLaneC (ws:List W) (l:ℕ):ℕ:=(ws.map fun w=>laneVal w.c l).sum
lemma sumLaneC_le_filter {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  sumLaneC ws l<=((ws.map W.tt).toFinset.filter (fun t=>isFlatOn (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [sumLaneC]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,WWF M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(WWF_c_bitLane hwf_w).2 l hl
  simp only [sumLaneC,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map W.tt).toFinset.filter (fun t=>isFlatOn (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:isFlatOn (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold sumLaneC at iht;omega
  . have hc0:laneVal w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def LaneInv (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List W):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  laneVal pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,inAvailM M_l av (w.tt&&&M_l)) /\
   laneVal pz l+lb_l+sumLaneC ws l=32+u+k
lemma laneInv_guard {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ build (bopM p.1) (uopM p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List W}
  (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M pairs lanes w)
  (hinv:LaneInv avM_fn lanes k pz ws)
  (htr:liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle:zs.length<=k) :
  pz&&&packedGuard lanes.length=packedGuard lanes.length:=by
 rw [laneVal_guard_iff lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map W.tt).toFinset,inAvailM (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
 have hb_all:=reachAv_build hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (build_mono hb_all (by omega))
 have hfc:=sumLaneC_le_filter hnd hwf hl
 omega
lemma mem_kidsBInner_app {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List W} {a b:W} :
  ∀ (l1 acc:List W) (accCut:ℕ) (post:List W) (c:St),
   (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
      (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse++acc) post) post false \/
    c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
      (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse++acc) post) post true) ->
   c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,kidsBInner,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,kidsBInner,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (wsep d y)) post c
  simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a b:W} :
  ∀ (l0 acc:List W) (accCut:ℕ) (l1 post:List W) (c:St),
   (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
      (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
      (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,kidsBOuter,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
  left;exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,kidsBOuter,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (wsep d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a:W} :
  ∀ (l0 acc:List W) (accCut:ℕ) (post:List W) (c:St),
   c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,kidsU,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,kidsU,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (wsep d y)) post c
  simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2:List W} (hp:l1.Perm l2) (l:ℕ):sumLaneC l1 l=sumLaneC l2 l :=
 (hp.map _).sum_eq
lemma laneInv_binary_step {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List W} {a b nw:W} (isOr:Bool)
  (hwf_a:WWF M pairs lanes a) (hwf_b:WWF M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ bopM M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:LaneInv avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=laneVal pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  LaneInv avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,laneVal pz0 l<=62 /\
   laneVal pz0 l+laneVal nw.c l=laneVal pz l+laneVal (a.c&&&b.c) l):=by
 have hac_bl:=WWF_c_bitLane hwf_a
 have hbc_bl:=WWF_c_bitLane hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=lt_64_pow_land_left hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
  . exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,laneVal nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
  . exact bit01_le1_and h1 h2 h3 h4
  . exact bit01_le1_or h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,laneVal (a.c&&&b.c) l<=1:=by
  intro l hl;rw [laneVal_land]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (bit01_and h1 h2).1
 have hadd:=laneVal_add_packed lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=laneVal_sub_packed lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=flat_binary_closed hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,laneVal ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=laneVal ((pz+(a.c&&&b.c)) - nw.c) l /\
   laneVal ((pz+(a.c&&&b.c)) - nw.c) l+laneVal nw.c l=laneVal pz l+laneVal (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:laneVal (a.c&&&b.c) l<=laneVal nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),inAvailM M_l av' (w.tt&&&M_l)) /\
    laneVal ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+sumLaneC (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:sumLaneC ws l=laneVal a.c l+laneVal b.c l+sumLaneC r l:=by
   rw [sumLaneC_perm hperm l];simp only [sumLaneC,List.map_cons,List.sum_cons];omega
  have hsum_nwr:sumLaneC (nw::r) l=laneVal nw.c l+sumLaneC r l:=by
   simp only [sumLaneC,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:laneVal a.c l=0/\laneVal b.c l=0
  . rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,reachAv_snoc_noop hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:laneVal (a.c&&&b.c) l=0:=by rw [laneVal_land,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,reachAv_snoc_bop hr_av ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases hav_ws b hb_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have hab0:laneVal (a.c&&&b.c) l=0:=by rw [laneVal_land,hboth0.1,hboth0.2];rfl
        omega
  . have hone:laneVal a.c l=1\/laneVal b.c l=1:=by omega
    have hz_in:inAvailM (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [restrict_and,h0];left;simp
         . rw [restrict_or,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [restrict_and,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [restrict_or,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [restrict_and,h0];left;simp
         . rw [restrict_or,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [restrict_and,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [restrict_or,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(bit01_and_add hca1 hcb1).2 hone
      rw [laneVal_land] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=laneVal_sub_packed lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:sumLaneC (nw::b::r) l=laneVal b.c l+sumLaneC (nw::r) l:=by
    simp only [sumLaneC,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=laneVal_sub_packed lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:sumLaneC (nw::a::r) l=laneVal a.c l+sumLaneC (nw::r) l:=by
    simp only [sumLaneC,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=laneVal_sub_packed lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=laneVal_sub_packed lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:sumLaneC (nw::a::b::r) l=laneVal a.c l+laneVal b.c l+sumLaneC (nw::r) l:=by
    simp only [sumLaneC,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma laneInv_unary_step {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List W} {a nw:W}
  (hwf_a:WWF M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ uopM M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:LaneInv avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=laneVal pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  LaneInv avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,laneVal pz0 l<=62/\laneVal pz0 l=laneVal pz l - laneVal a.c l):=by
 have hac_bl:=WWF_c_bitLane hwf_a
 have hsub0:=laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),inAvailM M_l av' (w.tt&&&M_l)) /\
    laneVal (pz - a.c) l+lb_l+sumLaneC (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:sumLaneC ws l=laneVal a.c l+sumLaneC r l:=by
   rw [sumLaneC_perm hperm l];simp only [sumLaneC,List.map_cons,List.sum_cons]
  have hsum_nwr:sumLaneC (nw::r) l=laneVal a.c l+sumLaneC r l:=by
   simp only [sumLaneC,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:laneVal a.c l=0
  . rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,reachAv_snoc_noop hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,reachAv_snoc_uop hr_av ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':laneVal a.c l=1:=by omega
    have hz_in:inAvailM (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,restrict_xor (hL_sub _ hmem)]
     rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,hr_av,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    . exact hz_in
    . rw [hwa];exact hav_ws a ha_in
    . exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:sumLaneC (nw::a::r) l=laneVal a.c l+sumLaneC (nw::r) l:=by
    simp only [sumLaneC,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma step_kidsL {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ build (bopM p.1) (uopM p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List W}
  (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws,WWF M pairs lanes w)
  (hinv:LaneInv avM_fn lanes (k+3) pz ws)
  (hpor:livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map W.tt≠[target]) :
  ∃ c ∈ kidsL M (2^pairs.length - 1) (packedGuard lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map W.tt).Nodup/\(∀ w ∈ c.ws,WWF M pairs lanes w) /\
    LaneInv avM_fn lanes (k+2) c.pz c.ws /\
    livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset:=by
 have htr:=livePor_to_trace hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=singleton_list_map hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=livePor_to_trace htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=liveTrace_card htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32<=laneVal pz l :=
   (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=packedGuard lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List W),
    (cws.map W.tt).Nodup->(∀ w ∈ cws,WWF M pairs lanes w) ->
    (cws.map W.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold keepChk;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
  . have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg W.tt he)
    have go:∀ {d:Bool} {a b:W} {l0 l1 post:List W},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map W.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ bopM M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List W,(cws.map W.tt).Nodup->(∀ w ∈ cws,WWF M pairs lanes w) ->
       (cws.map W.tt).toFinset=insert z rest->ncuts d cws=m60) ->
      ∃ c ∈ kidsBOuter M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map W.tt).Nodup/\(∀ w ∈ c.ws,WWF M pairs lanes w) /\
        LaneInv avM_fn lanes (k+2) c.pz c.ws /\
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset:=by
     intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map W.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map W.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:WWF M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:WWF M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,WWF M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:isFreshW M z ws=true :=
      isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:porOk ls a.tt b.tt z=true:=porOk_of ls a.tt b.tt z hpor_ab
     have hz_op:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,hz_eq⟩:=hz_op
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let nw:W:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:WWF M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact WWF_and hwf_a hwf_b
      . subst hz_eq;exact WWF_or hwf_a hwf_b
     have henne:∀ v,v ∈ r.map W.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map W.tt).toFinset=insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
       ext x;simp [(hperm.map W.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← hbase,← hset]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
      constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
        have h2:v≠b.tt:=fun h=>hb_nr (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ rest)
     let keepB:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=laneInv_binary_step (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map W.tt).Nodup/\(∀ w ∈ cws,WWF M pairs lanes w) /\
       (cws.map W.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have hz_nr:z ∉ r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map W.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map W.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length<=k+3:=by
         rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map W.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map W.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length<=k+3:=by
         rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map W.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map W.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length<=k+3:=by
         rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map W.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map W.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have hlen_c:(nw::a::b::r).length<=k+3:=by
         rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':LaneInv avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:laneVal cpz l<=laneVal pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=WWF_c_bitLane hwf_a;have hbc_bl:=WWF_c_bitLane hwf_b
       have h31:∀ j < lanes.length,31<=laneVal pz0 j:=by
        intro j hj
        have hq:laneVal pz0 j+laneVal nw.c j=laneVal pz j+laneVal (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(WWF_c_bitLane hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:ncuts d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)=ncuts d r:=by
      simp [r,ncuts_append,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ kidsBOne M m60 gd d (k+3) ws.length ls pz ws a b (wsep d a) (wsep d b)
       (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr:=by
      unfold kidsBOne
      have hpor':porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,land_eq,lor_eq,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
        wsep d nw|||ncuts d r:=by
       rw [hbase_cut,lor_eq,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:W)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        wsep d nw|||ncuts d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,land_eq,lor_eq,xor_eq] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (wsep d nw|||ncuts d r) m60=true:=by simpa [Nat.beq_eq,ncuts_cons] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (wsep d nw|||ncuts d r) (wsep d b)) m60=true:=by
         rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (wsep d nw|||ncuts d r) (wsep d a)) m60=true:=by
         rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have hmem_out:⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:rOfW (l0.reverse++[]) l1.reverse post=r:=by simp [rOfW,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold kidsL;simp only [lenW_eq]
    split_ifs with htight hcut0
    . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
      have hcut_child:∀ (cws:List W),(cws.map W.tt).Nodup->(∀ w ∈ cws,WWF M pairs lanes w) ->
        (cws.map W.tt).toFinset=insert z rest->ncuts false cws=m60:=by
       intro cws hnc hwfc hfc
       have hwr:ws.length<=rest.card+2:=by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
        have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
        have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
       have hclen:cws.length=k+3:=by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
       exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
      have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=split_two hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
    . exfalso
      have h0:=ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      simp [h0] at hcut0
    . have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=split_two hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:isFreshW M z ws=true :=
     isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:porOk1 ls a.tt z=true:=porOk1_of ls a.tt z (by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
     . exact Or.inr (Or.inr hlt))
    obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
    let r:=l0++post
    have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
    have hnd_ar:((a::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
    have ha_nr:a.tt ∉ r.map W.tt:=(List.nodup_cons.mp hnd_ar).1
    have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
    have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
    have hwf_a:WWF M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,WWF M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:W:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:WWF M pairs lanes nw:=by
     subst hzeq
     exact WWF_not (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
    have henne:∀ v,v ∈ r.map W.tt<->v ∈ rest/\v≠a.tt:=by
     intro v
     have hbase:(ws.map W.tt).toFinset=insert a.tt (r.map W.tt).toFinset:=by
      ext x;simp [(hperm.map W.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map W.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
     simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
     constructor
     . intro hv;have hne:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
       rcases he.mp (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact ⟨hr,hne⟩
     . rintro ⟨hv,hne⟩
       rcases he.mpr (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact hr
    let keepA:Bool:=decide (a.tt ∈ rest)
    have hli:=laneInv_unary_step (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
    have hstep_inv:=hli.1
    have hpz0_lt:=hli.2.1
    have hz_nr:z ∉ r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
    have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
    let cws:=if keepA then nw::a::r else nw::r
    let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
    have hnd_c:(cws.map W.tt).Nodup:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
     . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
    have hwfc:∀ w ∈ cws,WWF M pairs lanes w:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
    have hfc:(cws.map W.tt).toFinset=insert z rest:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl
         by_cases h1:v=a.tt
         . exact Or.inr (Or.inl h1)
         . exact Or.inr (Or.inr ⟨hv,h1⟩)
    have hlen_c:cws.length<=k+3:=by
     rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=WWF_c_bitLane hwf_a
       have hsa:=laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:ncuts true cws=m60:=ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)=ncuts true r:=by
     simp [r,ncuts_append]
    have hun:⟨z,cpz,cws⟩ ∈ kidsUOne M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:=by
     unfold kidsUOne
     have hpor':porOk1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [xor_eq,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':isFreshW M (Nat.xor M a.tt) ws=true:=by simpa [xor_eq,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:W)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1=wsep true nw|||ncuts true r:=by
      rw [hbase_cut,lor_eq,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (wsep true nw|||ncuts true r) m60=true:=by simpa [Nat.beq_eq,ncuts_cons] using hcut
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
       exact hmem_chk (true&&Nat.beq ws.length (k+3)) (true&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz - a.c) (nw::r) hnd_c hwfc hfc
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
       exact hmem_chk (true&&Nat.beq (Nat.succ ws.length) (k+3)) (true&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) hnd_c hwfc hfc
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
    have hmem_un:⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply mem_kidsU_app l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold kidsL;simp only [lenW_eq]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem noptF_complete {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ build (bopM p.1) (uopM p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
   (ws.map W.tt).Nodup->(∀ w ∈ ws,WWF M pairs lanes w) ->
   LaneInv avM_fn lanes k pz ws ->
   livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset ->
   zs.length<=k ->
   noptF M target (M^^^target) (2^pairs.length - 1) (packedGuard lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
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
    exact reach2W_complete hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    change stepF M target (2^pairs.length - 1) (packedGuard lanes.length) (k+2)
     (noptF M target (M^^^target) (2^pairs.length - 1) (packedGuard lanes.length) (k+2)) ls pz ws=true
    have hst:=stepF_eq M target (2^pairs.length - 1) (packedGuard lanes.length) (k+2)
     (noptF M target (M^^^target) (2^pairs.length - 1) (packedGuard lanes.length) (k+2)) ⟨ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map W.tt=[target]
    . left;simp [isGoalW_eq,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*packFlatA tt rest
def packFlatB (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*packFlatB tt rest
lemma packFlatA_bitLane (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  bitLane (packFlatA tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [packFlatA],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold packFlatA
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [laneVal_zero];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*packFlatA tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,land_eq] using he
    | succ l =>
     rw [laneVal_succ]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*packFlatA tt rest)/64 =
       packFlatA tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  bitLane (packFlatB tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [packFlatB],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold packFlatB
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [laneVal_zero];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*packFlatB tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,land_eq] using he
    | succ l =>
     rw [laneVal_succ]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*packFlatB tt rest)/64 =
       packFlatB tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List W} (hwf:∀ w ∈ ws,WWF M pairs lanes w) (hlen:ws.length<=63) :
  sumC ws < 64^lanes.length /\
  ∀ l < lanes.length,laneVal (sumC ws) l=sumLaneC ws l/\sumLaneC ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [sumC,sumLaneC,laneVal_eq],by simp [sumLaneC]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,WWF M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=WWF_c_bitLane hwf_w
  have hadd:=laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change laneVal (w.c+sumC rest) l=laneVal w.c l+sumLaneC rest l /\
   laneVal w.c l+sumLaneC rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def NM:ℕ:=36
def CELL_FULL:ℕ:=68719476735
def TARGET_FULL:ℕ:=16409575399
lemma hCELL_def:CELL_FULL=2^NM - 1:=by decide +kernel
lemma testBit_CELL (r:ℕ):CELL_FULL.testBit r=decide (r < NM):=by
 rw [hCELL_def,Nat.testBit_two_pow_sub_one]
def allCells:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def X_FULL:List (List Bool):=allCells.map oneRow
def INP_ALL:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def avM (M:ℕ):Finset ℕ:=(INP_ALL.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def SubRefute (M k:ℕ):Prop:=¬ build (bopM M) (uopM M) (TARGET_FULL&&&M) k (avM M)
def checkW (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:W):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (loOf pairs w.tt)&&Nat.beq w.hi (hiOf pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (packFlatA w.tt lanes)&&Nat.beq w.b (packFlatB w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):W :=
 let lo:=loOf pairs w
 let hi:=hiOf pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=packFlatA w lanes
 let b:=packFlatB w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def dedupNat:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then dedupNat xs acc else dedupNat xs (x::acc)
lemma checkW_WWF {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:W}
  (h:checkW M pairs lanes w=true):WWF M pairs lanes w:=by
 unfold checkW at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq,lor_eq,xor_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact packFlatA_bitLane w.tt lanes
 . rw [hb];exact packFlatB_bitLane w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def beh (W:List (List Bool)) (i:ℕ):ℕ:=enc (W.map fun w=>w.getD i false)
theorem getD_map_row (W:List (List Bool)) (i r:ℕ) :
  (W.map fun w=>w.getD i false).getD r false=(W.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases W[r]? <;> simp
theorem beh_testBit (W:List (List Bool)) (i r:ℕ) :
  (beh W i).testBit r=(W.getD r []).getD i false:=by
 rw [beh,testBit_enc,getD_map_row]
theorem row_of_lt {W:List (List Bool)} {r:ℕ} (h:r < W.length):W.getD r [] ∈ W:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem row_of_ge {W:List (List Bool)} {r:ℕ} (h:W.length<=r):W.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem getD_step_ne {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem mapstep_row (W:List (List Bool)) (g:Gate) (r:ℕ) :
  (W.map (fun w=>step w g)).getD r []=if r < W.length then step (W.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < W.length
 . simp [h]
 . simp [h]
theorem beh_old {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):beh (W.map (fun w=>step w g)) i=beh W i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [beh_testBit,beh_testBit,mapstep_row]
 by_cases h:r < W.length
 . simp only [h,↓reduceIte];rw [getD_step_ne (by rw [hl _ (row_of_lt h)];exact hi)]
 . simp only [h,↓reduceIte];rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length=L) {i:ℕ}
  (hi:L<=i):beh W i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [beh_testBit,Nat.zero_testBit]
 by_cases h:r < W.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)];exact hi)
 . rw [row_of_ge (Nat.le_of_not_lt h)];rfl
theorem beh_ltNM {W:List (List Bool)} (hN:W.length=NM) (i r:ℕ) (hr:NM<=r) :
  (beh W i).testBit r=false:=by
 rw [beh_testBit,row_of_ge (by omega)];rfl
lemma land_CELL {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x&&&CELL_FULL=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,testBit_CELL]
 by_cases h:r < NM <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x|||CELL_FULL=CELL_FULL:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,testBit_CELL]
 by_cases h:r < NM <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def okGateN (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem beh_new {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length=L)
  (hN:W.length=NM) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < NM->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(W.getD r []).getD i false)) /\
   (NM<=r->z.testBit r=false)) :
  beh (W.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [beh_testBit,mapstep_row]
 by_cases h:r < W.length
 . simp only [h,↓reduceIte]
   have:=getD_step_eq (w:=W.getD r []) (g:=g)
   rw [hl _ (row_of_lt h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem gate_stepM {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W,w.length=L)
  (hN:W.length=NM) (av:Finset ℕ) (hinv:∀ i,inAvailM CELL_FULL av (beh W i))
  (g:Gate) (hg:okGateN g) :
  ∃ z,(inAvailM CELL_FULL av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ bopM CELL_FULL a b) \/
    (∃ a ∈ av,z ∈ uopM CELL_FULL a)) /\
   beh (W.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=beh_ltNM hN
 have hmk:∀ r,NM<=r->CELL_FULL.testBit r=false:=fun r hr=>by rw [testBit_CELL];simp;omega
 have hmk':∀ r,r < NM->CELL_FULL.testBit r=true:=fun r hr=>by rw [testBit_CELL];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨CELL_FULL,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),beh_new hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨CELL_FULL,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [beh_testBit,GateOp.eval],hi i r⟩
  . refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [beh_testBit,GateOp.eval],hi i r⟩
  . refine ⟨CELL_FULL^^^beh W i,?_,beh_new hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:CELL_FULL^^^beh W i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:CELL_FULL^^^beh W i=CELL_FULL
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨beh W i&&&beh W j,?_,beh_new hl hN _ _ ?_⟩
    . by_cases hz0:beh W i&&&beh W j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:beh W i&&&beh W j=CELL_FULL
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,land_CELL (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,land_CELL (hi i)];exact hinv i
            . by_cases he:beh W i=beh W j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [beh_testBit,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨beh W i|||beh W j,?_,beh_new hl hN _ _ ?_⟩
    . by_cases hz0:beh W i|||beh W j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:beh W i|||beh W j=CELL_FULL
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,lor_CELL (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,lor_CELL (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:beh W i=beh W j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [beh_testBit,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨CELL_FULL^^^beh W i,?_,beh_new hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:CELL_FULL^^^beh W i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:CELL_FULL^^^beh W i=CELL_FULL
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def stepAll (gs:List Gate) (W:List (List Bool)):List (List Bool) :=
 gs.foldl (fun W g=>W.map (fun w=>step w g)) W
theorem stepAll_eq (gs:List Gate) :
  ∀ W,stepAll gs W=W.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro W;simp [stepAll]
 | cons g gs ih=>intro W;show stepAll gs (W.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem to_buildM (gs:List Gate) (hg:∀ g ∈ gs,okGateN g)
  (ht0:TARGET_FULL≠0) (ht1:TARGET_FULL≠CELL_FULL) :
  ∀ (L:ℕ) (W:List (List Bool)) (av:Finset ℕ),(∀ w ∈ W,w.length=L)->W.length=NM ->
   (∀ i,inAvailM CELL_FULL av (beh W i))->∀ o,beh (stepAll gs W) o=TARGET_FULL ->
   build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av:=by
 induction gs with
 | nil =>
  intro L W av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L W av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=gate_stepM hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ W.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(W.map (fun w=>step w g)).length=NM:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,inAvailM CELL_FULL av (beh (W.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [beh_old hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,inAvailM CELL_FULL (insert z av) (beh (W.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [beh_old hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,inAvailM CELL_FULL (insert z av) (beh (W.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [beh_old hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len:X_FULL.length=NM:=by decide +kernel
lemma hX_wlen:∀ w ∈ X_FULL,w.length=12:=by decide +kernel
lemma hTARGET_proper:TARGET_FULL≠0/\TARGET_FULL≠CELL_FULL/\TARGET_FULL&&&CELL_FULL=TARGET_FULL:=by decide +kernel
lemma hINP_cov:(List.range 12).all (fun i =>
  let x:=beh X_FULL i
  Nat.beq x 0||Nat.beq x CELL_FULL||(INP_ALL.map (fun u=>Nat.land u CELL_FULL)).contains x)=true:=by decide +kernel
lemma hGOAL_eq:enc (allCells.map (fun p=>(16409575399:ℕ).testBit (6*p.1.val+p.2.val)))=TARGET_FULL:=by decide +kernel
def swapGateWord (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem swapGateWord_bit (i j w k:Nat) :
  (swapGateWord i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [swapGateWord]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [swapGateWord,if_pos h] using h
   . simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [swapGateWord,if_pos h] using h.symm
   . simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold swapGateWord
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>swapGateWord i j (permGateWord xs w)
def permGateIndex:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs:List (Nat×Nat)) (w k:Nat) :
  (permGateWord xs w).testBit k=w.testBit (permGateIndex xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs:List (Nat×Nat)):Function.Injective (permGateWord xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(permGateIndex xs).surjective k
 simpa only [permGateWord_bit] using congrArg (fun z:Nat=>z.testBit j) eq
theorem permGateWord_and (xs:List (Nat×Nat)) (a b:Nat) :
  permGateWord xs (a&&&b)=permGateWord xs a&&&permGateWord xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [permGateWord_bit,Nat.testBit_land]
theorem permGateWord_or (xs:List (Nat×Nat)) (a b:Nat) :
  permGateWord xs (a|||b)=permGateWord xs a|||permGateWord xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [permGateWord_bit,Nat.testBit_lor]
theorem permGateWord_xor (xs:List (Nat×Nat)) (a b:Nat) :
  permGateWord xs (a^^^b)=permGateWord xs a^^^permGateWord xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [permGateWord_bit,Nat.testBit_xor]
theorem permGateWord_zero (xs:List (Nat×Nat)):permGateWord xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [permGateWord_bit]
theorem permGateWord_build (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  build (bopM m) (uopM m) g k s ->
  build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
   (permGateWord xs g) k (s.image (permGateWord xs)):=by
 let f:=permGateWord xs
 have fi:Function.Injective f:=permGateWord_inj xs
 have z0:f 0=0:=permGateWord_zero xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing s with
 | zero =>
  intro h
  exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
  . exact Or.inl (ih s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def avMA (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def SubRefuteFrom (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ build (bopM M) (uopM M) (TARGET_FULL&&&M) k (avMA M A)
def maskList:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::maskList xs (am/2) else maskList xs (am/2)
def inpA (am:ℕ):List ℕ:=maskList INP_ALL am
theorem subRefute_of_all {M k:ℕ} (h:SubRefuteFrom M INP_ALL k):SubRefute M k:=h
theorem avMA_mono {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):avMA M A ⊆ avMA M A':=by
 intro x hx
 simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem subRefuteFrom_mono' {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':SubRefuteFrom M A' k):SubRefuteFrom M A k :=
 fun hb=>h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':SubRefuteFrom M A' k):SubRefuteFrom M A k :=
 subRefuteFrom_mono' (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L:List ℕ):∀ (am a:ℕ),a ∈ maskList L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [maskList] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [maskList] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am:ℕ) {M k:ℕ} (h:SubRefute M k):SubRefuteFrom M (inpA am) k :=
 subRefuteFrom_mono' (fun a ha=>maskList_sub INP_ALL am a ha) h
def RootFree (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ avMA M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ livePor (bopM M) (uopM M) (TARGET_FULL&&&M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K:ℕ} {A:List ℕ} (h:RootFree M A K []) :
  SubRefuteFrom M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=exists_min_por hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
def reqIn (M:ℕ) (req:List ℕ) (l:List W):Bool :=
 req.all (fun r=>(l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List W :=
 let pairs:=mkPairs M target (List.range NM)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List W)
  (A:List ℕ):Bool :=
 let pairs:=mkPairs M target (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq target (Nat.land TARGET_FULL M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (packedGuard lanes.length) &&
 Nat.beq binit (packedBInit K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land TARGET_FULL p.1) 0&&!Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (checkW M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map W.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem prove_rootFree {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List W}
  {A req:List ℕ}
  (hchk:checkNodeA M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,SubRefuteFrom p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>reqIn M req l&&okRoot m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (sumC l),l⟩:St))).all
   (fun s=>!noptF M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  RootFree M A K req:=by
 unfold checkNodeA at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=mkPairs M target (List.range NM)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=valid_mkPairs M target (List.range NM)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ build (bopM p.1) (uopM p.1) (target&&&p.1) (p.2 - 1) (avMA p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=TARGET_FULL&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=13+K:=by
  intro p hp
  have hc:=hL_chk p hp
  exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map W.tt).Nodup:=by
  have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,WWF M pairs lanes w:=fun w hw =>
  checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map W.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
 have htr':=livePor_to_trace hpor'
 have hcard_l:l.length<=K+1:=by
  have:=liveTrace_card htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=packedBInit_props K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=sumC_props hwf_l (by omega)
 have hsub_bi:=laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:LaneInv (fun M'=>avMA M' A) lanes K (binit - sumC l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,avMA (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - sumC l)&&&guard=guard:=by
  rw [hguard]
  exact laneInv_guard (avM_fn:=fun M'=>avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=ncuts1_of_live hpairs hwf_l htr'
    rw [hl,ncuts_nil] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < NM,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < NM
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,testBit_CELL] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < NM,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < NM
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,testBit_CELL] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:okRoot m60 guard binit K l=true:=by
  unfold okRoot
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact ncuts1_of_live hpairs hwf_l htr'
    . simp only [Bool.not_true];exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:reqIn M req l=true:=by
  simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>reqIn M req l&&okRoot m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=noptF_complete (avM_fn:=fun M'=>avMA M' A) ht0 ht1 hpairs hL_props K 0
  (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (sumC l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem filter_reqIn_nil (M:ℕ) (p:List W->Bool) (L:List (List W)) :
  L.filter (fun l=>reqIn M [] l&&p l)=L.filter p:=by
 have h:(fun l=>reqIn M [] l&&p l)=p:=by
  funext l;simp [reqIn]
 rw [h]
theorem prove_submatA {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List W}
  {A:List ℕ}
  (hchk:checkNodeA M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,SubRefuteFrom p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (okRoot m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (sumC l),l⟩:St))).all
   (fun s=>!noptF M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  SubRefuteFrom M A K:=by
 refine subRefuteFrom_of_rootFree (prove_rootFree (req:=[]) hchk hL ?_)
 rw [filter_reqIn_nil];exact hRoots
def checkNodeS (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=mkPairs M target (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq target (Nat.land TARGET_FULL M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (packedGuard lanes.length) &&
 Nat.beq binit (packedBInit K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land TARGET_FULL p.1) 0&&!Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List W)
  (A:List ℕ) :
  checkNodeA M target ngoal m60 guard binit K lanes inpw A =
   (checkNodeS M target ngoal m60 guard binit K lanes &&
   decide (inpw.map W.tt).Nodup &&
   inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map W.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem dedupNat_mem:∀ (xs acc:List ℕ) (y:ℕ),y ∈ dedupNat xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [dedupNat]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [dedupNat,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [dedupNat,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem dedupNat_nodup:∀ (xs acc:List ℕ),acc.Nodup->(dedupNat xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [dedupNat];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [dedupNat,if_pos hc];exact ih acc h
  . rw [dedupNat,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem mkW_tt (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(mkW pairs lanes w).tt=w:=rfl
theorem map_tt_mkW (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (mkW pairs lanes)).map W.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,mkW_tt]
theorem mkInpwA_tt (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (mkInpwA M target lanes A).map W.tt =
   dedupNat ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 map_tt_mkW _ _ _
theorem checkW_mkW {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  checkW M pairs lanes (mkW pairs lanes y)=true:=by
 have e:checkW M pairs lanes (mkW pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (loOf pairs y) (loOf pairs y)&&Nat.beq (hiOf pairs y) (hiOf pairs y) &&
   Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
   Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
    (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
   Nat.beq (packFlatA y lanes) (packFlatA y lanes)&&Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
   Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
    (Nat.lor (packFlatA y lanes) (packFlatB y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem mem_mkInpwA {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:W}
  (hw:w ∈ mkInpwA M target lanes A) :
  ∃ x ∈ A,w=mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [mkInpwA,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(dedupNat_mem _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:checkNodeS M target ngoal m60 guard binit K lanes=true) :
  checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A=true:=by
 rw [checkNodeA_eqS,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [mkInpwA_tt];exact dedupNat_nodup _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=mem_mkInpwA hw
   exact checkW_mkW (by rw [land_eq,land_eq,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M))=true
   rw [mkInpwA_tt]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (dedupNat_mem _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=mem_mkInpwA hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem bc {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=ball_cons ha hl
theorem coverByRoots {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List W}
  {A req:List ℕ}
  (hchk:checkNodeA M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,SubRefuteFrom p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>reqIn M req l&&okRoot m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
  RootFree M A K req:=by
 unfold checkNodeA at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=mkPairs M target (List.range NM)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=valid_mkPairs M target (List.range NM)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ build (bopM p.1) (uopM p.1) (target&&&p.1) (p.2 - 1) (avMA p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=TARGET_FULL&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=13+K:=by
  intro p hp
  have hc:=hL_chk p hp
  exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map W.tt).Nodup:=by
  have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,WWF M pairs lanes w:=fun w hw =>
  checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map W.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
 have htr':=livePor_to_trace hpor'
 have hcard_l:l.length<=K+1:=by
  have:=liveTrace_card htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=packedBInit_props K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=sumC_props hwf_l (by omega)
 have hsub_bi:=laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:LaneInv (fun M'=>avMA M' A) lanes K (binit - sumC l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,avMA (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - sumC l)&&&guard=guard:=by
  rw [hguard]
  exact laneInv_guard (avM_fn:=fun M'=>avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=ncuts1_of_live hpairs hwf_l htr'
    rw [hl,ncuts_nil] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < NM,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < NM
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,testBit_CELL] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < NM,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < NM
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,testBit_CELL] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:okRoot m60 guard binit K l=true:=by
  unfold okRoot
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact ncuts1_of_live hpairs hwf_l htr'
    . simp only [Bool.not_true];exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:reqIn M req l=true:=by
  simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>reqIn M req l&&okRoot m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem boolAndL {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem boolAndR {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem boolAnd40 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=boolAndL (boolAndL h)
theorem boolAnd41 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=boolAndR (boolAndL h)
theorem boolAnd42 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=boolAndL (boolAndR h)
theorem boolAnd43 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=boolAndR (boolAndR h)
def avList (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
theorem mem_avList_iff_mem_avMA {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ avList M A<->x ∈ avMA M A:=by
 simp only [avList,avMA,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',land_eq]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem sublist_eq_of_map_sub {l inpw:List W}
  (hsub:l.Sublist inpw) (hnd:(inpw.map W.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map W.tt):l=inpw:=by
 have hle:inpw.length<=l.length:=by
  have hcard:(inpw.map W.tt).toFinset.card<=(l.map W.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
theorem projectionRoot {M D K k:ℕ} {A:List ℕ} {lanes:List (ℕ×ℕ)}
  (hsub:D&&&M=D)
  (h0:(TARGET_FULL&&&M)&&&D≠0)
  (h1:(TARGET_FULL&&&M)&&&D≠D)
  (hc:K<=k+((avMA M A).filter (fun w=>isFlatOn D w=true)).card)
  (hp:(D,k+1) ∈ lanes)
  (hl:∀ p ∈ lanes,SubRefuteFrom p.1 A (p.2 - 1)):RootFree M A K A:=by
 intro zs S hlen hs hreq hpor
 have heq:S=avMA M A:=Finset.Subset.antisymm hs (by
  intro w hw
  obtain ⟨⟨u,hu,rfl⟩,_⟩:=(show (∃ u ∈ A,u&&&M=w)/\w≠0/\w≠M by
   simpa only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] using hw)
  exact hreq u hu)
 subst S
 have hav:∀ w ∈ avMA M A,inAvailM D (avMA D A) (w&&&D):=by
  intro w hw
  obtain ⟨⟨a,ha,rfl⟩,_⟩:=(show (∃ a ∈ A,a&&&M=w)/\w≠0/\w≠M by
   simpa only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] using hw)
  rw [Nat.and_assoc,Nat.and_comm M D,hsub]
  by_cases hz:a&&&D=0
  . exact Or.inl hz
  by_cases ho:a&&&D=D
  . exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
   (List.mem_map.mpr ⟨a,ha,rfl⟩),hz,ho⟩))
 obtain ⟨m,hc',hb⟩:=liveTrace_proj_submat hsub h0 h1 zs (avMA M A) (avMA D A) (livePor_to_trace hpor) hav
 rw [Nat.and_assoc,Nat.and_comm M D,hsub] at hb
 have href:SubRefuteFrom D A k:=by simpa using hl (D,k+1) hp
 exact href (build_mono hb (by omega))
theorem prove_rootFreeExact {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {input:List W}
  (hchkA:checkNodeA M target ngoal m60 guard binit K lanes input A=true)
  (hL:∀ p ∈ lanes,SubRefuteFrom p.1 A (p.2 - 1))
  (hOne:(let inpw:=input
       if okRoot m60 guard binit K inpw then
        !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
       else true)=true) :
  RootFree M A K A:=by
 apply prove_rootFree hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((input).map W.tt).Nodup:=by
  unfold checkNodeA at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ input,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold checkNodeA at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map W.tt:=by
  simp only [reqIn,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ input,w.tt ∈ l.map W.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=input:=sublist_eq_of_map_sub hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem noptF_step1 (cell target ngoal m60 guard k:ℕ) (st0:St)
  (h1:!isGoalW target st0.ws=true)
  (h2:(kidsL cell m60 guard (k+2) st0).all
   (fun s=>!noptF cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  !noptF cell target ngoal m60 guard (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=expand_refute cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
theorem prove_rootFreeExactStep1 {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {input:List W}
  (hchk:checkNodeA M target ngoal m60 guard binit (k+3) lanes input A=true)
  (hL:∀ p ∈ lanes,SubRefuteFrom p.1 A (p.2 - 1))
  (h1:!isGoalW target (input)=true)
  (h2:(kidsL M m60 guard (k+2) ⟨0,Nat.sub binit (sumC (input)),input⟩).all
   (fun s=>!noptF M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  RootFree M A (k+3) A:=by
 apply prove_rootFreeExact hchk hL
 dsimp only
 split_ifs
 . exact noptF_step1 M target ngoal m60 guard k _ h1 h2
 . rfl
def wZ43:W:=⟨43,16777215,72340172838076673,16711422,72340172854722302,0x1000040000000000,0,0x1000040000000000⟩
def wZ44:W:=⟨11272192,4278190080,0xe0e0e0e0e0e0e0e,4043309056,0xe0e0e0ef10e0e0e,0x40000001000000,0,0x40000001000000⟩
def wZ45:W:=⟨721420288,0xff00000000,0x7070707070707070,614180323328,0x7070708f70707070,0x40000000040000000,0,0x40000000040000000⟩
def wZ46:W:=⟨46170898432,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,281474976972800,0,281474976972800⟩
def wZ47:W:=⟨1090781185,0xff00ff0000ff,0x1010101010101010,0xef00ef0000ef,0x1010ef10ef1010ef,0x40000000000000001,0,0x40000000000000001⟩
def wZ48:W:=⟨2181562370,0xff00ff0000ff00,0x202020202020202,0xfd00fd0000fd00,0x2fd02fd0202fd02,0x40000000000040,0,0x40000000000040⟩
def wZ49:W:=⟨8726249480,0xff00000000000000,0x2525252525252525,0xda00000000000000,0xda25252525252525,0x1000001000000000,0,0x1000001000000000⟩
def wZ50:W:=⟨34904997920,16711680,0xc8c8c8c8c8c8c8c8,3604480,0xc8c8c8c8c837c8c8,281474976714752,0,281474976714752⟩
def wZ75:W:=⟨59,8589934591,0x300600c0180300600c01803,8577345532,0x300600c01803007ff3fe7fc,16777216,0,16777216⟩
def wZ76:W:=⟨15466496,0xffe00000000,0x3c0780f01e03c0780f01e03c,0xf8600000000,0x3c0780f01e03cf860f01e03c,1073741824,0,1073741824⟩
def wZ77:W:=⟨989855744,0x3fffff00000000000,0x1c0380700e01c0380700e01c0,0x31fe3f00000000000,0x1c03807031fe3f380700e01c0,0,0,0⟩
def wZ78:W:=⟨63350767616,0x7fffffffc0000000000000000,0x600c0180300600c0180300600,0x1ff3fe7fc0000000000000000,0x1ff3fe7ff00600c0180300600,262144,0,262144⟩
def wZ79:W:=⟨1090781185,0x1ffc00000ffe000007ff,0x400801002004008010020040,0x1efc00000f7e000007bf,0x40081efc20040f7e100207bf,4097,0,4097⟩
def wZ80:W:=⟨2181562370,0xffe000007ff000003ff800,0x40080100200400801002004,0xff6000007fb000003fd800,0x4ff6010027fb008013fd804,1090523136,0,1090523136⟩
def wZ81:W:=⟨17452498960,0x3ff80000000000000,0x2124248490921242484909212,0x2f680000000000000,0x21242484af6a1242484909212,64,0,64⟩
def wZ82:W:=⟨34904997920,8585740288,0x520a4148290520a4148290520,3082813440,0x520a4148290520a40b7e90520,1090781184,0,1090781184⟩
def wZ190:W:=⟨15466496,0xffe00000000,0x3c0780f01e03c0780f01e03c,0xf8600000000,0x3c0780f01e03cf860f01e03c,0x1000000041041000000000,0,0x1000000041041000000000⟩
def wZ191:W:=⟨989855744,0x3fffff00000000000,0x1c0380700e01c0380700e01c0,0x31fe3f00000000000,0x1c03807031fe3f380700e01c0,0x40000000000040000000,0,0x40000000000040000000⟩
def wZ192:W:=⟨63350767616,0x7fffffffc0000000000000000,0x600c0180300600c0180300600,0x1ff3fe7fc0000000000000000,0x1ff3fe7ff00600c0180300600,0x1040001041000000000000000,0,0x1040001041000000000000000⟩
def wZ193:W:=⟨1090781185,0x1ffc00000ffe000007ff,0x400801002004008010020040,0x1efc00000f7e000007bf,0x40081efc20040f7e100207bf,0x40001040000000000040,0,0x40001040000000000040⟩
def wZ194:W:=⟨2181562370,0xffe000007ff000003ff800,0x40080100200400801002004,0xff6000007fb000003fd800,0x4ff6010027fb008013fd804,0x1001001000000000000000001,0,0x1001001000000000000000001⟩
def wZ195:W:=⟨8726249480,0x7ff0000000000000000000000,0x891122244488911222444889,0x7760000000000000000000000,0x7761122244488911222444889,0x1000000040000001000001000,0,0x1000000040000001000001000⟩
def wZ196:W:=⟨17452498960,0x3ff80000000000000,0x2124248490921242484909212,0x2f680000000000000,0x21242484af6a1242484909212,281476050714624,0,281476050714624⟩
def wZ197:W:=⟨34904997920,8585740288,0x520a4148290520a4148290520,3082813440,0x520a4148290520a40b7e90520,0x40000000000040001000000,0,0x40000000000040001000000⟩
theorem wireListValid {M target ngoal m60 guard binit K:ℕ}
  {lanes:List (ℕ×ℕ)} {A:List ℕ} {ws:List W}
  (s:checkNodeS M target ngoal m60 guard binit K lanes=true)
  (e:ws=mkInpwA M target lanes A) :
  checkNodeA M target ngoal m60 guard binit K lanes ws A=true:=by
 rw [e]
 exact checkNodeA_mk s
def transportFits (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (permGateWord xs M) M' &&
 Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
 ((avList M A).map (permGateWord xs)).all (fun x=>(avList M' A').contains x)
theorem mapBound (xs:List (ℕ×ℕ)) {M M' k k':ℕ} {A A':List ℕ}
  (chk:transportFits xs M M' A A'=true)
  (hk:k<=k') (known:SubRefuteFrom M' A' k'):SubRefuteFrom M A k:=by
 unfold transportFits at chk
 simp only [Bool.and_eq_true,Nat.beq_eq,land_eq,List.all_eq_true,List.contains_iff_mem] at chk
 obtain ⟨⟨hm,ht⟩,hs⟩:=chk
 intro hb
 have hp:=permGateWord_build xs M (TARGET_FULL&&&M) k (avMA M A) hb
 rw [hm,ht] at hp
 apply known
 apply build_mono (build_subset hp ?_) hk
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact mem_avList_iff_mem_avMA.mp (hs _ (List.mem_map.mpr ⟨x,mem_avList_iff_mem_avMA.mpr hx,rfl⟩))
def readPair (fallback:Nat->Nat×Nat) (w:Nat):List (Nat×(Nat×Nat))->Nat×Nat
 | []=>fallback w
 | p::ps=>if p.1=w then p.2 else readPair fallback w ps
theorem readPair_eq {fallback:Nat->Nat×Nat} {ps:List (Nat×(Nat×Nat))}
  (h:ps.all (fun p=>decide (p.2=fallback p.1))=true) (w:Nat) :
  readPair fallback w ps=fallback w:=by
 induction ps with
 | nil=>rfl
 | cons p ps ih =>
  have hh:=List.all_eq_true.mp h
  have h₁:=of_decide_eq_true (hh p (List.mem_cons_self ..))
  have h₂:=List.all_eq_true.mpr (fun q hq=>hh q (List.mem_cons_of_mem _ hq))
  change (if p.1=w then p.2 else readPair fallback w ps)=fallback w
  split
  next eq=>exact h₁.trans (congrArg fallback eq)
  next=>exact ih h₂
def pairFields (M target w:Nat):Nat×Nat :=
 let ps:=mkPairs M target (List.range NM)
 (loOf ps w,hiOf ps w)
structure WordPairs (M target:Nat) where
 entries:List (Nat×(Nat×Nat))
 correct:entries.all (fun p=>decide (p.2=pairFields M target p.1))=true
def WordPairs.values {M target:Nat} (p:WordPairs M target) (w:Nat):Nat×Nat :=
 readPair (pairFields M target) w p.entries
theorem WordPairs.agrees {M target:Nat} (p:WordPairs M target) (w:Nat) :
  p.values w=pairFields M target w:=readPair_eq p.correct w
def packFromPair (values:Nat->Nat×Nat) (lanes:List (Nat×Nat)) (w:Nat):W :=
 let p:=values w
 let d:=p.1^^^p.2
 let a:=packFlatA w lanes
 let b:=packFlatB w lanes
 ⟨w,p.1,p.2,p.1&&&d,d,a,b,a|||b⟩
def cachedBank (M:Nat) (A:List Nat) (L:List (Nat×Nat)) (values:Nat->Nat×Nat):List W :=
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (dedupNat raw []).map (packFromPair values L)
theorem cachedBank_eq {M target:Nat} {A:List Nat} {L:List (Nat×Nat)}
  {f:Nat->Nat×Nat} (hf:∀ w,f w=pairFields M target w) :
  cachedBank M A L f=mkInpwA M target L A:=by
 have e:f=pairFields M target:=funext hf
 subst f
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab1863680:WordPairs 1863680 1323008:=⟨[(28672,(0xf,0x55)),(266240,(0x33,0x0)),(532480,(0xc,0xaa)),(1064960,(0xc0,0x55)),(1835008,(0xf0,0xaa))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab3727374:WordPairs 3727374 1056774:=⟨[(14,(0x3ff,0x8421)),(57344,(0x7c00,0x318c6)),(532482,(0x7c1f,0x42108)),(1064964,(0xf83e0,0x10842)),(2129928,(0x0,0xad6b5)),(3670016,(0xf8000,0xc6318))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab10117120:WordPairs 10117120 1187840:=⟨[(155648,(0x3f,0x49)),(532480,(0x7,0x92)),(1064960,(0x1c0,0x49)),(8519680,(0x38,0x124)),(9961472,(0x1c0,0x1b6))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab10117158:WordPairs 10117158 1187878:=⟨[(38,(0x1ff,0x0)),(155648,(0x7e00,0x9249)),(532482,(0xe07,0x12492)),(1064964,(0x38038,0x9249)),(8519712,(0x71c0,0x24924)),(9961472,(0x38000,0x36db6))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab187433675:WordPairs 187433675 33817283:=⟨[(11,(0x3ff,0x42108421)),(704,(0x1fffc00,0x0)),(2883584,(0x3e000000,0x18c6318c6)),(17039425,(0x3e007c1f,0x210842108)),(34078850,(0x7c00f83e0,0x84210842)),(136315400,(0x1f00000,0x56b5ad6b5)),(184549376,(0x7c0000000,0x6318c6318))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab318768339:WordPairs 318768339 301991107:=⟨[(19,(0xf,0x1555)),(1216,(0x3f0,0x0)),(16777281,(0x33,0x2aaa)),(33554562,(0xccc,0x0)),(268436496,(0x3300,0x1555)),(318767104,(0x3c00,0x2aaa))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab323747859:WordPairs 323747859 302252035:=⟨[(19,(0xff,0x11111)),(4980736,(0xf00,0x66666)),(17039361,(0xf0f,0x88888)),(34078722,(0xf0f0,0x22222)),(272629776,(0xf0000,0x55555)),(318767104,(0xff000,0x88888))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab352407573:WordPairs 352407573 268439557:=⟨[(21,(0x3ff,0x8421)),(86016,(0x7c00,0x318c6)),(16781313,(0x7c1f,0x42108)),(67125252,(0x3e0,0x94a52)),(268501008,(0xf8000,0x294a5)),(352321536,(0xf8000,0xc6318))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab369188886:WordPairs 369188886 301998086:=⟨[(22,(0xff,0x11111)),(90112,(0xf00,0x66666)),(33562626,(0xff0f,0x0)),(67125252,(0xf0,0xaaaaa)),(268501008,(0xf0000,0x55555)),(369098752,(0xff000,0x88888))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab385970199:WordPairs 385970199 302002183:=⟨[(23,(0x7fff,0x42108421)),(94208,(0x1ff8000,0x18c6318c6)),(16781313,(0xf801f,0x210842108)),(33562626,(0x3ff003e0,0x0)),(67125252,(0x7c00,0x4a5294a52)),(268501008,(0x7c0000000,0x14a5294a5)),(385875968,(0x7fe000000,0x6318c6318))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab391905303:WordPairs 391905303 303300615:=⟨[(23,(0x7fff,0x42108421)),(6029312,(0x1ff8000,0x18c6318c6)),(17039361,(0xf801f,0x210842108)),(34078722,(0x3e0003e0,0x84210842)),(68157444,(0x1f07c00,0x421084210)),(272629776,(0x7c0000000,0x14a5294a5)),(385875968,(0x7fe000000,0x6318c6318))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab391999488:WordPairs 391999488 303312896:=⟨[(94208,(0xfff,0xc30c30c3)),(6029312,(0xfff000,0x30c30c30c)),(17043456,(0x3f03f,0x410410410)),(34086912,(0x3f000fc0,0x104104104)),(68173824,(0xfc0000,0x861861861)),(272695296,(0xfc0000000,0x28a28a28a)),(385875968,(0xfff000000,0xc30c30c30))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab391999511:WordPairs 391999511 303312903:=⟨[(23,(0x1fffff,0x102040810204081)),(94208,(0x7ffe00000,0x60c183060c18306)),(6029312,(0x1fff800000000,0x183060c183060c18)),(17043457,(0x3f80fe0007f,0x2040810204081020)),(34086914,(0xfe0007f0003f80,0x810204081020408)),(68173828,(0x1fc00001fc000,0x42850a142850a142)),(272695312,(0x7f00000000000000,0x152a54a952a54a95)),(385875968,(0x7ffe000000000000,0x60c183060c183060))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab460062747:WordPairs 460062747 302252035:=⟨[(27,(0x3fff,0x3060c183)),(7077888,(0x1fc000,0x1c3870e1c)),(17039361,(0x1fc07f,0x204081020)),(34078722,(0xfe03f80,0x40810204)),(136314888,(0x0,0x4993264c9)),(272629776,(0x7f0000000,0x122448912)),(452984832,(0x7ffe00000,0x60c183060))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab460064475:WordPairs 460064475 302253763:=⟨[(27,(0x3fff,0x3060c183060c183)),(1728,(0x3ffffffc000,0x0)),(7077888,(0x1fc0000000000,0x1c3870e1c3870e1c)),(17039425,(0x1fc00001fc07f,0x2040810204081020)),(34078850,(0xfe00000fe03f80,0x408102040810204)),(136315400,(0x7f0000000,0x4993264c993264c9)),(272630800,(0x7f0003f800000000,0x1224489122448912)),(452984832,(0x7ffe000000000000,0x60c183060c183060))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab469878556:WordPairs 469878556 268437252:=⟨[(28,(0x7f,0x3060c183)),(1792,(0xfffff80,0x0)),(114688,(0x0,0x1c3870e1c)),(67125508,(0x3fff,0x244891224)),(134251016,(0x1fc000,0x4993264c9)),(268502032,(0x7ffe00000,0x122448912)),(469762048,(0x7f0000000,0x60c183060))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab486658077:WordPairs 486658077 268439557:=⟨[(29,(0xffff,0x3030303)),(118784,(0xff0000,0x1c1c1c1c)),(16781313,(0xff00ff,0x20202020)),(67125252,(0xff00,0x44444444)),(134250504,(0x0,0x89898989)),(268501008,(0xff000000,0x12121212)),(486539264,(0xff000000,0xe0e0e0e0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab732692523:WordPairs 732692523 33816611:=⟨[(43,(0x1fffff,0x10204081)),(11272192,(0xfe00000,0xe1c3870e)),(17039361,(0xfe0007f,0x102040810)),(34078722,(0x7f0003f80,0x20408102)),(136314888,(0x0,0x254a952a5)),(545259552,(0x1fc000,0x489122448)),(721420288,(0x7f0000000,0x70e1c3870))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab749914924:WordPairs 749914924 1182500:=⟨[(44,(0xffff,0x1010101010101)),(2816,(0xffffff0000,0x0)),(180224,(0xff0000000000,0x6060606060606)),(11534336,(0xff000000000000,0x18181818181818)),(68174084,(0xff000000ff00ff,0x22222222222222)),(136348168,(0xff000000,0x4d4d4d4d4d4d4d)),(545392672,(0xffff0000ff00,0x90909090909090)),(738197504,(0x0,0xe0e0e0e0e0e0e0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab851968050:WordPairs 851968050 301989922:=⟨[(50,(0x3ff,0x8421)),(13107200,(0x0,0x739ce)),(34078722,(0x7c1f,0x10842)),(272629776,(0xf8000,0x294a5)),(545259552,(0x3e0,0xc6318)),(838860800,(0xffc00,0x84210))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab869007411:WordPairs 869007411 302252067:=⟨[(51,(0x3ffff,0x41041041)),(13369344,(0xfc0000,0x38e38e38e)),(17039361,(0xfc003f,0x410410410)),(34078722,(0x3f000fc0,0x82082082)),(272629776,(0xfc0000000,0x145145145)),(545259552,(0x3f000,0xa28a28a28)),(855638016,(0xfff000000,0xc30c30c30))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab886259764:WordPairs 886259764 269615140:=⟨[(52,(0x3fff,0x10204081)),(212992,(0x1fc000,0x60c18306)),(13631488,(0xfe00000,0x183060c18)),(68173828,(0xfe0007f,0x224489122)),(272695312,(0x7f0000000,0xd1a3468d)),(545390624,(0x1fff80,0x50a142850)),(872415232,(0x7f0000000,0x60c183060))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab886263040:WordPairs 886263040 269618432:=⟨[(3328,(0x3ffff,0x0)),(212992,(0xfc0000,0xc30c30c3)),(13631488,(0x3f000000,0x30c30c30c)),(68174080,(0x3f00003f,0x451451451)),(272696320,(0xfc0000fc0,0x186186186)),(545392640,(0xfff000,0xa28a28a28)),(872415232,(0xfc0000000,0xc30c30c30))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab903303168:WordPairs 903303168 269881344:=⟨[(217088,(0x3fff,0x3060c183)),(13893632,(0xfffc000,0xc183060c)),(17043456,(0x1fc07f,0x102040810)),(68173824,(0xfe00000,0x2142850a1)),(272695296,(0x7f0000000,0x60c18306)),(545390592,(0x3f80,0x489122448)),(889192448,(0x7f0000000,0x70e1c3870))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab920346624:WordPairs 920346624 303177728:=⟨[(221184,(0x3fff,0x3060c183)),(14155776,(0x1fc000,0x1c3870e1c)),(34086912,(0xfe0007f,0x40810204)),(68173824,(0x1fc000,0x2142850a1)),(272695296,(0x7f0000000,0xa142850a)),(545390592,(0x3f80,0x50a142850)),(905969664,(0x7ffe00000,0x60c183060))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab937390080:WordPairs 937390080 303443968:=⟨[(225280,(0xffffff,0x3030303030303)),(14417920,(0xffff000000,0x1c1c1c1c1c1c1c)),(17043456,(0xff0000ff,0x20202020202020)),(34086912,(0xff000000ff00,0x4040404040404)),(68173824,(0xff00000000,0x41414141414141)),(272695296,(0xff000000000000,0xa0a0a0a0a0a0a)),(545390592,(0xff0000,0x90909090909090)),(922746880,(0xffff0000000000,0xe0e0e0e0e0e0e0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab988282938:WordPairs 988282938 301989922:=⟨[(58,(0xffff,0x3030303)),(15204352,(0x0,0x3c3c3c3c)),(34078722,(0xff00ff,0x4040404)),(136314888,(0x0,0x49494949)),(272629776,(0xff000000,0x12121212)),(545259552,(0xff00,0xa0a0a0a0)),(973078528,(0xffff0000,0xc0c0c0c0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab1022607360:WordPairs 1022607360 269615104:=⟨[(245760,(0x1ff,0x1c0e07)),(15728640,(0x3fe00,0xe07038)),(68173824,(0x3fe00,0x1048241)),(136347648,(0x0,0x229148a)),(272695296,(0x7fc0000,0x502814)),(545390592,(0x1ff,0x4824120)),(1006632960,(0x7fc0000,0x70381c0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab29451091995:WordPairs 29451091995 12113412099:=⟨[(27,(0xffff,0x303030303030303)),(7077888,(0xff0000,0x1c1c1c1c1c1c1c1c)),(452984832,(0xffff000000,0x6060606060606060)),(1090781185,(0xff0000ff00ff,0x2020202020202020)),(2181562370,(0xff0000ff00ff00,0x404040404040404)),(8726249480,(0xff00000000000000,0x4949494949494949)),(17452498960,(0xff00000000,0x9292929292929292)),(28991029248,(0xffffff0000000000,0x8080808080808080))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab38177341475:WordPairs 38177341475 3255042083:=⟨[(35,(0x7fff,0x0)),(9175040,(0xf8000,0xc6318c63)),(587202560,(0x1f00000,0x318c6318c)),(1090781185,(0x3e0f801f,0x108421084)),(2181562370,(0x7c1f003e0,0x42108421)),(34904997920,(0x7c00,0x6b5ad6b5a)),(37580963840,(0x7fe000000,0x421084210))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab39738298368:WordPairs 39738298368 5370155008:=⟨[(151552,(0x3f,0x9249)),(9699328,(0xfc0,0x12492)),(1074008064,(0x71c7,0x0)),(4296032256,(0x38e00,0x9249)),(34368258048,(0x38,0x36db6)),(39728447488,(0x3f000,0x24924))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab40812306432:WordPairs 40812306432 6443638784:=⟨[(155648,(0xff,0x11111)),(9961472,(0xf00,0x66666)),(2148016128,(0xf00f,0x22222)),(4296032256,(0xf0f00,0x11111)),(34368258048,(0xf0,0xccccc)),(40802189312,(0xff000,0x88888))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab41449840678:WordPairs 41449840678 6477193254:=⟨[(38,(0x3ffff,0x0)),(155648,(0x3ffc0000,0x1041041041041)),(9961472,(0xfc0000000,0x6186186186186)),(637534208,(0x3f000000000,0x18618618618618)),(2181570562,(0xfff000fc003f,0x2082082082082)),(4363141124,(0x3f000fc0000fc0,0x9249249249249)),(34905128992,(0x3f03f000,0x34d34d34d34d34)),(40802189312,(0x3ffc0000000000,0x20820820820820))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab41886314496:WordPairs 41886314496 7517646848:=⟨[(159744,(0xfff,0x11111111)),(10223616,(0xff000,0x66666666)),(1074008064,(0xf0f00f,0x0)),(2148016128,(0xf0000f0,0x22222222)),(4296032256,(0xf00f0000,0x11111111)),(34368258048,(0xf00,0xcccccccc)),(41875931136,(0xfff00000,0x88888888))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab46182170667:WordPairs 46182170667 11811422243:=⟨[(43,(0x7fff,0x42108421)),(11272192,(0xf8000,0x39ce739ce)),(1074003969,(0x1ff801f,0x0)),(2148007938,(0x3e0003e0,0x84210842)),(8592031752,(0x7c0000000,0x14a5294a5)),(34368127008,(0x7c00,0x6318c6318)),(46170898432,(0x7fff00000,0x421084210))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab46903590955:WordPairs 46903590955 11844976675:=⟨[(43,(0xffffff,0x101010101010101)),(11272192,(0xff000000,0xe0e0e0e0e0e0e0e)),(721420288,(0xff00000000,0x7070707070707070)),(1090781185,(0xff00ff0000ff,0x1010101010101010)),(2181562370,(0xff00ff0000ff00,0x202020202020202)),(8726249480,(0xff00000000000000,0x2525252525252525)),(34904997920,(0xff0000,0xc8c8c8c8c8c8c8c8)),(46170898432,(0xffffff0000000000,0x8080808080808080))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab47256354816:WordPairs 47256354816 12886081536:=⟨[(180224,(0x1f,0x18c63)),(11534336,(0x3e0,0x6318c)),(4296032256,(0x7fe0,0x8421)),(8592064512,(0xf8000,0x318c6)),(34368258048,(0x1f,0xc6318)),(47244640256,(0xffc00,0x84210))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab48318566445:WordPairs 48318566445 13958778917:=⟨[(45,(0xfff,0x11111111)),(184320,(0xff000,0x66666666)),(1073745921,(0xf0f00f,0x0)),(4294983684,(0xf0000f0,0x22222222)),(8589967368,(0xf0000000,0x55555555)),(34359869472,(0xf0f00,0x88888888)),(48318382080,(0xfff00000,0x88888888))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab55629840435:WordPairs 55629840435 3523477539:=⟨[(51,(0xffffff,0x101010101010101)),(13369344,(0xff000000,0xe0e0e0e0e0e0e0e)),(855638016,(0xffff00000000,0x3030303030303030)),(1090781185,(0xff0000ff0000ff,0x1010101010101010)),(2181562370,(0xff0000ff0000ff00,0x202020202020202)),(17452498960,(0xff0000000000,0x4545454545454545)),(34904997920,(0xff0000,0xa8a8a8a8a8a8a8a8)),(54760833024,(0xffff000000000000,0xc0c0c0c0c0c0c0c0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab58902405120:WordPairs 58902405120 6745628672:=⟨[(221184,(0x3ffff,0xc06030180c0603)),(14155776,(0x7fc0000,0x70381c0e070381c)),(905969664,(0x1ffff8000000,0x180c06030180c060)),(2181570560,(0x3fe00ff80001ff,0x100804020100804)),(4363141120,(0x7fc0000007fc0000,0x844221108844221)),(17452564480,(0x1ff000000000,0x229148a45229148a)),(34905128960,(0x3fe00,0x542a150a8542a150)),(57982058496,(0x7fffe00000000000,0x6030180c06030180))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab61069066296:WordPairs 61069066296 8858370080:=⟨[(56,(0x3f,0x30c3)),(939524096,(0xfc0,0xc30c)),(8724152328,(0x3f000,0x5145)),(17448304656,(0xfc0,0x12492)),(34896609312,(0x3f,0x28a28)),(60129542144,(0x3f000,0x30c30))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab61069299256:WordPairs 61069299256 8858504736:=⟨[(56,(0xff,0x3030303030303)),(3584,(0xffffff00,0x0)),(229376,(0xff00000000,0xc0c0c0c0c0c0c)),(939524096,(0xff0000000000,0x30303030303030)),(8724185608,(0xff00000000ff00,0x15151515151515)),(17448371216,(0xff0000ff0000,0x4a4a4a4a4a4a4a)),(34896742432,(0xffff0000ff,0xa0a0a0a0a0a0a0)),(60129542144,(0xff000000000000,0xc0c0c0c0c0c0c0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab61083746360:WordPairs 61083746360 8858370080:=⟨[(56,(0x1ff,0xc0603)),(14680064,(0x0,0x70381c)),(939524096,(0x3fe00,0x180c060)),(8726249480,(0x7fc0000,0x944a25)),(17452498960,(0x3fe00,0x229148a)),(34904997920,(0x1ff,0x542a150)),(60129542144,(0x7fc0000,0x6030180))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab61083749944:WordPairs 61083749944 8858373664:=⟨[(56,(0x1ff,0x6030180c0603)),(3584,(0xffffffe00,0x0)),(14680064,(0x0,0x381c0e070381c)),(939524096,(0x1ff000000000,0xc06030180c060)),(8726249992,(0x3fe0000003fe00,0x4a25128944a25)),(17452499984,(0x1ff007fc0000,0x1148a45229148a)),(34904999968,(0xff80001ff,0x2a150a8542a150)),(60129542144,(0x3fe00000000000,0x30180c06030180))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab62174527545:WordPairs 62174527545 9932374049:=⟨[(57,(0xfffff,0xc0300c0300c03)),(14942208,(0x3ff00000,0x701c0701c0701c)),(956301312,(0xffc0000000,0x380e0380e0380e0)),(1090781185,(0x3ff003ff003ff,0x80200802008020)),(8726249480,(0xffc000000000000,0x114451144511445)),(17452498960,(0xffc0000000,0x4290a4290a4290a)),(34904997920,(0xffc00,0xa4290a4290a4290)),(61203283968,(0xfffff0000000000,0xc0300c0300c0300))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab63250104378:WordPairs 63250104378 11039408162:=⟨[(58,(0xfff,0xc30c30c3)),(973078528,(0xfff000,0x30c30c30c)),(2181038082,(0x3f03f03f,0x0)),(8724152328,(0xfc0000000,0x145145145)),(17448304656,(0xfc0000,0x492492492)),(34896609312,(0xfc0,0xa28a28a28)),(62277025792,(0xfff000000,0xc30c30c30))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab63265308730:WordPairs 63265308730 11039408162:=⟨[(58,(0xfffff,0xc0300c0300c03)),(15204352,(0x0,0xf03c0f03c0f03c)),(973078528,(0xfffff00000,0x300c0300c0300c0)),(2181562370,(0x3ff003ff003ff,0x10040100401004)),(8726249480,(0xffc000000000000,0x124491244912449)),(17452498960,(0xffc0000000,0x449124491244912)),(34904997920,(0xffc00,0xa82a0a82a0a82a0)),(62277025792,(0xfffff0000000000,0xc0300c0300c0300))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab64356089915:WordPairs 64356089915 12113412131:=⟨[(59,(0x1ffffffff,0x300600c0180300600c01803)),(15466496,(0xffe00000000,0x3c0780f01e03c0780f01e03c)),(989855744,(0x3fffff00000000000,0x1c0380700e01c0380700e01c0)),(1090781185,(0x1ffc00000ffe000007ff,0x400801002004008010020040)),(2181562370,(0xffe000007ff000003ff800,0x40080100200400801002004)),(8726249480,(0x7ff0000000000000000000000,0x891122244488911222444889)),(17452498960,(0x3ff80000000000000,0x2124248490921242484909212)),(34904997920,(0x1ffc00000,0x520a4148290520a4148290520)),(63350767616,(0x7fffffffc0000000000000000,0x600c0180300600c0180300600))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab65431388160:WordPairs 65431388160 13153468416:=⟨[(245760,(0xff,0x7070707)),(1006632960,(0xff00,0x38383838)),(4362092544,(0xff0000,0x9090909)),(8724185088,(0xff000000,0x12121212)),(17448370176,(0xff00,0x44444444)),(34896740352,(0xff,0xa0a0a0a0)),(64424509440,(0xffff0000,0xc0c0c0c0))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab65431388220:WordPairs 65431388220 13153468452:=⟨[(60,(0xfffff,0xc0300c0300c03)),(245760,(0x3ff00000,0x701c0701c0701c)),(1006632960,(0xffc0000000,0x380e0380e0380e0)),(4362092548,(0x3ff00000003ff,0x90240902409024)),(8724185096,(0xffc000000000000,0x124491244912449)),(17448370192,(0xffc0000000,0x449124491244912)),(34896740384,(0x3ffffc00,0xa0280a0280a0280)),(64424509440,(0xfffff0000000000,0xc0300c0300c0300))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab67612434494:WordPairs 67612434494 15334514726:=⟨[(62,(0x3fffffff,0xc0300c0300c0300c0300c03)),(253952,(0x3ffffc0000000,0x701c0701c0701c0701c0701c)),(1040187392,(0x3ffffc000000000000,0x380e0380e0380e0380e0380e0)),(2181046274,(0xffc00ffc00ffc00003ff,0x0)),(4362092548,(0x3ff000000000000000ffc00,0x902409024090240902409024)),(8724185096,(0xffc0000000000000000000000,0x1244912449124491244912449)),(17448370192,(0x3ff000000000000000,0x4491244912449124491244912)),(34896740384,(0x3ff003ff00000,0xa0280a0280a0280a0280a0280)),(66571993088,(0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300))],by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tab68719476735:WordPairs 68719476735 16409575399:=⟨[(63,(0xfffffffffffffff,0x30006000c00180030006000c00180030006000c00180030006000c00180030006000c0018003)),(4032,(0x3ffffffffffffffffffffff000000000000000,0x0)),(258048,(0x7ffffffffffc0000000000000000000000000000000000000,0x1c0038007000e001c0038007000e001c0038007000e001c0038007000e001c0038007000e001c)),(16515072,(0x1fffffff8000000000000000000000000000000000000000000000000,0x1e003c007800f001e003c007800f001e003c007800f001e003c007800f001e003c007800f001e0)),(1056964608,(0x7ffffffe00000000000000000000000000000000000000000000000000000000,0x1e003c007800f001e003c007800f001e003c007800f001e003c007800f001e003c007800f001e00)),(1090785345,(0x3fff800000000003fff80000001fffc0000000000000000007fff000000000007fff,0x200040008001000200040008001000200040008001000200040008001000200040008001000200)),(2181570690,(0x1fffc0000000fffe00000000000fffe0000000000000000003fff800000000003fff8000,0x20004000800100020004000800100020004000800100020004000800100020004000800100020)),(4363141380,(0xfffe000000000000001fffc00000000000000000000000001fffc00000000001fffc0000000,0x404080810102020404080810102020404080810102020404080810102020404080810102020404)),(8726282760,(0x7fff000000000000000000000000000000000000000000000fffe00000000000000000000000000,0x849109221244248849109221244248849109221244248849109221244248849109221244248849)),(17452565520,(0x7fff000000000000000000000000007fff000000000000000000000000000000,0x2092412482490492092412482490492092412482490492092412482490492092412482490492092)),(34905131040,(0x7fff00000003fff8000000000000000000fffe00000000000,0x5100a20144028805100a20144028805100a20144028805100a20144028805100a20144028805100)),(67645734912,(0x7ffffffffffffff8000000000000000000000000000000000000000000000000000000000000000,0x6000c00180030006000c00180030006000c00180030006000c00180030006000c00180030006000))],by decide +kernel⟩
abbrev packedValue0:Nat:=((130*4294967296+136348168)*4294967296+545392672)
abbrev packedValue1:Nat:=((134*4294967296+409175576)*4294967296+1636444257)
abbrev packedValue2:Nat:=((138*4294967296+409110040)*4294967296+2709923937)
abbrev packedValue3:Nat:=((134*4294967296+413304344)*4294967296+1652959329)
abbrev packedValue4:Nat:=((134*4294967296+677546520)*4294967296+1636182113)
abbrev packedValue5:Nat:=((134*4294967296+409110040)*4294967296+1636182113)
abbrev packedValue6:Nat:=((134*4294967296+677545512)*4294967296+1636440161)
abbrev packedValue7:Nat:=((138*4294967296+677479976)*4294967296+2709919841)
abbrev packedValue8:Nat:=((134*4294967296+681674280)*4294967296+1652955233)
abbrev packedValue9:Nat:=((134*4294967296+945916456)*4294967296+1636178017)
abbrev packedValue10:Nat:=((134*4294967296+677479976)*4294967296+1636178017)
abbrev packedValue11:Nat:=((134*4294967296+413304344)*4294967296+1636440225)
abbrev packedValue12:Nat:=((138*4294967296+413238808)*4294967296+2709919905)
abbrev packedValue13:Nat:=((134*4294967296+417433112)*4294967296+1652955297)
abbrev packedValue14:Nat:=((134*4294967296+681675288)*4294967296+1636178081)
abbrev packedValue15:Nat:=((134*4294967296+413238808)*4294967296+1636178081)
abbrev packedValue16:Nat:=((138*4294967296+409110040)*4294967296+1636440162)
abbrev packedValue17:Nat:=((142*4294967296+409044504)*4294967296+2709919842)
abbrev packedValue18:Nat:=((138*4294967296+413238808)*4294967296+1652955234)
abbrev packedValue19:Nat:=((138*4294967296+677480984)*4294967296+1636178018)
abbrev packedValue20:Nat:=((138*4294967296+409044504)*4294967296+1636178018)
abbrev packedValue21:Nat:=((134*4294967296+409110040)*4294967296+1636440161)
abbrev packedValue22:Nat:=((138*4294967296+409044504)*4294967296+2709919841)
abbrev packedValue23:Nat:=((134*4294967296+413238808)*4294967296+1652955233)
abbrev packedValue24:Nat:=((134*4294967296+677480984)*4294967296+1636178017)
abbrev packedValue25:Nat:=((134*4294967296+409044504)*4294967296+1636178017)
abbrev packedValue26:Nat:=((142*4294967296+954436136)*4294967296+2726963362)
abbrev packedValue27:Nat:=(((32*4294967296+2181570690)*4294967296+136348168)*4294967296+545392672)
abbrev packedValue28:Nat:=(((33*4294967296+2316853638)*4294967296+409045528)*4294967296+1635911712)
abbrev packedValue29:Nat:=(((33*4294967296+2249744774)*4294967296+409110040)*4294967296+2693138464)
abbrev packedValue30:Nat:=(((34*4294967296+2249744778)*4294967296+409044520)*4294967296+1619138592)
abbrev packedValue31:Nat:=(((34*4294967296+2250793606)*4294967296+409044504)*4294967296+1619134497)
abbrev packedValue32:Nat:=(((33*4294967296+2249761158)*4294967296+681674264)*4294967296+1619134560)
abbrev packedValue33:Nat:=(((33*4294967296+2249744774)*4294967296+409044504)*4294967296+1619134496)
abbrev packedValue34:Nat:=(((36*4294967296+2386092942)*4294967296+954437176)*4294967296+3783661665)
abbrev packedValue35:Nat:=((2181570690*4294967296+136348168)*4294967296+545392672)
abbrev packedValue36:Nat:=((2590598550*4294967296+1499828808)*4294967296+3834792228)
abbrev L0:List (ℕ×ℕ):=[]
def I0:List W:=cachedBank 61069066296 (inpA 4094) L0 tab61069066296.values
abbrev f0 (k:ℕ) (s:St):Bool:=!noptF 61069066296 8858370080 52210696216 0x3ffff 0 k s.ls s.pz s.ws
abbrev r0:List St:=(I0.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (sumC l),l⟩)
abbrev L2:List (ℕ×ℕ):=[(886259712,6)]
def I2:List W:=cachedBank 1022607360 (inpA 4091) L2 tab1022607360.values
abbrev f2 (k:ℕ) (s:St):Bool:=!noptF 1022607360 269615104 752992256 0x7ffffff 32 k s.ls s.pz s.ws
abbrev r2:List St:=(I2.sublists.filter (okRoot 0x7ffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L5:List (ℕ×ℕ):=[(61083746360,7),(61069066296,6)]
def I5:List W:=cachedBank 63265308730 (inpA 3583) L5 tab63265308730.values
abbrev f5 (k:ℕ) (s:St):Bool:=!noptF 63265308730 11039408162 52225900568 0xfffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r5:List St:=(I5.sublists.filter (okRoot 0xfffffffffffffff 2080 2209 8)).map (fun l=>⟨0,Nat.sub 2209 (sumC l),l⟩)
abbrev L6:List (ℕ×ℕ):=[]
def I6:List W:=cachedBank 1863680 INP_ALL L6 tab1863680.values
abbrev f6 (k:ℕ) (s:St):Bool:=!noptF 1863680 1323008 540672 0xff 0 k s.ls s.pz s.ws
abbrev r6:List St:=(I6.sublists.filter (okRoot 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (sumC l),l⟩)
abbrev L8:List (ℕ×ℕ):=[(1597446,4)]
def I8:List W:=cachedBank 3727374 INP_ALL L8 tab3727374.values
abbrev f8 (k:ℕ) (s:St):Bool:=!noptF 3727374 1056774 2670600 0xfffff 32 k s.ls s.pz s.ws
abbrev r8:List St:=(I8.sublists.filter (okRoot 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L10:List (ℕ×ℕ):=[(187432971,5)]
def I10:List W:=cachedBank 732692523 INP_ALL L10 tab732692523.values
abbrev f10 (k:ℕ) (s:St):Bool:=!noptF 732692523 33816611 698875912 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r10:List St:=(I10.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L14:List (ℕ×ℕ):=[(45108166698,5)]
def I14:List W:=cachedBank 46182170667 INP_ALL L14 tab46182170667.values
abbrev f14 (k:ℕ) (s:St):Bool:=!noptF 46182170667 11811422243 34370748424 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r14:List St:=(I14.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L21:List (ℕ×ℕ):=[(45812809770,6),(44722028585,6),(11998593035,6),(732692523,6),(46892318763,6),(46182170667,6),(38177341475,6),(46903590912,6),(187432971,5),(44711280681,5),(38177341440,5),(45108166698,5)]
def I21:List W:=cachedBank 46903590955 INP_ALL L21 tab46903590955.values
abbrev f21 (k:ℕ) (s:St):Bool:=!noptF 46903590955 11844976675 35058614280 0xffffffffffffffff packedValue0 k s.ls s.pz s.ws
def r21:List St:=[⟨0,packedValue1,[wZ43,wZ44,wZ45,wZ47,wZ48,wZ49]⟩,⟨0,packedValue2,[wZ43,wZ44,wZ46,wZ47,wZ48,wZ49]⟩,⟨0,packedValue3,[wZ43,wZ45,wZ46,wZ47,wZ48,wZ49]⟩,⟨0,packedValue4,[wZ44,wZ45,wZ46,wZ47,wZ48,wZ49]⟩,⟨0,packedValue5,[wZ43,wZ44,wZ45,wZ46,wZ47,wZ48,wZ49]⟩,⟨0,packedValue6,[wZ43,wZ44,wZ45,wZ47,wZ48,wZ50]⟩,⟨0,packedValue7,[wZ43,wZ44,wZ46,wZ47,wZ48,wZ50]⟩,⟨0,packedValue8,[wZ43,wZ45,wZ46,wZ47,wZ48,wZ50]⟩,⟨0,packedValue9,[wZ44,wZ45,wZ46,wZ47,wZ48,wZ50]⟩,⟨0,packedValue10,[wZ43,wZ44,wZ45,wZ46,wZ47,wZ48,wZ50]⟩,⟨0,packedValue11,[wZ43,wZ44,wZ45,wZ47,wZ49,wZ50]⟩,⟨0,packedValue12,[wZ43,wZ44,wZ46,wZ47,wZ49,wZ50]⟩,⟨0,packedValue13,[wZ43,wZ45,wZ46,wZ47,wZ49,wZ50]⟩,⟨0,packedValue14,[wZ44,wZ45,wZ46,wZ47,wZ49,wZ50]⟩,⟨0,packedValue15,[wZ43,wZ44,wZ45,wZ46,wZ47,wZ49,wZ50]⟩,⟨0,packedValue16,[wZ43,wZ44,wZ45,wZ48,wZ49,wZ50]⟩,⟨0,packedValue17,[wZ43,wZ44,wZ46,wZ48,wZ49,wZ50]⟩,⟨0,packedValue18,[wZ43,wZ45,wZ46,wZ48,wZ49,wZ50]⟩,⟨0,packedValue19,[wZ44,wZ45,wZ46,wZ48,wZ49,wZ50]⟩,⟨0,packedValue20,[wZ43,wZ44,wZ45,wZ46,wZ48,wZ49,wZ50]⟩,⟨0,packedValue21,[wZ43,wZ44,wZ45,wZ47,wZ48,wZ49,wZ50]⟩,⟨0,packedValue22,[wZ43,wZ44,wZ46,wZ47,wZ48,wZ49,wZ50]⟩,⟨0,packedValue23,[wZ43,wZ45,wZ46,wZ47,wZ48,wZ49,wZ50]⟩,⟨0,packedValue24,[wZ44,wZ45,wZ46,wZ47,wZ48,wZ49,wZ50]⟩,⟨0,packedValue25,[wZ43,wZ44,wZ45,wZ46,wZ47,wZ48,wZ49,wZ50]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq21:(I21.sublists.filter (okRoot 0xffffffffffffffff packedValue0 packedValue26 8)).map (fun l=>⟨0,Nat.sub packedValue26 (sumC l),l⟩)=r21:=by decide +kernel
abbrev L24:List (ℕ×ℕ):=[]
def I24:List W:=cachedBank 10117120 INP_ALL L24 tab10117120.values
abbrev f24 (k:ℕ) (s:St):Bool:=!noptF 10117120 1187840 8929280 0x1ff 0 k s.ls s.pz s.ws
abbrev r24:List St:=(I24.sublists.filter (okRoot 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (sumC l),l⟩)
abbrev L26:List (ℕ×ℕ):=[(323747840,4)]
def I26:List W:=cachedBank 323747859 INP_ALL L26 tab323747859.values
abbrev f26 (k:ℕ) (s:St):Bool:=!noptF 323747859 302252035 21495824 0xfffff 32 k s.ls s.pz s.ws
abbrev r26:List St:=(I26.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (sumC l),l⟩)
abbrev L27:List (ℕ×ℕ):=[(323747859,6),(187432971,5)]
def I27:List W:=cachedBank 460062747 INP_ALL L27 tab460062747.values
abbrev f27 (k:ℕ) (s:St):Bool:=!noptF 460062747 302252035 157810712 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r27:List St:=(I27.sublists.filter (okRoot 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (sumC l),l⟩)
abbrev L29:List (ℕ×ℕ):=[(352321557,4)]
def I29:List W:=cachedBank 352407573 INP_ALL L29 tab352407573.values
abbrev f29 (k:ℕ) (s:St):Bool:=!noptF 352407573 268439557 83968016 0xfffff 32 k s.ls s.pz s.ws
abbrev r29:List St:=(I29.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (sumC l),l⟩)
abbrev L32:List (ℕ×ℕ):=[(63265308730,9),(46903590955,9),(61083746360,7),(460062747,7),(27269529600,6),(27262976025,6)]
def I32:List W:=cachedBank 64356089915 (inpA 3583) L32 tab64356089915.values
abbrev f32 (k:ℕ) (s:St):Bool:=!noptF 64356089915 12113412131 52242677784 0x7ffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
def r32:List St:=[⟨0,35996178464,[wZ75,wZ76,wZ77,wZ79,wZ80,wZ81,wZ82]⟩,⟨0,35995916320,[wZ75,wZ76,wZ78,wZ79,wZ80,wZ81,wZ82]⟩,⟨0,37069658144,[wZ75,wZ77,wZ78,wZ79,wZ80,wZ81,wZ82]⟩,⟨0,36012693536,[wZ76,wZ77,wZ78,wZ79,wZ80,wZ81,wZ82]⟩,⟨0,35995916320,[wZ75,wZ76,wZ77,wZ78,wZ79,wZ80,wZ81,wZ82]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq32:(I32.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 34905131040 39268005985 10)).map (fun l=>⟨0,Nat.sub 39268005985 (sumC l),l⟩)=r32:=by decide +kernel
abbrev L35:List (ℕ×ℕ):=[(47244820480,4)]
def I35:List W:=cachedBank 47256354816 (inpA 4091) L35 tab47256354816.values
abbrev f35 (k:ℕ) (s:St):Bool:=!noptF 47256354816 12886081536 34370273280 0xfffff 32 k s.ls s.pz s.ws
abbrev r35:List St:=(I35.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (sumC l),l⟩)
abbrev L39:List (ℕ×ℕ):=[(647651328,7),(374956032,7),(886259712,6)]
def I39:List W:=cachedBank 920346624 (inpA 4087) L39 tab920346624.values
abbrev f39 (k:ℕ) (s:St):Bool:=!noptF 920346624 303177728 617168896 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r39:List St:=(I39.sublists.filter (okRoot 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (sumC l),l⟩)
abbrev L41:List (ℕ×ℕ):=[(352407573,6)]
def I41:List W:=cachedBank 486658077 (inpA 4094) L41 tab486658077.values
abbrev f41 (k:ℕ) (s:St):Bool:=!noptF 486658077 268439557 218218520 0xffffffff 32 k s.ls s.pz s.ws
abbrev r41:List St:=(I41.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L43:List (ℕ×ℕ):=[(61069066296,6)]
def I43:List W:=cachedBank 61083746360 (inpA 4094) L43 tab61083746360.values
abbrev f43 (k:ℕ) (s:St):Bool:=!noptF 61083746360 8858370080 52225376280 0x7ffffff 32 k s.ls s.pz s.ws
abbrev r43:List St:=(I43.sublists.filter (okRoot 0x7ffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L45:List (ℕ×ℕ):=[(369098774,4)]
def I45:List W:=cachedBank 369188886 (inpA 4094) L45 tab369188886.values
abbrev f45 (k:ℕ) (s:St):Bool:=!noptF 369188886 301998086 67190800 0xfffff 32 k s.ls s.pz s.ws
abbrev r45:List St:=(I45.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (sumC l),l⟩)
abbrev L49:List (ℕ×ℕ):=[(838860850,4)]
def I49:List W:=cachedBank 851968050 (inpA 4094) L49 tab851968050.values
abbrev f49 (k:ℕ) (s:St):Bool:=!noptF 851968050 301989922 549978128 0xfffff 32 k s.ls s.pz s.ws
abbrev r49:List St:=(I49.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (sumC l),l⟩)
abbrev L51:List (ℕ×ℕ):=[(971243577,7),(61083746360,7),(44034162729,6),(27262976025,6),(53435433009,6),(44711280681,6)]
def I51:List W:=cachedBank 62174527545 (inpA 4094) L51 tab62174527545.values
abbrev f51 (k:ℕ) (s:St):Bool:=!noptF 62174527545 9932374049 52242153496 0xfffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r51:List St:=(I51.sublists.filter (okRoot 0xfffffffffffffff 34905131040 37086701665 8)).map (fun l=>⟨0,Nat.sub 37086701665 (sumC l),l⟩)
abbrev L52:List (ℕ×ℕ):=[(851968050,6)]
def I52:List W:=cachedBank 988282938 (inpA 4094) L52 tab988282938.values
abbrev f52 (k:ℕ) (s:St):Bool:=!noptF 988282938 301989922 686293016 0xffffffff 32 k s.ls s.pz s.ws
abbrev r52:List St:=(I52.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L56:List (ℕ×ℕ):=[(62292230202,7),(988282938,7),(54525952050,6),(61069066296,6),(45801799722,6)]
def I56:List W:=cachedBank 63265308730 (inpA 4094) L56 tab63265308730.values
abbrev f56 (k:ℕ) (s:St):Bool:=!noptF 63265308730 11039408162 52225900568 0xfffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r56:List St:=(I56.sublists.filter (okRoot 0xfffffffffffffff 545392672 579479649 8)).map (fun l=>⟨0,Nat.sub 579479649 (sumC l),l⟩)
abbrev L58:List (ℕ×ℕ):=[(3272343552,4)]
def I58:List W:=cachedBank 38177341475 (inpA 4094) L58 tab38177341475.values
abbrev f58 (k:ℕ) (s:St):Bool:=!noptF 38177341475 3255042083 34922299392 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r58:List St:=(I58.sublists.filter (okRoot 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (sumC l),l⟩)
abbrev L60:List (ℕ×ℕ):=[(38177341475,7),(323747859,6),(834928689,6),(54525952050,6),(851968050,6),(53435433009,6)]
def I60:List W:=cachedBank 55629840435 (inpA 4094) L60 tab55629840435.values
abbrev f60 (k:ℕ) (s:St):Bool:=!noptF 55629840435 3523477539 52106362896 0xffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r60:List St:=(I60.sublists.filter (okRoot 0xffffffffffffffff 34905131040 37086701729 8)).map (fun l=>⟨0,Nat.sub 37086701729 (sumC l),l⟩)
abbrev L62:List (ℕ×ℕ):=[(352407573,6)]
def I62:List W:=cachedBank 385970199 INP_ALL L62 tab385970199.values
abbrev f62 (k:ℕ) (s:St):Bool:=!noptF 385970199 302002183 83968016 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r62:List St:=(I62.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L65:List (ℕ×ℕ):=[(10117120,4)]
def I65:List W:=cachedBank 10117158 INP_ALL L65 tab10117158.values
abbrev f65 (k:ℕ) (s:St):Bool:=!noptF 10117158 1187878 8929280 0x3ffff 32 k s.ls s.pz s.ws
abbrev r65:List St:=(I65.sublists.filter (okRoot 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L67:List (ℕ×ℕ):=[(29444014107,7),(460062747,7),(323747859,6),(27262976025,6),(28360310810,6),(20719861779,5),(187432971,5)]
def I67:List W:=cachedBank 29451091995 (inpA 4094) L67 tab29451091995.values
abbrev f67 (k:ℕ) (s:St):Bool:=!noptF 29451091995 12113412099 17337679896 0xffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r67:List St:=(I67.sublists.filter (okRoot 0xffffffffffffffff 2233928386592 2443342129249 8)).map (fun l=>⟨0,Nat.sub 2443342129249 (sumC l),l⟩)
abbrev L69:List (ℕ×ℕ):=[(44034162729,6),(45108166698,6)]
def I69:List W:=cachedBank 46182170667 (inpA 4094) L69 tab46182170667.values
abbrev f69 (k:ℕ) (s:St):Bool:=!noptF 46182170667 11811422243 34370748424 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r69:List St:=(I69.sublists.filter (okRoot 0x7ffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (sumC l),l⟩)
abbrev L72:List (ℕ×ℕ):=[(45801799722,6),(61069066296,6)]
def I72:List W:=cachedBank 63250104378 (inpA 4094) L72 tab63250104378.values
abbrev f72 (k:ℕ) (s:St):Bool:=!noptF 63250104378 11039408162 52210696216 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev r72:List St:=(I72.sublists.filter (okRoot 0xfffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (sumC l),l⟩)
abbrev L73:List (ℕ×ℕ):=[(834928689,6),(323747859,6)]
def I73:List W:=cachedBank 869007411 INP_ALL L73 tab869007411.values
abbrev f73 (k:ℕ) (s:St):Bool:=!noptF 869007411 302252067 566755344 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev r73:List St:=(I73.sublists.filter (okRoot 0xfffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (sumC l),l⟩)
abbrev L76:List (ℕ×ℕ):=[(835129344,6),(357912576,6)]
def I76:List W:=cachedBank 903303168 INP_ALL L76 tab903303168.values
abbrev f76 (k:ℕ) (s:St):Bool:=!noptF 903303168 269881344 633421824 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r76:List St:=(I76.sublists.filter (okRoot 0x7ffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (sumC l),l⟩)
abbrev L78:List (ℕ×ℕ):=[(62174527545,9),(63265308730,9),(55629840435,9),(46903590955,9),(29451091995,9),(46182170667,7),(55616471091,7),(29444014107,7),(46892318763,7),(63250104378,7),(988282938,7),(869007411,7),(971243577,7),(62292230202,7),(62159585337,7),(460062747,7),(834928689,6)]
def I78:List W:=cachedBank 64356089915 (inpA 4094) L78 tab64356089915.values
abbrev f78 (k:ℕ) (s:St):Bool:=!noptF 64356089915 12113412131 52242677784 0x7ffffffffffffffffffffffff packedValue27 k s.ls s.pz s.ws
def r78:List St:=[⟨0,packedValue28,[wZ190,wZ191,wZ192,wZ193,wZ194,wZ195,wZ196]⟩,⟨0,packedValue29,[wZ190,wZ191,wZ192,wZ193,wZ194,wZ195,wZ197]⟩,⟨0,packedValue30,[wZ190,wZ191,wZ192,wZ193,wZ194,wZ196,wZ197]⟩,⟨0,packedValue31,[wZ190,wZ191,wZ192,wZ193,wZ195,wZ196,wZ197]⟩,⟨0,packedValue32,[wZ190,wZ191,wZ192,wZ194,wZ195,wZ196,wZ197]⟩,⟨0,packedValue33,[wZ190,wZ191,wZ192,wZ193,wZ194,wZ195,wZ196,wZ197]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq78:(I78.sublists.filter (okRoot 0x7ffffffffffffffffffffffff packedValue27 packedValue34 10)).map (fun l=>⟨0,Nat.sub packedValue34 (sumC l),l⟩)=r78:=by decide +kernel
abbrev L80:List (ℕ×ℕ):=[(10117120,4)]
def I80:List W:=cachedBank 40812306432 (inpA 4091) L80 tab40812306432.values
abbrev f80 (k:ℕ) (s:St):Bool:=!noptF 40812306432 6443638784 34368667648 0xfffff 32 k s.ls s.pz s.ws
abbrev r80:List St:=(I80.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (sumC l),l⟩)
abbrev L82:List (ℕ×ℕ):=[(318767123,4)]
def I82:List W:=cachedBank 318768339 (inpA 4094) L82 tab318768339.values
abbrev f82 (k:ℕ) (s:St):Bool:=!noptF 318768339 301991107 16777232 0x3fff 32 k s.ls s.pz s.ws
abbrev r82:List St:=(I82.sublists.filter (okRoot 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (sumC l),l⟩)
abbrev L85:List (ℕ×ℕ):=[(9850880,4)]
def I85:List W:=cachedBank 39738298368 (inpA 4091) L85 tab39738298368.values
abbrev f85 (k:ℕ) (s:St):Bool:=!noptF 39738298368 5370155008 34368143360 0x3ffff 32 k s.ls s.pz s.ws
abbrev r85:List St:=(I85.sublists.filter (okRoot 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (sumC l),l⟩)
abbrev L86:List (ℕ×ℕ):=[(40812306432,7),(7518056448,6),(39738298368,6)]
def I86:List W:=cachedBank 41886314496 (inpA 4091) L86 tab41886314496.values
abbrev f86 (k:ℕ) (s:St):Bool:=!noptF 41886314496 7517646848 34368667648 0xffffffff 133152 k s.ls s.pz s.ws
abbrev r86:List St:=(I86.sublists.filter (okRoot 0xffffffff 133152 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (sumC l),l⟩)
abbrev L89:List (ℕ×ℕ):=[(9586944,4)]
def I89:List W:=cachedBank 886263040 (inpA 4093) L89 tab886263040.values
abbrev f89 (k:ℕ) (s:St):Bool:=!noptF 886263040 269618432 616644608 0xfffffffff 32 k s.ls s.pz s.ws
abbrev r89:List St:=(I89.sublists.filter (okRoot 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (sumC l),l⟩)
abbrev L96:List (ℕ×ℕ):=[(647651328,7),(374956032,7),(886259712,6)]
def I96:List W:=cachedBank 920346624 (inpA 3839) L96 tab920346624.values
abbrev f96 (k:ℕ) (s:St):Bool:=!noptF 920346624 303177728 617168896 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r96:List St:=(I96.sublists.filter (okRoot 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (sumC l),l⟩)
abbrev L100:List (ℕ×ℕ):=[(47244820524,6),(44023582761,5)]
def I100:List W:=cachedBank 48318566445 INP_ALL L100 tab48318566445.values
abbrev f100 (k:ℕ) (s:St):Bool:=!noptF 48318566445 13958778917 34359787528 0xffffffff 2080 k s.ls s.pz s.ws
abbrev r100:List St:=(I100.sublists.filter (okRoot 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (sumC l),l⟩)
abbrev L104:List (ℕ×ℕ):=[(40812306470,7),(647651366,7),(41449685030,7)]
def I104:List W:=cachedBank 41449840678 (inpA 4094) L104 tab41449840678.values
abbrev f104 (k:ℕ) (s:St):Bool:=!noptF 41449840678 6477193254 34972647424 0x3fffffffffffff 133152 k s.ls s.pz s.ws
abbrev r104:List St:=(I104.sublists.filter (okRoot 0x3fffffffffffff 133152 137313 8)).map (fun l=>⟨0,Nat.sub 137313 (sumC l),l⟩)
abbrev L107:List (ℕ×ℕ):=[(61069069880,8)]
def I107:List W:=cachedBank 61083749944 (inpA 4093) L107 tab61083749944.values
abbrev f107 (k:ℕ) (s:St):Bool:=!noptF 61083749944 8858373664 52225376280 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev r107:List St:=(I107.sublists.filter (okRoot 0x3fffffffffffff 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L111:List (ℕ×ℕ):=[(323749075,7),(187433675,7),(323749056,5)]
def I111:List W:=cachedBank 460064475 (inpA 4093) L111 tab460064475.values
abbrev f111 (k:ℕ) (s:St):Bool:=!noptF 460064475 302253763 157810712 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r111:List St:=(I111.sublists.filter (okRoot 0x7fffffffffffffff 133152 145505 8)).map (fun l=>⟨0,Nat.sub 145505 (sumC l),l⟩)
abbrev L116:List (ℕ×ℕ):=[(335545620,4)]
def I116:List W:=cachedBank 469878556 (inpA 4093) L116 tab469878556.values
abbrev f116 (k:ℕ) (s:St):Bool:=!noptF 469878556 268437252 201441304 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r116:List St:=(I116.sublists.filter (okRoot 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (sumC l),l⟩)
abbrev L119:List (ℕ×ℕ):=[(749914880,7),(11717420,7)]
def I119:List W:=cachedBank 749914924 (inpA 4093) L119 tab749914924.values
abbrev f119 (k:ℕ) (s:St):Bool:=!noptF 749914924 1182500 748732424 0xffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r119:List St:=(I119.sublists.filter (okRoot 0xffffffffffffff 2080 2145 8)).map (fun l=>⟨0,Nat.sub 2145 (sumC l),l⟩)
abbrev L123:List (ℕ×ℕ):=[(187433664,6)]
def I123:List W:=cachedBank 187433675 (inpA 4029) L123 tab187433675.values
abbrev f123 (k:ℕ) (s:St):Bool:=!noptF 187433675 33817283 153616392 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r123:List St:=(I123.sublists.filter (okRoot 0x7ffffffff 32 33 7)).map (fun l=>⟨0,Nat.sub 33 (sumC l),l⟩)
abbrev L126:List (ℕ×ℕ):=[(323749075,8),(187433675,8),(425985600,6),(419432025,6)]
def I126:List W:=cachedBank 460064475 (inpA 4029) L126 tab460064475.values
abbrev f126 (k:ℕ) (s:St):Bool:=!noptF 460064475 302253763 157810712 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r126:List St:=(I126.sublists.filter (okRoot 0x7fffffffffffffff 8521760 9320545 9)).map (fun l=>⟨0,Nat.sub 9320545 (sumC l),l⟩)
abbrev L134:List (ℕ×ℕ):=[(886046772,6),(872628276,6),(13844532,5),(340787220,4),(805503024,4)]
def I134:List W:=cachedBank 886259764 (inpA 4094) L134 tab886259764.values
abbrev f134 (k:ℕ) (s:St):Bool:=!noptF 886259764 269615140 616644624 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r134:List St:=(I134.sublists.filter (okRoot 0x7ffffffff 545392672 596519009 7)).map (fun l=>⟨0,Nat.sub 596519009 (sumC l),l⟩)
abbrev L139:List (ℕ×ℕ):=[(903303168,8),(323825664,7),(596520960,6),(119304192,6)]
def I139:List W:=cachedBank 937390080 (inpA 4031) L139 tab937390080.values
abbrev f139 (k:ℕ) (s:St):Bool:=!noptF 937390080 303443968 633946112 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r139:List St:=(I139.sublists.filter (okRoot 0xffffffffffffff 8521760 9320609 9)).map (fun l=>⟨0,Nat.sub 9320609 (sumC l),l⟩)
abbrev L142:List (ℕ×ℕ):=[(61069069880,8)]
def I142:List W:=cachedBank 61069299256 (inpA 4093) L142 tab61069299256.values
abbrev f142 (k:ℕ) (s:St):Bool:=!noptF 61069299256 8858504736 52210794520 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev r142:List St:=(I142.sublists.filter (okRoot 0xffffffffffffff 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (sumC l),l⟩)
abbrev L149:List (ℕ×ℕ):=[(30534533120,4),(47244820480,4)]
def I149:List W:=cachedBank 65431388160 INP_ALL L149 tab65431388160.values
abbrev f149 (k:ℕ) (s:St):Bool:=!noptF 65431388160 13153468416 52277919744 0xffffffff 2080 k s.ls s.pz s.ws
abbrev r149:List St:=(I149.sublists.filter (okRoot 0xffffffff 2080 2145 5)).map (fun l=>⟨0,Nat.sub 2145 (sumC l),l⟩)
abbrev L152:List (ℕ×ℕ):=[(64424755260,7),(47983018028,7),(30534533148,6),(872628276,6),(65431388160,6),(56706990132,6),(805503024,4),(42949836840,4)]
def I152:List W:=cachedBank 65431388220 INP_ALL L152 tab65431388220.values
abbrev f152 (k:ℕ) (s:St):Bool:=!noptF 65431388220 13153468452 52277919768 0xfffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r152:List St:=(I152.sublists.filter (okRoot 0xfffffffffffffff 142971416741920 160840662263905 8)).map (fun l=>⟨0,Nat.sub 160840662263905 (sumC l),l⟩)
abbrev L158:List (ℕ×ℕ):=[(374956032,6),(323825664,6),(119304192,6),(357912576,6),(323747840,4),(357826560,4),(374865920,4),(119275520,4)]
def I158:List W:=cachedBank 391999488 INP_ALL L158 tab391999488.values
abbrev f158 (k:ℕ) (s:St):Bool:=!noptF 391999488 303312896 88686592 0xfffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r158:List St:=(I158.sublists.filter (okRoot 0xfffffffff 142971416741920 156374986528865 7)).map (fun l=>⟨0,Nat.sub 156374986528865 (sumC l),l⟩)
abbrev L162:List (ℕ×ℕ):=[(374865942,6),(323747859,6),(119275527,5),(352321557,4),(357826560,4)]
def I162:List W:=cachedBank 391905303 INP_ALL L162 tab391905303.values
abbrev f162 (k:ℕ) (s:St):Bool:=!noptF 391905303 303300615 88604688 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r162:List St:=(I162.sublists.filter (okRoot 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨0,Nat.sub 579475488 (sumC l),l⟩)
abbrev L163:List (ℕ×ℕ):=[(391999488,8),(119304199,7),(391905303,7),(385970199,7),(323747859,6),(374865942,6),(352407573,6),(119275527,5)]
def I163:List W:=cachedBank 391999511 INP_ALL L163 tab391999511.values
abbrev f163 (k:ℕ) (s:St):Bool:=!noptF 391999511 303312903 88686608 0x7fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r163:List St:=(I163.sublists.filter (okRoot 0x7fffffffffffffff 142971416741920 156305176533088 8)).map (fun l=>⟨0,Nat.sub 156305176533088 (sumC l),l⟩)
abbrev L172:List (ℕ×ℕ):=[(58902183936,7),(57996435456,7),(56720834560,6),(647651328,6),(374956032,6),(40812306432,6),(23997186048,6),(852172800,5)]
def I172:List W:=cachedBank 58902405120 INP_ALL L172 tab58902405120.values
abbrev f172 (k:ℕ) (s:St):Bool:=!noptF 58902405120 6745628672 52156776448 0x7fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r172:List St:=(I172.sublists.filter (okRoot 0x7fffffffffffffff 142971416741920 156305176799329 8)).map (fun l=>⟨0,Nat.sub 156305176799329 (sumC l),l⟩)
abbrev L174:List (ℕ×ℕ):=[(323749075,7),(460062747,7),(187433675,6)]
def I174:List W:=cachedBank 460064475 INP_ALL L174 tab460064475.values
abbrev f174 (k:ℕ) (s:St):Bool:=!noptF 460064475 302253763 157810712 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r174:List St:=(I174.sublists.filter (okRoot 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨0,Nat.sub 137248 (sumC l),l⟩)
abbrev L180:List (ℕ×ℕ):=[(65431388220,9),(50164064302,8),(32715571230,7),(906190902,7),(49392312366,7),(58888028214,7)]
def I180:List W:=cachedBank 67612434494 INP_ALL L180 tab67612434494.values
abbrev f180 (k:ℕ) (s:St):Bool:=!noptF 67612434494 15334514726 52277919768 0xfffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r180:List St:=(I180.sublists.filter (okRoot 0xfffffffffffffffffffffffff 34905131040 37086701664 9)).map (fun l=>⟨0,Nat.sub 37086701664 (sumC l),l⟩)
abbrev LM2015:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM2031:List (ℕ×ℕ):=[(903303168,9)]
abbrev LM2039:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM2043:List (ℕ×ℕ):=[(64356331520,11)]
abbrev LM2045:List (ℕ×ℕ):=[(47244823340,8),(61069069880,8),(886263040,8),(61069299200,8)]
def IM2045:List W:=cachedBank 68719476735 (inpA 2045) LM2045 tab68719476735.values
abbrev LM2046:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM2047:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3039:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3055:List (ℕ×ℕ):=[(903303168,9)]
abbrev LM3063:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM3067:List (ℕ×ℕ):=[(903303168,9)]
abbrev LM3069:List (ℕ×ℕ):=[(374957462,9),(56707206400,8),(61083749944,9),(64424759100,9)]
def IM3069:List W:=cachedBank 68719476735 (inpA 3069) LM3069 tab68719476735.values
abbrev LM3070:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3071:List (ℕ×ℕ):=[(903303168,9)]
abbrev LM3551:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3567:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3575:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3579:List (ℕ×ℕ):=[(64356331520,11)]
abbrev LM3581:List (ℕ×ℕ):=[(61069069880,8),(47256357676,9),(61083979264,9),(460064475,9),(749914924,9)]
def IM3581:List W:=cachedBank 68719476735 (inpA 3581) LM3581 tab68719476735.values
abbrev LM3582:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3583:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3807:List (ℕ×ℕ):=[(67628433470,11)]
abbrev LM3823:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM3831:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM3835:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM3837:List (ℕ×ℕ):=[(511182750,10)]
abbrev LM3838:List (ℕ×ℕ):=[(67628433470,11)]
abbrev LM3839:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM3935:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3951:List (ℕ×ℕ):=[(937390080,10)]
abbrev LM3959:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM3963:List (ℕ×ℕ):=[(937390080,10)]
abbrev LM3965:List (ℕ×ℕ):=[(255652800,10)]
abbrev LM3966:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM3967:List (ℕ×ℕ):=[(937390080,10)]
abbrev LM3999:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM4015:List (ℕ×ℕ):=[(903303168,9)]
abbrev LM4023:List (ℕ×ℕ):=[(937390080,10)]
abbrev LM4027:List (ℕ×ℕ):=[(937390080,10)]
abbrev LM4029:List (ℕ×ℕ):=[(460064475,10)]
abbrev LM4030:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM4031:List (ℕ×ℕ):=[(937390080,10)]
abbrev LM4063:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM4079:List (ℕ×ℕ):=[(903303168,9)]
abbrev LM4087:List (ℕ×ℕ):=[(920346624,9)]
abbrev LM4091:List (ℕ×ℕ):=[(64356331520,11)]
abbrev LM4093:List (ℕ×ℕ):=[(886263040,8),(47256357676,9),(61083749944,9),(61069299256,9),(460175040,9),(511182750,9)]
def IM4093:List W:=cachedBank 68719476735 (inpA 4093) LM4093 tab68719476735.values
abbrev LM4094:List (ℕ×ℕ):=[(64356089915,11)]
abbrev LM4095:List (ℕ×ℕ):=[(65431388220,9),(46903590955,9),(25088061440,9),(58902405120,9),(46903767040,9),(67612434494,10),(391999511,9),(50175934510,9),(50164064302,8),(511182750,8),(255652800,8),(460175040,8),(64424759100,8),(57996438912,8),(385970199,7),(391905303,7)]
def IM4095:List W:=cachedBank 68719476735 (inpA 4095) LM4095 tab68719476735.values
abbrev KM4095:List St:=kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue35 12 ⟨0,Nat.sub packedValue36 (sumC IM4095),IM4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0:checkNodeA 61069066296 8858370080 52210696216 0x3ffff 0 0 5 L0 I0 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab61069066296.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2:checkNodeA 1022607360 269615104 752992256 0x7ffffff 32 32 6 L2 I2 (inpA 4091)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab1022607360.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5:checkNodeA 63265308730 11039408162 52225900568 0xfffffffffffffff 2080 2209 8 L5 I5 (inpA 3583)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab63265308730.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6:checkNodeA 1863680 1323008 540672 0xff 0 0 3 L6 I6 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab1863680.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8:checkNodeA 3727374 1056774 2670600 0xfffff 32 32 4 L8 I8 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab3727374.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10:checkNodeA 732692523 33816611 698875912 0x7ffffffff 32 32 5 L10 I10 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab732692523.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14:checkNodeA 46182170667 11811422243 34370748424 0x7ffffffff 32 32 5 L14 I14 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab46182170667.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21:checkNodeA 46903590955 11844976675 35058614280 0xffffffffffffffff packedValue0 packedValue26 8 L21 I21 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab46903590955.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24:checkNodeA 10117120 1187840 8929280 0x1ff 0 0 3 L24 I24 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab10117120.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26:checkNodeA 323747859 302252035 21495824 0xfffff 32 33 5 L26 I26 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab323747859.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27:checkNodeA 460062747 302252035 157810712 0x7ffffffff 2080 2144 6 L27 I27 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab460062747.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29:checkNodeA 352407573 268439557 83968016 0xfffff 32 33 5 L29 I29 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab352407573.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32:checkNodeA 64356089915 12113412131 52242677784 0x7ffffffffffffffffffffffff 34905131040 39268005985 10 L32 I32 (inpA 3583)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab64356089915.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35:checkNodeA 47256354816 12886081536 34370273280 0xfffff 32 34 6 L35 I35 (inpA 4091)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab47256354816.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c39:checkNodeA 920346624 303177728 617168896 0x7ffffffff 133152 141409 8 L39 I39 (inpA 4087)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab920346624.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c41:checkNodeA 486658077 268439557 218218520 0xffffffff 32 32 6 L41 I41 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab486658077.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c43:checkNodeA 61083746360 8858370080 52225376280 0x7ffffff 32 32 6 L43 I43 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab61083746360.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c45:checkNodeA 369188886 301998086 67190800 0xfffff 32 33 5 L45 I45 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab369188886.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c49:checkNodeA 851968050 301989922 549978128 0xfffff 32 33 5 L49 I49 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab851968050.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c51:checkNodeA 62174527545 9932374049 52242153496 0xfffffffffffffff 34905131040 37086701665 8 L51 I51 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab62174527545.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c52:checkNodeA 988282938 301989922 686293016 0xffffffff 32 32 6 L52 I52 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab988282938.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c56:checkNodeA 63265308730 11039408162 52225900568 0xfffffffffffffff 545392672 579479649 8 L56 I56 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab63265308730.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c58:checkNodeA 38177341475 3255042083 34922299392 0x7ffffffff 32 34 6 L58 I58 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab38177341475.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c60:checkNodeA 55629840435 3523477539 52106362896 0xffffffffffffffff 34905131040 37086701729 8 L60 I60 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab55629840435.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c62:checkNodeA 385970199 302002183 83968016 0x7ffffffff 32 32 6 L62 I62 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab385970199.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c65:checkNodeA 10117158 1187878 8929280 0x3ffff 32 32 4 L65 I65 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab10117158.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c67:checkNodeA 29451091995 12113412099 17337679896 0xffffffffffffffff 2233928386592 2443342129249 8 L67 I67 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab29451091995.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c69:checkNodeA 46182170667 11811422243 34370748424 0x7ffffffff 2080 2080 6 L69 I69 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab46182170667.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c72:checkNodeA 63250104378 11039408162 52210696216 0xfffffffff 2080 2080 6 L72 I72 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab63250104378.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c73:checkNodeA 869007411 302252067 566755344 0xfffffffff 2080 2080 6 L73 I73 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab869007411.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c76:checkNodeA 903303168 269881344 633421824 0x7ffffffff 2080 2080 6 L76 I76 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab903303168.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c78:checkNodeA 64356089915 12113412131 52242677784 0x7ffffffffffffffffffffffff packedValue27 packedValue34 10 L78 I78 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab64356089915.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c80:checkNodeA 40812306432 6443638784 34368667648 0xfffff 32 34 6 L80 I80 (inpA 4091)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab40812306432.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c82:checkNodeA 318768339 301991107 16777232 0x3fff 32 33 5 L82 I82 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab318768339.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c85:checkNodeA 39738298368 5370155008 34368143360 0x3ffff 32 33 5 L85 I85 (inpA 4091)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab39738298368.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c86:checkNodeA 41886314496 7517646848 34368667648 0xffffffff 133152 137312 7 L86 I86 (inpA 4091)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab41886314496.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c89:checkNodeA 886263040 269618432 616644608 0xfffffffff 32 35 7 L89 I89 (inpA 4093)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab886263040.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c96:checkNodeA 920346624 303177728 617168896 0x7ffffffff 133152 141409 8 L96 I96 (inpA 3839)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab920346624.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c100:checkNodeA 48318566445 13958778917 34359787528 0xffffffff 2080 2144 6 L100 I100 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab48318566445.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c104:checkNodeA 41449840678 6477193254 34972647424 0x3fffffffffffff 133152 137313 8 L104 I104 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab41449840678.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c107:checkNodeA 61083749944 8858373664 52225376280 0x3fffffffffffff 32 32 8 L107 I107 (inpA 4093)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab61083749944.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c111:checkNodeA 460064475 302253763 157810712 0x7fffffffffffffff 133152 145505 8 L111 I111 (inpA 4093)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab460064475.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c116:checkNodeA 469878556 268437252 201441304 0x7ffffffff 32 34 6 L116 I116 (inpA 4093)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab469878556.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c119:checkNodeA 749914924 1182500 748732424 0xffffffffffffff 2080 2145 8 L119 I119 (inpA 4093)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab749914924.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c123:checkNodeA 187433675 33817283 153616392 0x7ffffffff 32 33 7 L123 I123 (inpA 4029)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab187433675.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c126:checkNodeA 460064475 302253763 157810712 0x7fffffffffffffff 8521760 9320545 9 L126 I126 (inpA 4029)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab460064475.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c134:checkNodeA 886259764 269615140 616644624 0x7ffffffff 545392672 596519009 7 L134 I134 (inpA 4094)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab886259764.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c139:checkNodeA 937390080 303443968 633946112 0xffffffffffffff 8521760 9320609 9 L139 I139 (inpA 4031)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab937390080.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c142:checkNodeA 61069299256 8858504736 52210794520 0xffffffffffffff 32 32 8 L142 I142 (inpA 4093)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab61069299256.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c149:checkNodeA 65431388160 13153468416 52277919744 0xffffffff 2080 2145 5 L149 I149 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab65431388160.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c152:checkNodeA 65431388220 13153468452 52277919768 0xfffffffffffffff 142971416741920 160840662263905 8 L152 I152 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab65431388220.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c158:checkNodeA 391999488 303312896 88686592 0xfffffffff 142971416741920 156374986528865 7 L158 I158 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab391999488.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c162:checkNodeA 391905303 303300615 88604688 0x7ffffffff 545392672 579475488 6 L162 I162 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab391905303.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c163:checkNodeA 391999511 303312903 88686608 0x7fffffffffffffff 142971416741920 156305176533088 8 L163 I163 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab391999511.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172:checkNodeA 58902405120 6745628672 52156776448 0x7fffffffffffffff 142971416741920 156305176799329 8 L172 I172 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab58902405120.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c174:checkNodeA 460064475 302253763 157810712 0x7fffffffffffffff 133152 137248 7 L174 I174 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab460064475.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c180:checkNodeA 67612434494 15334514726 52277919768 0xfffffffffffffffffffffffff 34905131040 37086701664 9 L180 I180 INP_ALL=true:=wireListValid (by decide +kernel) (cachedBank_eq tab67612434494.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2045:checkNodeA 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 LM2045 IM2045 (inpA 2045)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab68719476735.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3069:checkNodeA 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9587044 13 LM3069 IM3069 (inpA 3069)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab68719476735.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3581:checkNodeA 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566757 13 LM3581 IM3581 (inpA 3581)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab68719476735.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4093:checkNodeA 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272421 13 LM4093 IM4093 (inpA 4093)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab68719476735.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4095:checkNodeA 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue35 packedValue36 13 LM4095 IM4095 (inpA 4095)=true:=wireListValid (by decide +kernel) (cachedBank_eq tab68719476735.agrees)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch0:(((transportFits [(26,23),(26,22),(26,20),(26,27),(23,35),(22,34),(20,33),(5,17),(4,16),(3,14)] 886259712 61069066296 (inpA 4091) (inpA 4094)&&transportFits [(29,26),(23,20),(23,14),(26,35),(23,27),(21,15),(20,34),(17,33),(14,5),(15,4),(14,3),(5,28),(4,22),(3,16)] 61083746360 1022607360 (inpA 3583) (inpA 4091))&&(transportFits [(29,34),(5,33),(4,27)] 61069066296 61069066296 (inpA 3583) (inpA 4094)&&transportFits [(14,19),(2,18),(1,12)] 1597446 1863680 INP_ALL INP_ALL))&&((transportFits [(21,20),(21,15),(20,27),(19,14),(15,25),(14,24),(13,18),(0,2),(0,1)] 187432971 3727374 INP_ALL INP_ALL&&transportFits [(24,35),(23,27),(18,33),(5,25),(3,19),(0,31)] 45812809770 732692523 INP_ALL INP_ALL)&&(transportFits [(24,18),(27,21),(18,35),(24,3),(21,29),(21,23),(3,33),(18,5),(5,25),(3,19),(0,30),(0,1)] 44722028585 732692523 INP_ALL INP_ALL&&transportFits [(14,20),(14,2),(2,15),(20,35),(15,33),(14,31),(2,23),(2,13),(3,19),(2,5)] 45108166698 3727374 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch1:(((transportFits [(27,18),(30,0),(27,21),(21,33),(18,3),(21,25),(21,23),(3,35),(18,5),(5,24),(3,19),(0,31),(0,1)] 11998593035 46182170667 INP_ALL INP_ALL&&transportFits [(30,31),(18,19),(23,29),(21,27),(19,25),(18,24),(0,1)] 46892318763 46182170667 INP_ALL INP_ALL)&&(transportFits [(29,21),(21,33),(21,25),(19,35),(5,18),(3,24),(1,30)] 38177341475 46182170667 INP_ALL INP_ALL&&transportFits [(3,5),(27,29),(21,23),(5,35),(3,33),(1,31),(0,30)] 46903590912 732692523 INP_ALL INP_ALL))&&((transportFits [(14,21),(2,3),(21,35),(20,33),(3,30),(15,29),(14,27),(2,24),(2,13),(3,19),(2,5),(0,1)] 44711280681 3727374 INP_ALL INP_ALL&&transportFits [(2,1),(3,21),(1,20),(3,19),(2,15),(21,35),(20,31),(19,14),(1,13),(15,30),(14,29),(13,25),(3,24),(2,23),(1,18)] 38177341440 3727374 INP_ALL INP_ALL)&&(transportFits [(5,17),(3,15),(1,13),(0,12)] 46903767040 46903590955 INP_ALL INP_ALL&&transportFits [(0,12),(1,13),(3,15),(5,17)] 46903590955 46903767040 (inpA 3583) INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch2:(((transportFits [(17,14),(14,28),(14,23),(13,25),(13,20),(17,24),(14,22),(13,18)] 323747840 10117120 INP_ALL INP_ALL&&transportFits [(20,23),(23,28),(20,26),(19,24),(4,2),(4,14),(2,17),(0,13)] 352321557 10117120 INP_ALL INP_ALL)&&(transportFits [(4,2),(2,0),(0,26),(26,34),(4,16),(2,14),(0,12),(16,33),(14,30),(12,27),(4,22),(2,21),(0,18)] 27269529600 352407573 INP_ALL INP_ALL&&transportFits [(4,2),(2,0),(0,26),(26,34),(4,33),(2,30),(0,27),(4,16),(2,14),(2,3),(0,12)] 27262976025 352407573 INP_ALL INP_ALL))&&((transportFits [(0,30),(1,31),(3,35),(4,34),(5,33),(21,23),(27,29)] 64356089915 64356089915 (inpA 2047) (inpA 3583)&&transportFits [(14,13),(13,35),(17,33),(14,32),(17,20),(13,23),(14,19),(13,15)] 47244820480 10117120 INP_ALL INP_ALL)&&(transportFits [(26,25),(29,21),(26,23),(25,20),(23,15),(21,19),(20,17),(19,14),(17,33),(15,13),(14,35),(13,32)] 647651328 47256354816 (inpA 4087) (inpA 4091)&&transportFits [(28,26),(28,33),(26,35),(25,32),(22,15),(15,19),(15,17),(19,14),(17,16),(16,21),(15,13),(14,23),(13,20)] 374956032 47256354816 (inpA 4087) (inpA 4091))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch3:(((transportFits [(23,22),(22,34),(23,33),(23,20),(26,35),(23,4),(22,3),(20,5),(5,28),(4,27),(3,29),(5,17),(4,16),(3,14)] 886259712 61069066296 (inpA 4087) (inpA 4094)&&transportFits [(24,19),(23,29),(22,26),(20,28),(19,18),(18,25),(14,16),(12,13)] 903303168 920346624 (inpA 4079) (inpA 4087))&&(transportFits [(26,29),(14,16),(14,15),(16,23),(15,22),(14,21),(12,18),(2,5)] 971243577 486658077 (inpA 4094) (inpA 4094)&&transportFits [(20,28),(19,26),(18,25),(4,14),(2,13),(1,12)] 369098774 1863680 INP_ALL INP_ALL))&&((transportFits [(26,28),(28,35),(26,33),(25,30),(14,16),(16,23),(14,21),(13,18),(2,5),(2,4),(2,3),(0,1)] 44034162729 369188886 (inpA 4094) (inpA 4094)&&transportFits [(14,12),(12,26),(26,35),(16,34),(14,30),(12,29),(2,5)] 53435433009 352407573 INP_ALL INP_ALL)&&(transportFits [(19,20),(20,29),(19,28),(18,25),(5,4),(5,13),(4,14),(1,12)] 838860850 1863680 INP_ALL INP_ALL&&transportFits [(29,28),(29,25),(29,23),(28,35),(25,33),(23,30),(22,27),(19,24),(3,4),(0,1)] 44711280681 851968050 (inpA 4094) (inpA 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch4:(((transportFits [(27,28),(29,35),(28,34),(27,33),(25,31),(21,22),(3,4)] 62292230202 988282938 (inpA 4094) (inpA 4094)&&transportFits [(14,13),(13,26),(26,35),(16,34),(14,31),(13,29),(2,5)] 54525952050 369188886 (inpA 4094) (inpA 4094))&&(transportFits [(26,28),(28,35),(25,16),(26,33),(25,13),(16,31),(14,29),(13,27),(2,5),(2,4),(2,3)] 45801799722 369188886 (inpA 4094) (inpA 4094)&&transportFits [(18,20),(12,14),(20,31),(18,13),(14,30),(13,25),(12,24)] 3272343552 1863680 INP_ALL INP_ALL))&&((transportFits [(26,29),(14,16),(16,23),(14,22),(12,18),(2,5)] 834928689 352407573 INP_ALL INP_ALL&&transportFits [(0,12),(1,13),(3,15),(5,17)] 46903590955 46903767040 (inpA 4094) INP_ALL)&&(transportFits [(4,2),(2,1),(1,0),(0,26),(26,34),(4,33),(2,31),(1,30),(0,27),(4,16),(2,14),(2,3),(1,13),(0,12)] 29444014107 385970199 INP_ALL INP_ALL&&transportFits [(24,18),(18,0),(0,34),(18,25),(25,19),(25,1),(24,33),(19,31),(1,27),(19,3),(18,28),(1,22),(0,29),(3,23),(1,5),(0,4)] 28360310810 732692523 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch5:(((transportFits [(5,17),(17,20),(2,14),(23,34),(20,31),(5,30),(17,28),(14,25),(2,24),(5,4),(4,19),(2,0),(0,13)] 20719861779 10117158 INP_ALL INP_ALL&&transportFits [(29,35),(28,33),(25,31),(21,22),(3,4)] 45108166698 851968050 (inpA 4094) (inpA 4094))&&(transportFits [(14,13),(13,12),(12,26),(26,35),(16,34),(14,31),(13,30),(12,29),(2,5)] 55616471091 385970199 INP_ALL INP_ALL&&transportFits [(30,31),(18,19),(23,29),(21,27),(19,25),(18,24),(0,1)] 46892318763 46182170667 (inpA 4094) (inpA 4094)))&&((transportFits [(26,29),(12,2),(16,4),(14,23),(12,0),(4,22),(2,18),(0,17)] 835129344 352407573 INP_ALL INP_ALL&&transportFits [(4,22),(2,20),(0,18)] 357912576 352407573 INP_ALL INP_ALL)&&(transportFits [(23,22),(22,20),(20,18),(18,26),(26,35),(23,34),(22,33),(20,30),(18,27),(5,17),(4,16),(3,14),(0,12)] 62159585337 903303168 INP_ALL INP_ALL&&transportFits [(0,12),(1,13),(3,15),(4,16),(5,17)] 64356331520 64356089915 (inpA 4091) (inpA 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch6:(((transportFits [(18,19),(20,28),(19,25),(18,24),(1,0),(4,14),(1,12),(0,13)] 318767123 1863680 INP_ALL INP_ALL&&transportFits [(10,32),(6,31),(7,30),(10,28),(7,24),(6,25),(0,1),(10,20),(7,19),(6,18),(4,14),(1,13),(0,12)] 7518056448 318768339 (inpA 4091) (inpA 4094))&&(transportFits [(19,23),(13,17)] 9850880 1863680 INP_ALL INP_ALL&&transportFits [(20,33),(20,15),(15,11),(20,9),(9,8),(9,5),(15,23),(14,35),(5,3),(11,2),(11,12),(9,18),(8,30),(5,13),(3,19),(2,31)] 47244823340 41886314496 (inpA 2047) (inpA 4091)))&&((transportFits [(19,23),(13,17),(17,20),(13,11),(11,18),(8,12)] 9586944 1863680 INP_ALL INP_ALL&&transportFits [(23,22),(22,20),(20,26),(26,35),(23,34),(22,33),(20,27),(9,5),(9,4),(9,8),(8,3),(5,17),(4,16),(3,14)] 61069069880 886263040 (inpA 4093) (inpA 4093))&&(transportFits [(23,22),(22,20),(20,26),(26,35),(23,34),(22,33),(20,27),(14,15),(8,9)] 61069299200 886263040 (inpA 4093) (inpA 4093)&&transportFits [(0,30),(1,31),(3,35),(4,34),(5,33),(21,23),(27,29)] 64356089915 64356089915 (inpA 4063) (inpA 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch7:(((transportFits [(26,25),(29,21),(26,15),(25,33),(21,19),(19,35),(17,20),(15,13),(13,32)] 647651328 47256354816 (inpA 3839) (inpA 4091)&&transportFits [(28,20),(26,14),(25,32),(22,23),(20,19),(20,17),(19,35),(17,16),(16,21),(14,13),(14,15),(13,33)] 374956032 47256354816 (inpA 3839) (inpA 4091))&&(transportFits [(26,23),(26,22),(22,34),(26,20),(26,4),(23,35),(22,29),(20,5),(5,33),(4,27),(5,17),(4,16),(3,14)] 886259712 61069066296 (inpA 3839) (inpA 4094)&&transportFits [(24,19),(23,29),(22,26),(20,28),(19,18),(18,25),(14,16),(12,13)] 903303168 920346624 (inpA 3071) (inpA 3839)))&&((transportFits [(24,28),(24,25),(28,35),(25,33),(24,32),(17,15),(17,14),(17,18),(15,22),(14,19),(0,5),(0,4),(0,1),(1,3),(0,2)] 47244820524 323747859 INP_ALL INP_ALL&&transportFits [(14,35),(20,33),(2,30),(14,23),(14,15),(12,5),(5,13),(2,19),(2,3),(0,1)] 44023582761 10117158 INP_ALL INP_ALL)&&(transportFits [(31,2),(2,23),(23,15),(15,33),(15,20),(14,35),(3,5),(5,19),(5,12),(3,13),(2,30),(0,1)] 40812306470 48318566445 INP_ALL INP_ALL&&transportFits [(14,29),(14,23),(23,16),(16,28),(4,12),(16,20),(14,24),(12,19),(0,13),(4,17),(2,25),(0,5)] 647651366 385970199 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch8:(((transportFits [(31,30),(30,32),(19,26),(23,29),(18,25),(19,24),(18,20),(1,0),(0,2)] 41449685030 38177341475 (inpA 4094) (inpA 4094)&&transportFits [(28,16),(16,10),(28,17),(22,8),(22,23),(17,7),(16,29),(14,26),(13,25),(10,5),(8,2),(7,1),(5,4),(4,35),(2,32),(1,31)] 374957462 41449840678 (inpA 4093) (inpA 4094))&&(transportFits [(23,35),(22,34),(20,32)] 56707206400 886263040 (inpA 4093) (inpA 4093)&&transportFits [(28,24),(25,22),(28,17),(25,5),(24,35),(22,15),(17,3),(15,33),(17,19),(15,18),(3,10),(10,7),(10,12),(7,0),(5,30),(5,6),(3,14),(3,4),(1,2),(0,32)] 323749075 48318566445 INP_ALL INP_ALL))&&((transportFits [(27,21),(21,9),(27,7),(27,29),(21,6),(21,23),(9,5),(7,1),(6,0),(5,3),(3,35),(1,31),(0,30)] 187433675 38177341475 (inpA 4093) (inpA 4094)&&transportFits [(17,14),(14,28),(14,23),(13,25),(13,20),(17,24),(14,22),(13,18),(1,2),(5,10),(2,7),(1,6)] 323749056 10117158 INP_ALL INP_ALL)&&(transportFits [(24,28),(24,25),(28,35),(27,34),(25,33),(24,32),(17,15),(17,14),(17,18),(16,21),(15,22),(14,19),(9,10),(6,7),(7,11),(6,8),(3,4),(0,1),(1,5),(0,2)] 64424759100 460064475 (inpA 4093) (inpA 4093)&&transportFits [(14,13),(17,33),(17,11),(15,26),(21,29),(17,25),(14,9),(17,20),(15,23),(14,19),(13,8),(11,2),(9,5),(8,1),(5,32),(1,35),(2,31),(1,3)] 47256357676 41449840678 (inpA 4093) (inpA 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch9:(((transportFits [(5,17),(4,16),(3,15)] 61083979264 61083749944 (inpA 4093) (inpA 4093)&&transportFits [(20,28),(14,26),(14,8),(8,4),(8,2),(10,18),(8,12),(4,19),(2,13)] 335545620 1863680 INP_ALL INP_ALL)&&(transportFits [(16,29),(16,4),(4,3),(4,2),(3,28),(16,23),(15,27),(14,26),(2,10),(10,21),(4,20),(3,17),(2,11)] 749914880 469878556 (inpA 4093) (inpA 4093)&&transportFits [(21,20),(20,17),(17,14),(14,11),(21,19),(21,23),(20,18),(19,9),(18,8),(17,25),(15,29),(14,24),(11,1),(9,5),(8,0),(5,31),(1,35),(0,30),(1,3),(0,2)] 11717420 38177341475 (inpA 4093) (inpA 4094)))&&((transportFits [(0,32),(1,31),(2,30),(3,35),(4,34),(5,33),(18,20),(21,23),(24,26),(27,29)] 67628433470 64356089915 (inpA 3807) (inpA 4094)&&transportFits [(28,24),(28,22),(28,20),(25,32),(24,14),(22,10),(22,23),(20,7),(14,35),(10,17),(17,6),(14,4),(6,1),(6,0),(10,18),(7,30),(6,12),(4,19),(1,31),(0,13)] 323749075 41886314496 (inpA 4031) (inpA 4091))&&(transportFits [(27,16),(16,24),(24,28),(24,4),(16,14),(14,26),(4,2),(16,21),(14,19),(4,18),(4,13),(2,25),(4,9),(2,7),(1,6)] 187433664 369188886 (inpA 4031) (inpA 4094)&&((inpA 4029)).all (fun a=>((inpA 4031)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch10:(((transportFits [(16,27),(24,4),(16,26),(16,22),(14,21),(2,18),(4,25),(2,13),(4,10),(2,9),(1,6)] 425985600 369188886 (inpA 4031) (inpA 4094)&&transportFits [(16,27),(16,24),(24,4),(16,10),(9,6),(10,25),(9,13),(6,1),(4,26),(1,14),(1,3),(1,0),(0,2)] 419432025 369188886 (inpA 4031) (inpA 4094))&&(((inpA 4029)).all (fun a=>((inpA 4031)).contains a)&&((inpA 4029)).all (fun a=>((inpA 4031)).contains a)))&&((((inpA 4029)).all (fun a=>((inpA 4031)).contains a)&&transportFits [(0,2),(6,8),(18,20),(24,26)] 511182750 460064475 (inpA 3837) (inpA 4029))&&(transportFits [(0,2),(18,20),(24,26),(30,32)] 67628433470 64356089915 (inpA 3838) (inpA 4094)&&transportFits [(26,24),(24,29),(14,16),(16,23),(14,22),(12,20),(2,0),(0,5)] 886046772 352407573 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch11:(((transportFits [(24,29),(12,17),(0,5)] 872628276 352407573 INP_ALL INP_ALL&&transportFits [(14,15),(15,23),(15,13),(14,22),(15,20),(13,21),(15,17),(14,19),(13,16),(2,3),(3,5),(2,1),(1,4)] 13844532 3727374 INP_ALL INP_ALL)&&(transportFits [(20,28),(20,23),(20,17),(14,26),(17,22),(14,4),(4,19),(2,13)] 340787220 10117120 INP_ALL INP_ALL&&transportFits [(14,29),(20,28),(14,16),(16,23),(14,5),(5,4),(5,13),(4,19)] 805503024 10117120 INP_ALL INP_ALL))&&((transportFits [(22,29),(4,5),(17,20),(16,26),(5,24),(4,18),(2,12)] 903303168 886259764 (inpA 4031) (inpA 4094)&&transportFits [(28,20),(25,32),(24,14),(22,23),(20,18),(18,35),(18,17),(17,16),(16,19),(14,12),(12,31),(12,13)] 323825664 40812306432 (inpA 4031) (inpA 4091))&&(transportFits [(16,29),(16,24),(24,28),(24,4),(16,14),(14,26),(4,2),(2,13),(16,23),(14,19),(13,25),(4,18),(2,17),(1,12)] 596520960 369188886 (inpA 4031) (inpA 4094)&&transportFits [(26,22),(22,20),(20,28),(19,24),(18,25),(0,1),(4,14),(1,13),(0,12)] 119304192 323747859 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch12:(((transportFits [(23,29),(22,26),(20,28),(19,24),(18,25),(14,16),(12,13)] 937390080 937390080 (inpA 3967) (inpA 4031)&&transportFits [(26,22),(22,20),(21,27),(20,28),(19,24),(18,25),(3,0),(0,15),(0,10),(6,7),(4,14),(3,13),(1,12),(0,8)] 255652800 460064475 (inpA 3965) (inpA 4029))&&(transportFits [(4,16),(3,15),(1,13),(0,12)] 460175040 460064475 (inpA 4093) (inpA 4093)&&transportFits [(24,26),(18,20),(6,8),(0,2)] 511182750 460064475 (inpA 4093) (inpA 4093)))&&((transportFits [(24,28),(24,25),(28,35),(27,34),(25,33),(24,32),(17,15),(17,14),(17,18),(16,21),(15,22),(14,19),(3,4),(0,1),(1,5),(0,2)] 64424755260 460062747 INP_ALL INP_ALL&&transportFits [(24,18),(24,0),(18,27),(27,35),(27,21),(21,3),(0,33),(24,32),(18,29),(21,26),(3,17),(18,15),(17,28),(15,22),(0,25),(4,14),(3,19),(0,1),(1,5),(0,2)] 47983018028 460062747 INP_ALL INP_ALL)&&(transportFits [(4,2),(2,26),(26,24),(24,34),(4,33),(0,32),(2,27),(4,16),(0,14),(2,12),(0,3)] 30534533148 352407573 INP_ALL INP_ALL&&transportFits [(17,20),(14,23),(13,19),(23,34),(20,33),(19,32),(17,28),(14,27),(13,26)] 30534533120 10117120 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch13:(((transportFits [(14,12),(12,26),(26,24),(24,35),(16,34),(14,32),(12,29),(2,0),(0,5)] 56706990132 352407573 INP_ALL INP_ALL&&transportFits [(14,35),(20,33),(14,15),(15,23),(14,5),(5,3),(5,13),(3,19)] 42949836840 10117120 INP_ALL INP_ALL)&&(transportFits [(2,4),(2,0),(2,25),(0,26),(4,28),(2,24),(14,16),(0,12),(12,22),(4,20),(2,19),(0,13)] 374956032 352407573 INP_ALL INP_ALL&&transportFits [(4,16),(1,13),(0,12)] 323825664 323747859 INP_ALL INP_ALL))&&((transportFits [(20,23),(20,19),(23,28),(20,17),(19,26),(17,24),(14,22),(13,18)] 357826560 10117120 INP_ALL INP_ALL&&transportFits [(17,14),(14,13),(13,28),(13,23),(17,26),(14,25),(13,22)] 374865920 10117120 INP_ALL INP_ALL)&&(transportFits [(23,26),(20,17),(19,14),(17,25),(14,24),(13,18)] 119275520 10117120 INP_ALL INP_ALL&&transportFits [(26,24),(24,20),(26,15),(25,33),(24,3),(20,17),(17,35),(15,5),(17,19),(15,18),(5,32),(5,13),(3,1),(2,12),(1,30)] 119304199 48318566445 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch14:(((transportFits [(24,26),(18,20),(0,2)] 374865942 323747859 INP_ALL INP_ALL&&transportFits [(23,26),(20,17),(19,14),(17,25),(14,24),(13,18),(0,5),(0,2),(0,1)] 119275527 10117158 INP_ALL INP_ALL)&&(transportFits [(4,34),(2,32),(1,31),(0,30)] 25088061440 391999511 INP_ALL INP_ALL&&transportFits [(3,4),(0,1),(4,27),(27,35),(3,24),(24,34),(1,21),(21,32),(0,18),(18,31),(4,29),(3,26),(1,23),(0,20)] 58902183936 460062747 INP_ALL INP_ALL))&&((transportFits [(4,35),(3,34),(0,32),(1,31),(22,21),(21,23),(18,20),(4,28),(3,27),(1,24),(0,25),(4,17),(3,16),(1,14),(0,13)] 57996435456 460062747 INP_ALL INP_ALL&&transportFits [(27,15),(15,23),(15,33),(27,22),(23,35),(23,26),(22,14),(15,32),(17,28),(15,20),(14,34)] 56720834560 65431388160 INP_ALL INP_ALL)&&(transportFits [(14,29),(14,12),(14,25),(16,26),(12,28),(14,24),(16,23),(14,4),(12,20),(4,19),(2,17),(0,13)] 647651328 352407573 INP_ALL INP_ALL&&transportFits [(4,35),(0,32),(1,31),(22,23),(18,20),(4,28),(1,24),(0,25),(4,17),(1,14),(0,13)] 40812306432 323747859 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch15:(((transportFits [(4,1),(1,24),(24,34),(0,18),(18,32),(4,31),(1,26),(0,20)] 23997186048 323747859 INP_ALL INP_ALL&&transportFits [(14,2),(14,15),(2,21),(21,29),(20,28),(2,3),(2,13),(13,19),(15,25),(14,23),(13,1),(3,22),(2,17),(1,16)] 852172800 3727374 INP_ALL INP_ALL)&&(transportFits [(27,24),(27,9),(27,21),(25,33),(24,3),(21,7),(21,23),(3,35),(9,5),(9,18),(7,30),(5,0),(5,6),(3,19),(0,31),(0,1)] 187433675 46182170667 INP_ALL INP_ALL&&transportFits [(24,18),(18,6),(18,27),(6,35),(27,21),(18,3),(0,9),(24,33),(9,32),(21,31),(3,29),(18,26),(6,28),(9,22),(0,4),(6,10),(10,17),(9,15),(0,14),(6,13),(4,25),(4,5),(3,19),(0,1),(1,7),(0,2)] 50164064302 460064475 INP_ALL INP_ALL))&&((transportFits [(4,2),(2,26),(26,24),(24,34),(4,33),(0,32),(1,31),(2,27),(4,16),(0,14),(2,12),(1,13),(0,3)] 32715571230 385970199 INP_ALL INP_ALL&&transportFits [(24,29),(12,17),(0,5)] 906190902 385970199 INP_ALL INP_ALL)&&(transportFits [(30,31),(12,13),(0,1)] 49392312366 48318566445 INP_ALL INP_ALL&&transportFits [(14,12),(12,26),(26,24),(24,35),(16,34),(14,32),(13,31),(12,29),(2,0),(0,5)] 58888028214 385970199 INP_ALL INP_ALL)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch16:(((transportFits [(0,2),(18,20),(24,26),(30,32)] 50175934510 46903590955 INP_ALL INP_ALL&&transportFits [(0,2),(6,8),(18,20),(24,26)] 511182750 460064475 INP_ALL INP_ALL)&&(transportFits [(0,13),(1,12),(3,15),(4,14),(6,7),(8,10),(18,25),(19,24),(20,28),(21,27),(22,26)] 255652800 460064475 INP_ALL INP_ALL&&transportFits [(0,12),(1,13),(3,15),(4,16)] 460175040 460064475 INP_ALL INP_ALL))&&((transportFits [(0,5),(1,2),(3,4),(6,11),(7,8),(9,10),(14,19),(15,22),(16,21),(17,18),(24,35),(25,32),(27,34),(28,33)] 64424759100 460064475 INP_ALL INP_ALL&&transportFits [(0,32),(1,31),(3,34),(4,35),(6,8),(9,10),(9,11),(13,25),(14,24),(16,27),(17,28),(18,20),(21,22),(21,23)] 57996438912 460064475 INP_ALL INP_ALL)&&(((inpA 2015)).all (fun a=>((inpA 2047)).contains a)&&((inpA 2031)).all (fun a=>((inpA 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch17:(((((inpA 2039)).all (fun a=>((inpA 4087)).contains a)&&((inpA 2043)).all (fun a=>((inpA 4091)).contains a))&&(((inpA 2045)).all (fun a=>((inpA 2047)).contains a)&&((inpA 2045)).all (fun a=>((inpA 4093)).contains a)))&&((((inpA 2045)).all (fun a=>((inpA 4093)).contains a)&&((inpA 2045)).all (fun a=>((inpA 4093)).contains a))&&(((inpA 2046)).all (fun a=>((inpA 2047)).contains a)&&((inpA 3039)).all (fun a=>((inpA 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch18:(((((inpA 3055)).all (fun a=>((inpA 4079)).contains a)&&((inpA 3063)).all (fun a=>((inpA 4087)).contains a))&&(((inpA 3067)).all (fun a=>((inpA 3071)).contains a)&&((inpA 3069)).all (fun a=>((inpA 4093)).contains a)))&&((((inpA 3069)).all (fun a=>((inpA 4093)).contains a)&&((inpA 3069)).all (fun a=>((inpA 4093)).contains a))&&(((inpA 3069)).all (fun a=>((inpA 4093)).contains a)&&((inpA 3070)).all (fun a=>((inpA 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch19:(((((inpA 3551)).all (fun a=>((inpA 3583)).contains a)&&((inpA 3567)).all (fun a=>((inpA 3583)).contains a))&&(((inpA 3575)).all (fun a=>((inpA 3583)).contains a)&&((inpA 3579)).all (fun a=>((inpA 4091)).contains a)))&&((((inpA 3581)).all (fun a=>((inpA 4093)).contains a)&&((inpA 3581)).all (fun a=>((inpA 4093)).contains a))&&(((inpA 3581)).all (fun a=>((inpA 4093)).contains a)&&((inpA 3581)).all (fun a=>((inpA 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch20:(((((inpA 3581)).all (fun a=>((inpA 4093)).contains a)&&((inpA 3582)).all (fun a=>((inpA 3583)).contains a))&&(((inpA 3823)).all (fun a=>((inpA 3839)).contains a)&&((inpA 3831)).all (fun a=>((inpA 4087)).contains a)))&&((((inpA 3835)).all (fun a=>((inpA 3839)).contains a)&&((inpA 3935)).all (fun a=>((inpA 4063)).contains a))&&(((inpA 3951)).all (fun a=>((inpA 3967)).contains a)&&((inpA 3959)).all (fun a=>((inpA 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch21:(((((inpA 3963)).all (fun a=>((inpA 3967)).contains a)&&((inpA 3966)).all (fun a=>((inpA 4094)).contains a))&&(((inpA 3999)).all (fun a=>((inpA 4063)).contains a)&&((inpA 4015)).all (fun a=>((inpA 4079)).contains a)))&&((((inpA 4023)).all (fun a=>((inpA 4031)).contains a)&&((inpA 4027)).all (fun a=>((inpA 4031)).contains a))&&(((inpA 4030)).all (fun a=>((inpA 4094)).contains a)&&!isGoalW 16409575399 IM4095)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0:r0.all (f0 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2:r2.all (f2 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:r5.all (f5 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:r6.all (f6 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:r8.all (f8 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o10:r10.all (f10 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o14:r14.all (f14 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j21_0:(r21.take 13).all (f21 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j21_1:(r21.drop 13).all (f21 8)=true:=by decide +kernel
lemma o21:r21.all (f21 8)=true:=all_first r21 (f21 8) 13 j21_0 j21_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o24:r24.all (f24 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o26:r26.all (f26 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o27:r27.all (f27 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o29:r29.all (f29 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j32_0:(r32.take 1).all (f32 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j32_1:((r32.drop 1).take 1).all (f32 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j32_2:((r32.drop 2).take 1).all (f32 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j32_3:((r32.drop 3).take 1).all (f32 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j32_4:(r32.drop 4).all (f32 10)=true:=by decide +kernel
lemma o32:r32.all (f32 10)=true:=all_first r32 (f32 10) 1 j32_0 (all_next r32 (f32 10) 1 1 j32_1 (all_next r32 (f32 10) 2 1 j32_2 (all_next r32 (f32 10) 3 1 j32_3 j32_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o35:r35.all (f35 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o39:r39.all (f39 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o41:r41.all (f41 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o43:r43.all (f43 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o45:r45.all (f45 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o49:r49.all (f49 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o51:r51.all (f51 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o52:r52.all (f52 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o56:r56.all (f56 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o58:r58.all (f58 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o60:r60.all (f60 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o62:r62.all (f62 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o65:r65.all (f65 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o67:r67.all (f67 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o69:r69.all (f69 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o72:r72.all (f72 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o73:r73.all (f73 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o76:r76.all (f76 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o78:r78.all (f78 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o80:r80.all (f80 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o82:r82.all (f82 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o85:r85.all (f85 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o86:r86.all (f86 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o89:r89.all (f89 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o96:r96.all (f96 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o100:r100.all (f100 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o104:r104.all (f104 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o107:r107.all (f107 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o111:r111.all (f111 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o116:r116.all (f116 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o119:r119.all (f119 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o123:r123.all (f123 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o126:r126.all (f126 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o134:r134.all (f134 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o139:r139.all (f139 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o142:r142.all (f142 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o149:r149.all (f149 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o152:r152.all (f152 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o158:r158.all (f158 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o162:r162.all (f162 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o163:r163.all (f163 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o172:r172.all (f172 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o174:r174.all (f174 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o180:r180.all (f180 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2045:(let inpw:=IM2045;if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 inpw then !noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9853285 (sumC inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3069:(let inpw:=IM3069;if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9587044 13 inpw then !noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9587044 (sumC inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3581:(let inpw:=IM3581;if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566757 13 inpw then !noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 613566757 (sumC inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4093:(let inpw:=IM4093;if okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272421 13 inpw then !noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 13 0 (Nat.sub 39268272421 (sumC inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_0:(KM4095.take 16).all (fun s=>!noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue35 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_1:(KM4095.drop 16).all (fun s=>!noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue35 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma oM4095:KM4095.all (fun s=>!noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue35 12 s.ls s.pz s.ws)=true:=all_first KM4095 (fun s=>!noptF 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff packedValue35 12 s.ls s.pz s.ws) 16 jM4095_0 jM4095_1
lemma s0:SubRefuteFrom 61069066296 (inpA 4094) 5:=prove_submatA c0 ball_nil o0
lemma s1:SubRefuteFrom 886259712 (inpA 4091) 5:=mapBound (k:=5) (k':=5) (M':=61069066296) (A':=(inpA 4094)) [(26,23),(26,22),(26,20),(26,27),(23,35),(22,34),(20,33),(5,17),(4,16),(3,14)] (boolAndL (boolAnd40 mBatch0)) (by decide) s0
lemma s2:SubRefuteFrom 1022607360 (inpA 4091) 6:=prove_submatA c2 (bc s1 ball_nil) o2
lemma s3:SubRefuteFrom 61083746360 (inpA 3583) 6:=mapBound (k:=6) (k':=6) (M':=1022607360) (A':=(inpA 4091)) [(29,26),(23,20),(23,14),(26,35),(23,27),(21,15),(20,34),(17,33),(14,5),(15,4),(14,3),(5,28),(4,22),(3,16)] (boolAndR (boolAnd40 mBatch0)) (by decide) s2
lemma s4:SubRefuteFrom 61069066296 (inpA 3583) 5:=mapBound (k:=5) (k':=5) (M':=61069066296) (A':=(inpA 4094)) [(29,34),(5,33),(4,27)] (boolAndL (boolAnd41 mBatch0)) (by decide) s0
lemma s5:SubRefuteFrom 63265308730 (inpA 3583) 8:=prove_submatA c5 (bc s3 (bc s4 ball_nil)) o5
lemma s6:SubRefuteFrom 1863680 INP_ALL 3:=prove_submatA c6 ball_nil o6
lemma s7:SubRefuteFrom 1597446 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(14,19),(2,18),(1,12)] (boolAndR (boolAnd41 mBatch0)) (by decide) s6
lemma s8:SubRefuteFrom 3727374 INP_ALL 4:=prove_submatA c8 (bc s7 ball_nil) o8
lemma s9:SubRefuteFrom 187432971 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=3727374) (A':=INP_ALL) [(21,20),(21,15),(20,27),(19,14),(15,25),(14,24),(13,18),(0,2),(0,1)] (boolAndL (boolAnd42 mBatch0)) (by decide) s8
lemma s10:SubRefuteFrom 732692523 INP_ALL 5:=prove_submatA c10 (bc s9 ball_nil) o10
lemma s11:SubRefuteFrom 45812809770 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=732692523) (A':=INP_ALL) [(24,35),(23,27),(18,33),(5,25),(3,19),(0,31)] (boolAndR (boolAnd42 mBatch0)) (by decide) s10
lemma s12:SubRefuteFrom 44722028585 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=732692523) (A':=INP_ALL) [(24,18),(27,21),(18,35),(24,3),(21,29),(21,23),(3,33),(18,5),(5,25),(3,19),(0,30),(0,1)] (boolAndL (boolAnd43 mBatch0)) (by decide) s10
lemma s13:SubRefuteFrom 45108166698 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=3727374) (A':=INP_ALL) [(14,20),(14,2),(2,15),(20,35),(15,33),(14,31),(2,23),(2,13),(3,19),(2,5)] (boolAndR (boolAnd43 mBatch0)) (by decide) s8
lemma s14:SubRefuteFrom 46182170667 INP_ALL 5:=prove_submatA c14 (bc s13 ball_nil) o14
lemma s15:SubRefuteFrom 11998593035 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=46182170667) (A':=INP_ALL) [(27,18),(30,0),(27,21),(21,33),(18,3),(21,25),(21,23),(3,35),(18,5),(5,24),(3,19),(0,31),(0,1)] (boolAndL (boolAnd40 mBatch1)) (by decide) s14
lemma s16:SubRefuteFrom 46892318763 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=46182170667) (A':=INP_ALL) [(30,31),(18,19),(23,29),(21,27),(19,25),(18,24),(0,1)] (boolAndR (boolAnd40 mBatch1)) (by decide) s14
lemma s17:SubRefuteFrom 38177341475 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=46182170667) (A':=INP_ALL) [(29,21),(21,33),(21,25),(19,35),(5,18),(3,24),(1,30)] (boolAndL (boolAnd41 mBatch1)) (by decide) s14
lemma s18:SubRefuteFrom 46903590912 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=732692523) (A':=INP_ALL) [(3,5),(27,29),(21,23),(5,35),(3,33),(1,31),(0,30)] (boolAndR (boolAnd41 mBatch1)) (by decide) s10
lemma s19:SubRefuteFrom 44711280681 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=3727374) (A':=INP_ALL) [(14,21),(2,3),(21,35),(20,33),(3,30),(15,29),(14,27),(2,24),(2,13),(3,19),(2,5),(0,1)] (boolAndL (boolAnd42 mBatch1)) (by decide) s8
lemma s20:SubRefuteFrom 38177341440 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=3727374) (A':=INP_ALL) [(2,1),(3,21),(1,20),(3,19),(2,15),(21,35),(20,31),(19,14),(1,13),(15,30),(14,29),(13,25),(3,24),(2,23),(1,18)] (boolAndR (boolAnd42 mBatch1)) (by decide) s8
lemma s21:SubRefuteFrom 46903590955 INP_ALL 8:=by
 apply prove_submatA c21 (bc s11 (bc s12 (bc s15 (bc s10 (bc s16 (bc s14 (bc s17 (bc s18 (bc s9 (bc s19 (bc s20 (bc s13 ball_nil))))))))))))
 rw [rEq21]
 exact o21
lemma s22:SubRefuteFrom 46903767040 INP_ALL 8:=mapBound (k:=8) (k':=8) (M':=46903590955) (A':=INP_ALL) [(5,17),(3,15),(1,13),(0,12)] (boolAndL (boolAnd43 mBatch1)) (by decide) s21
lemma s23:SubRefuteFrom 46903590955 (inpA 3583) 8:=mapBound (k:=8) (k':=8) (M':=46903767040) (A':=INP_ALL) [(0,12),(1,13),(3,15),(5,17)] (boolAndR (boolAnd43 mBatch1)) (by decide) s22
lemma s24:SubRefuteFrom 10117120 INP_ALL 3:=prove_submatA c24 ball_nil o24
lemma s25:SubRefuteFrom 323747840 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(17,14),(14,28),(14,23),(13,25),(13,20),(17,24),(14,22),(13,18)] (boolAndL (boolAnd40 mBatch2)) (by decide) s24
lemma s26:SubRefuteFrom 323747859 INP_ALL 5:=prove_submatA c26 (bc s25 ball_nil) o26
lemma s27:SubRefuteFrom 460062747 INP_ALL 6:=prove_submatA c27 (bc s26 (bc s9 ball_nil)) o27
lemma s28:SubRefuteFrom 352321557 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(20,23),(23,28),(20,26),(19,24),(4,2),(4,14),(2,17),(0,13)] (boolAndR (boolAnd40 mBatch2)) (by decide) s24
lemma s29:SubRefuteFrom 352407573 INP_ALL 5:=prove_submatA c29 (bc s28 ball_nil) o29
lemma s30:SubRefuteFrom 27269529600 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(4,2),(2,0),(0,26),(26,34),(4,16),(2,14),(0,12),(16,33),(14,30),(12,27),(4,22),(2,21),(0,18)] (boolAndL (boolAnd41 mBatch2)) (by decide) s29
lemma s31:SubRefuteFrom 27262976025 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(4,2),(2,0),(0,26),(26,34),(4,33),(2,30),(0,27),(4,16),(2,14),(2,3),(0,12)] (boolAndR (boolAnd41 mBatch2)) (by decide) s29
lemma s32:SubRefuteFrom 64356089915 (inpA 3583) 10:=by
 apply prove_submatA c32 (bc s5 (bc s23 (bc s3 (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s27)) (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s30)) (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s31)) ball_nil))))))
 rw [rEq32]
 exact o32
lemma s33:SubRefuteFrom 64356089915 (inpA 2047) 10:=mapBound (k:=10) (k':=10) (M':=64356089915) (A':=(inpA 3583)) [(0,30),(1,31),(3,35),(4,34),(5,33),(21,23),(27,29)] (boolAndL (boolAnd42 mBatch2)) (by decide) s32
lemma s34:SubRefuteFrom 47244820480 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(14,13),(13,35),(17,33),(14,32),(17,20),(13,23),(14,19),(13,15)] (boolAndR (boolAnd42 mBatch2)) (by decide) s24
lemma s35:SubRefuteFrom 47256354816 (inpA 4091) 6:=prove_submatA c35 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s34)) ball_nil) o35
lemma s36:SubRefuteFrom 647651328 (inpA 4087) 6:=mapBound (k:=6) (k':=6) (M':=47256354816) (A':=(inpA 4091)) [(26,25),(29,21),(26,23),(25,20),(23,15),(21,19),(20,17),(19,14),(17,33),(15,13),(14,35),(13,32)] (boolAndL (boolAnd43 mBatch2)) (by decide) s35
lemma s37:SubRefuteFrom 374956032 (inpA 4087) 6:=mapBound (k:=6) (k':=6) (M':=47256354816) (A':=(inpA 4091)) [(28,26),(28,33),(26,35),(25,32),(22,15),(15,19),(15,17),(19,14),(17,16),(16,21),(15,13),(14,23),(13,20)] (boolAndR (boolAnd43 mBatch2)) (by decide) s35
lemma s38:SubRefuteFrom 886259712 (inpA 4087) 5:=mapBound (k:=5) (k':=5) (M':=61069066296) (A':=(inpA 4094)) [(23,22),(22,34),(23,33),(23,20),(26,35),(23,4),(22,3),(20,5),(5,28),(4,27),(3,29),(5,17),(4,16),(3,14)] (boolAndL (boolAnd40 mBatch3)) (by decide) s0
lemma s39:SubRefuteFrom 920346624 (inpA 4087) 8:=prove_submatA c39 (bc s36 (bc s37 (bc s38 ball_nil))) o39
lemma s40:SubRefuteFrom 903303168 (inpA 4079) 8:=mapBound (k:=8) (k':=8) (M':=920346624) (A':=(inpA 4087)) [(24,19),(23,29),(22,26),(20,28),(19,18),(18,25),(14,16),(12,13)] (boolAndR (boolAnd40 mBatch3)) (by decide) s39
lemma s41:SubRefuteFrom 486658077 (inpA 4094) 6:=prove_submatA c41 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s29)) ball_nil) o41
lemma s42:SubRefuteFrom 971243577 (inpA 4094) 6:=mapBound (k:=6) (k':=6) (M':=486658077) (A':=(inpA 4094)) [(26,29),(14,16),(14,15),(16,23),(15,22),(14,21),(12,18),(2,5)] (boolAndL (boolAnd41 mBatch3)) (by decide) s41
lemma s43:SubRefuteFrom 61083746360 (inpA 4094) 6:=prove_submatA c43 (bc s0 ball_nil) o43
lemma s44:SubRefuteFrom 369098774 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(20,28),(19,26),(18,25),(4,14),(2,13),(1,12)] (boolAndR (boolAnd41 mBatch3)) (by decide) s6
lemma s45:SubRefuteFrom 369188886 (inpA 4094) 5:=prove_submatA c45 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s44)) ball_nil) o45
lemma s46:SubRefuteFrom 44034162729 (inpA 4094) 5:=mapBound (k:=5) (k':=5) (M':=369188886) (A':=(inpA 4094)) [(26,28),(28,35),(26,33),(25,30),(14,16),(16,23),(14,21),(13,18),(2,5),(2,4),(2,3),(0,1)] (boolAndL (boolAnd42 mBatch3)) (by decide) s45
lemma s47:SubRefuteFrom 53435433009 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(14,12),(12,26),(26,35),(16,34),(14,30),(12,29),(2,5)] (boolAndR (boolAnd42 mBatch3)) (by decide) s29
lemma s48:SubRefuteFrom 838860850 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(19,20),(20,29),(19,28),(18,25),(5,4),(5,13),(4,14),(1,12)] (boolAndL (boolAnd43 mBatch3)) (by decide) s6
lemma s49:SubRefuteFrom 851968050 (inpA 4094) 5:=prove_submatA c49 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s48)) ball_nil) o49
lemma s50:SubRefuteFrom 44711280681 (inpA 4094) 5:=mapBound (k:=5) (k':=5) (M':=851968050) (A':=(inpA 4094)) [(29,28),(29,25),(29,23),(28,35),(25,33),(23,30),(22,27),(19,24),(3,4),(0,1)] (boolAndR (boolAnd43 mBatch3)) (by decide) s49
lemma s51:SubRefuteFrom 62174527545 (inpA 4094) 8:=prove_submatA c51 (bc s42 (bc s43 (bc s46 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s31)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s47)) (bc s50 ball_nil)))))) o51
lemma s52:SubRefuteFrom 988282938 (inpA 4094) 6:=prove_submatA c52 (bc s49 ball_nil) o52
lemma s53:SubRefuteFrom 62292230202 (inpA 4094) 6:=mapBound (k:=6) (k':=6) (M':=988282938) (A':=(inpA 4094)) [(27,28),(29,35),(28,34),(27,33),(25,31),(21,22),(3,4)] (boolAndL (boolAnd40 mBatch4)) (by decide) s52
lemma s54:SubRefuteFrom 54525952050 (inpA 4094) 5:=mapBound (k:=5) (k':=5) (M':=369188886) (A':=(inpA 4094)) [(14,13),(13,26),(26,35),(16,34),(14,31),(13,29),(2,5)] (boolAndR (boolAnd40 mBatch4)) (by decide) s45
lemma s55:SubRefuteFrom 45801799722 (inpA 4094) 5:=mapBound (k:=5) (k':=5) (M':=369188886) (A':=(inpA 4094)) [(26,28),(28,35),(25,16),(26,33),(25,13),(16,31),(14,29),(13,27),(2,5),(2,4),(2,3)] (boolAndL (boolAnd41 mBatch4)) (by decide) s45
lemma s56:SubRefuteFrom 63265308730 (inpA 4094) 8:=prove_submatA c56 (bc s53 (bc s52 (bc s54 (bc s0 (bc s55 ball_nil))))) o56
lemma s57:SubRefuteFrom 3272343552 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(18,20),(12,14),(20,31),(18,13),(14,30),(13,25),(12,24)] (boolAndR (boolAnd41 mBatch4)) (by decide) s6
lemma s58:SubRefuteFrom 38177341475 (inpA 4094) 6:=prove_submatA c58 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s57)) ball_nil) o58
lemma s59:SubRefuteFrom 834928689 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(26,29),(14,16),(16,23),(14,22),(12,18),(2,5)] (boolAndL (boolAnd42 mBatch4)) (by decide) s29
lemma s60:SubRefuteFrom 55629840435 (inpA 4094) 8:=prove_submatA c60 (bc s58 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s26)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s59)) (bc s54 (bc s49 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s47)) ball_nil)))))) o60
lemma s61:SubRefuteFrom 46903590955 (inpA 4094) 8:=mapBound (k:=8) (k':=8) (M':=46903767040) (A':=INP_ALL) [(0,12),(1,13),(3,15),(5,17)] (boolAndR (boolAnd42 mBatch4)) (by decide) s22
lemma s62:SubRefuteFrom 385970199 INP_ALL 6:=prove_submatA c62 (bc s29 ball_nil) o62
lemma s63:SubRefuteFrom 29444014107 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=385970199) (A':=INP_ALL) [(4,2),(2,1),(1,0),(0,26),(26,34),(4,33),(2,31),(1,30),(0,27),(4,16),(2,14),(2,3),(1,13),(0,12)] (boolAndL (boolAnd43 mBatch4)) (by decide) s62
lemma s64:SubRefuteFrom 28360310810 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=732692523) (A':=INP_ALL) [(24,18),(18,0),(0,34),(18,25),(25,19),(25,1),(24,33),(19,31),(1,27),(19,3),(18,28),(1,22),(0,29),(3,23),(1,5),(0,4)] (boolAndR (boolAnd43 mBatch4)) (by decide) s10
lemma s65:SubRefuteFrom 10117158 INP_ALL 4:=prove_submatA c65 (bc s24 ball_nil) o65
lemma s66:SubRefuteFrom 20719861779 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=10117158) (A':=INP_ALL) [(5,17),(17,20),(2,14),(23,34),(20,31),(5,30),(17,28),(14,25),(2,24),(5,4),(4,19),(2,0),(0,13)] (boolAndL (boolAnd40 mBatch5)) (by decide) s65
lemma s67:SubRefuteFrom 29451091995 (inpA 4094) 8:=prove_submatA c67 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s63)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s27)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s26)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s31)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s64)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s66)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s9)) ball_nil))))))) o67
lemma s68:SubRefuteFrom 45108166698 (inpA 4094) 5:=mapBound (k:=5) (k':=5) (M':=851968050) (A':=(inpA 4094)) [(29,35),(28,33),(25,31),(21,22),(3,4)] (boolAndR (boolAnd40 mBatch5)) (by decide) s49
lemma s69:SubRefuteFrom 46182170667 (inpA 4094) 6:=prove_submatA c69 (bc s46 (bc s68 ball_nil)) o69
lemma s70:SubRefuteFrom 55616471091 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=385970199) (A':=INP_ALL) [(14,13),(13,12),(12,26),(26,35),(16,34),(14,31),(13,30),(12,29),(2,5)] (boolAndL (boolAnd41 mBatch5)) (by decide) s62
lemma s71:SubRefuteFrom 46892318763 (inpA 4094) 6:=mapBound (k:=6) (k':=6) (M':=46182170667) (A':=(inpA 4094)) [(30,31),(18,19),(23,29),(21,27),(19,25),(18,24),(0,1)] (boolAndR (boolAnd41 mBatch5)) (by decide) s69
lemma s72:SubRefuteFrom 63250104378 (inpA 4094) 6:=prove_submatA c72 (bc s55 (bc s0 ball_nil)) o72
lemma s73:SubRefuteFrom 869007411 INP_ALL 6:=prove_submatA c73 (bc s59 (bc s26 ball_nil)) o73
lemma s74:SubRefuteFrom 835129344 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(26,29),(12,2),(16,4),(14,23),(12,0),(4,22),(2,18),(0,17)] (boolAndL (boolAnd42 mBatch5)) (by decide) s29
lemma s75:SubRefuteFrom 357912576 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(4,22),(2,20),(0,18)] (boolAndR (boolAnd42 mBatch5)) (by decide) s29
lemma s76:SubRefuteFrom 903303168 INP_ALL 6:=prove_submatA c76 (bc s74 (bc s75 ball_nil)) o76
lemma s77:SubRefuteFrom 62159585337 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=903303168) (A':=INP_ALL) [(23,22),(22,20),(20,18),(18,26),(26,35),(23,34),(22,33),(20,30),(18,27),(5,17),(4,16),(3,14),(0,12)] (boolAndL (boolAnd43 mBatch5)) (by decide) s76
lemma s78:SubRefuteFrom 64356089915 (inpA 4094) 10:=by
 apply prove_submatA c78 (bc s51 (bc s56 (bc s60 (bc s61 (bc s67 (bc s69 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s70)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s63)) (bc s71 (bc s72 (bc s52 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s73)) (bc s42 (bc s53 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s77)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s27)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s59)) ball_nil)))))))))))))))))
 rw [rEq78]
 exact o78
lemma s79:SubRefuteFrom 64356331520 (inpA 4091) 10:=mapBound (k:=10) (k':=10) (M':=64356089915) (A':=(inpA 4094)) [(0,12),(1,13),(3,15),(4,16),(5,17)] (boolAndR (boolAnd43 mBatch5)) (by decide) s78
lemma s80:SubRefuteFrom 40812306432 (inpA 4091) 6:=prove_submatA c80 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s24)) ball_nil) o80
lemma s81:SubRefuteFrom 318767123 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(18,19),(20,28),(19,25),(18,24),(1,0),(4,14),(1,12),(0,13)] (boolAndL (boolAnd40 mBatch6)) (by decide) s6
lemma s82:SubRefuteFrom 318768339 (inpA 4094) 5:=prove_submatA c82 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s81)) ball_nil) o82
lemma s83:SubRefuteFrom 7518056448 (inpA 4091) 5:=mapBound (k:=5) (k':=5) (M':=318768339) (A':=(inpA 4094)) [(10,32),(6,31),(7,30),(10,28),(7,24),(6,25),(0,1),(10,20),(7,19),(6,18),(4,14),(1,13),(0,12)] (boolAndR (boolAnd40 mBatch6)) (by decide) s82
lemma s84:SubRefuteFrom 9850880 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(19,23),(13,17)] (boolAndL (boolAnd41 mBatch6)) (by decide) s6
lemma s85:SubRefuteFrom 39738298368 (inpA 4091) 5:=prove_submatA c85 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s84)) ball_nil) o85
lemma s86:SubRefuteFrom 41886314496 (inpA 4091) 7:=prove_submatA c86 (bc s80 (bc s83 (bc s85 ball_nil))) o86
lemma s87:SubRefuteFrom 47244823340 (inpA 2047) 7:=mapBound (k:=7) (k':=7) (M':=41886314496) (A':=(inpA 4091)) [(20,33),(20,15),(15,11),(20,9),(9,8),(9,5),(15,23),(14,35),(5,3),(11,2),(11,12),(9,18),(8,30),(5,13),(3,19),(2,31)] (boolAndR (boolAnd41 mBatch6)) (by decide) s86
lemma s88:SubRefuteFrom 9586944 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(19,23),(13,17),(17,20),(13,11),(11,18),(8,12)] (boolAndL (boolAnd42 mBatch6)) (by decide) s6
lemma s89:SubRefuteFrom 886263040 (inpA 4093) 7:=prove_submatA c89 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s88)) ball_nil) o89
lemma s90:SubRefuteFrom 61069069880 (inpA 4093) 7:=mapBound (k:=7) (k':=7) (M':=886263040) (A':=(inpA 4093)) [(23,22),(22,20),(20,26),(26,35),(23,34),(22,33),(20,27),(9,5),(9,4),(9,8),(8,3),(5,17),(4,16),(3,14)] (boolAndR (boolAnd42 mBatch6)) (by decide) s89
lemma s91:SubRefuteFrom 61069299200 (inpA 4093) 7:=mapBound (k:=7) (k':=7) (M':=886263040) (A':=(inpA 4093)) [(23,22),(22,20),(20,26),(26,35),(23,34),(22,33),(20,27),(14,15),(8,9)] (boolAndL (boolAnd43 mBatch6)) (by decide) s89
lemma s92:SubRefuteFrom 64356089915 (inpA 4063) 10:=mapBound (k:=10) (k':=10) (M':=64356089915) (A':=(inpA 4094)) [(0,30),(1,31),(3,35),(4,34),(5,33),(21,23),(27,29)] (boolAndR (boolAnd43 mBatch6)) (by decide) s78
lemma s93:SubRefuteFrom 647651328 (inpA 3839) 6:=mapBound (k:=6) (k':=6) (M':=47256354816) (A':=(inpA 4091)) [(26,25),(29,21),(26,15),(25,33),(21,19),(19,35),(17,20),(15,13),(13,32)] (boolAndL (boolAnd40 mBatch7)) (by decide) s35
lemma s94:SubRefuteFrom 374956032 (inpA 3839) 6:=mapBound (k:=6) (k':=6) (M':=47256354816) (A':=(inpA 4091)) [(28,20),(26,14),(25,32),(22,23),(20,19),(20,17),(19,35),(17,16),(16,21),(14,13),(14,15),(13,33)] (boolAndR (boolAnd40 mBatch7)) (by decide) s35
lemma s95:SubRefuteFrom 886259712 (inpA 3839) 5:=mapBound (k:=5) (k':=5) (M':=61069066296) (A':=(inpA 4094)) [(26,23),(26,22),(22,34),(26,20),(26,4),(23,35),(22,29),(20,5),(5,33),(4,27),(5,17),(4,16),(3,14)] (boolAndL (boolAnd41 mBatch7)) (by decide) s0
lemma s96:SubRefuteFrom 920346624 (inpA 3839) 8:=prove_submatA c96 (bc s93 (bc s94 (bc s95 ball_nil))) o96
lemma s97:SubRefuteFrom 903303168 (inpA 3071) 8:=mapBound (k:=8) (k':=8) (M':=920346624) (A':=(inpA 3839)) [(24,19),(23,29),(22,26),(20,28),(19,18),(18,25),(14,16),(12,13)] (boolAndR (boolAnd41 mBatch7)) (by decide) s96
lemma s98:SubRefuteFrom 47244820524 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=323747859) (A':=INP_ALL) [(24,28),(24,25),(28,35),(25,33),(24,32),(17,15),(17,14),(17,18),(15,22),(14,19),(0,5),(0,4),(0,1),(1,3),(0,2)] (boolAndL (boolAnd42 mBatch7)) (by decide) s26
lemma s99:SubRefuteFrom 44023582761 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=10117158) (A':=INP_ALL) [(14,35),(20,33),(2,30),(14,23),(14,15),(12,5),(5,13),(2,19),(2,3),(0,1)] (boolAndR (boolAnd42 mBatch7)) (by decide) s65
lemma s100:SubRefuteFrom 48318566445 INP_ALL 6:=prove_submatA c100 (bc s98 (bc s99 ball_nil)) o100
lemma s101:SubRefuteFrom 40812306470 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=48318566445) (A':=INP_ALL) [(31,2),(2,23),(23,15),(15,33),(15,20),(14,35),(3,5),(5,19),(5,12),(3,13),(2,30),(0,1)] (boolAndL (boolAnd43 mBatch7)) (by decide) s100
lemma s102:SubRefuteFrom 647651366 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=385970199) (A':=INP_ALL) [(14,29),(14,23),(23,16),(16,28),(4,12),(16,20),(14,24),(12,19),(0,13),(4,17),(2,25),(0,5)] (boolAndR (boolAnd43 mBatch7)) (by decide) s62
lemma s103:SubRefuteFrom 41449685030 (inpA 4094) 6:=mapBound (k:=6) (k':=6) (M':=38177341475) (A':=(inpA 4094)) [(31,30),(30,32),(19,26),(23,29),(18,25),(19,24),(18,20),(1,0),(0,2)] (boolAndL (boolAnd40 mBatch8)) (by decide) s58
lemma s104:SubRefuteFrom 41449840678 (inpA 4094) 8:=prove_submatA c104 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s101)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s102)) (bc s103 ball_nil))) o104
lemma s105:SubRefuteFrom 374957462 (inpA 4093) 8:=mapBound (k:=8) (k':=8) (M':=41449840678) (A':=(inpA 4094)) [(28,16),(16,10),(28,17),(22,8),(22,23),(17,7),(16,29),(14,26),(13,25),(10,5),(8,2),(7,1),(5,4),(4,35),(2,32),(1,31)] (boolAndR (boolAnd40 mBatch8)) (by decide) s104
lemma s106:SubRefuteFrom 56707206400 (inpA 4093) 7:=mapBound (k:=7) (k':=7) (M':=886263040) (A':=(inpA 4093)) [(23,35),(22,34),(20,32)] (boolAndL (boolAnd41 mBatch8)) (by decide) s89
lemma s107:SubRefuteFrom 61083749944 (inpA 4093) 8:=prove_submatA c107 (bc s90 ball_nil) o107
lemma s108:SubRefuteFrom 323749075 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=48318566445) (A':=INP_ALL) [(28,24),(25,22),(28,17),(25,5),(24,35),(22,15),(17,3),(15,33),(17,19),(15,18),(3,10),(10,7),(10,12),(7,0),(5,30),(5,6),(3,14),(3,4),(1,2),(0,32)] (boolAndR (boolAnd41 mBatch8)) (by decide) s100
lemma s109:SubRefuteFrom 187433675 (inpA 4093) 6:=mapBound (k:=6) (k':=6) (M':=38177341475) (A':=(inpA 4094)) [(27,21),(21,9),(27,7),(27,29),(21,6),(21,23),(9,5),(7,1),(6,0),(5,3),(3,35),(1,31),(0,30)] (boolAndL (boolAnd42 mBatch8)) (by decide) s58
lemma s110:SubRefuteFrom 323749056 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=10117158) (A':=INP_ALL) [(17,14),(14,28),(14,23),(13,25),(13,20),(17,24),(14,22),(13,18),(1,2),(5,10),(2,7),(1,6)] (boolAndR (boolAnd42 mBatch8)) (by decide) s65
lemma s111:SubRefuteFrom 460064475 (inpA 4093) 8:=prove_submatA c111 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s108)) (bc s109 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s110)) ball_nil))) o111
lemma s112:SubRefuteFrom 64424759100 (inpA 4093) 8:=mapBound (k:=8) (k':=8) (M':=460064475) (A':=(inpA 4093)) [(24,28),(24,25),(28,35),(27,34),(25,33),(24,32),(17,15),(17,14),(17,18),(16,21),(15,22),(14,19),(9,10),(6,7),(7,11),(6,8),(3,4),(0,1),(1,5),(0,2)] (boolAndL (boolAnd43 mBatch8)) (by decide) s111
lemma s113:SubRefuteFrom 47256357676 (inpA 4093) 8:=mapBound (k:=8) (k':=8) (M':=41449840678) (A':=(inpA 4094)) [(14,13),(17,33),(17,11),(15,26),(21,29),(17,25),(14,9),(17,20),(15,23),(14,19),(13,8),(11,2),(9,5),(8,1),(5,32),(1,35),(2,31),(1,3)] (boolAndR (boolAnd43 mBatch8)) (by decide) s104
lemma s114:SubRefuteFrom 61083979264 (inpA 4093) 8:=mapBound (k:=8) (k':=8) (M':=61083749944) (A':=(inpA 4093)) [(5,17),(4,16),(3,15)] (boolAndL (boolAnd40 mBatch9)) (by decide) s107
lemma s115:SubRefuteFrom 335545620 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=1863680) (A':=INP_ALL) [(20,28),(14,26),(14,8),(8,4),(8,2),(10,18),(8,12),(4,19),(2,13)] (boolAndR (boolAnd40 mBatch9)) (by decide) s6
lemma s116:SubRefuteFrom 469878556 (inpA 4093) 6:=prove_submatA c116 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s115)) ball_nil) o116
lemma s117:SubRefuteFrom 749914880 (inpA 4093) 6:=mapBound (k:=6) (k':=6) (M':=469878556) (A':=(inpA 4093)) [(16,29),(16,4),(4,3),(4,2),(3,28),(16,23),(15,27),(14,26),(2,10),(10,21),(4,20),(3,17),(2,11)] (boolAndL (boolAnd41 mBatch9)) (by decide) s116
lemma s118:SubRefuteFrom 11717420 (inpA 4093) 6:=mapBound (k:=6) (k':=6) (M':=38177341475) (A':=(inpA 4094)) [(21,20),(20,17),(17,14),(14,11),(21,19),(21,23),(20,18),(19,9),(18,8),(17,25),(15,29),(14,24),(11,1),(9,5),(8,0),(5,31),(1,35),(0,30),(1,3),(0,2)] (boolAndR (boolAnd41 mBatch9)) (by decide) s58
lemma s119:SubRefuteFrom 749914924 (inpA 4093) 8:=prove_submatA c119 (bc s117 (bc s118 ball_nil)) o119
lemma s120:SubRefuteFrom 67628433470 (inpA 3807) 10:=mapBound (k:=10) (k':=10) (M':=64356089915) (A':=(inpA 4094)) [(0,32),(1,31),(2,30),(3,35),(4,34),(5,33),(18,20),(21,23),(24,26),(27,29)] (boolAndL (boolAnd42 mBatch9)) (by decide) s78
lemma s121:SubRefuteFrom 323749075 (inpA 4031) 7:=mapBound (k:=7) (k':=7) (M':=41886314496) (A':=(inpA 4091)) [(28,24),(28,22),(28,20),(25,32),(24,14),(22,10),(22,23),(20,7),(14,35),(10,17),(17,6),(14,4),(6,1),(6,0),(10,18),(7,30),(6,12),(4,19),(1,31),(0,13)] (boolAndR (boolAnd42 mBatch9)) (by decide) s86
lemma s122:SubRefuteFrom 187433664 (inpA 4031) 5:=mapBound (k:=5) (k':=5) (M':=369188886) (A':=(inpA 4094)) [(27,16),(16,24),(24,28),(24,4),(16,14),(14,26),(4,2),(16,21),(14,19),(4,18),(4,13),(2,25),(4,9),(2,7),(1,6)] (boolAndL (boolAnd43 mBatch9)) (by decide) s45
lemma s123:SubRefuteFrom 187433675 (inpA 4029) 7:=prove_submatA c123 (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch9)) s122) ball_nil) o123
lemma s124:SubRefuteFrom 425985600 (inpA 4031) 5:=mapBound (k:=5) (k':=5) (M':=369188886) (A':=(inpA 4094)) [(16,27),(24,4),(16,26),(16,22),(14,21),(2,18),(4,25),(2,13),(4,10),(2,9),(1,6)] (boolAndL (boolAnd40 mBatch10)) (by decide) s45
lemma s125:SubRefuteFrom 419432025 (inpA 4031) 5:=mapBound (k:=5) (k':=5) (M':=369188886) (A':=(inpA 4094)) [(16,27),(16,24),(24,4),(16,10),(9,6),(10,25),(9,13),(6,1),(4,26),(1,14),(1,3),(1,0),(0,2)] (boolAndR (boolAnd40 mBatch10)) (by decide) s45
lemma s126:SubRefuteFrom 460064475 (inpA 4029) 9:=prove_submatA c126 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch10)) s121) (bc s123 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch10)) s124) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch10)) s125) ball_nil)))) o126
lemma s127:SubRefuteFrom 511182750 (inpA 3837) 9:=mapBound (k:=9) (k':=9) (M':=460064475) (A':=(inpA 4029)) [(0,2),(6,8),(18,20),(24,26)] (boolAndR (boolAnd42 mBatch10)) (by decide) s126
lemma s128:SubRefuteFrom 67628433470 (inpA 3838) 10:=mapBound (k:=10) (k':=10) (M':=64356089915) (A':=(inpA 4094)) [(0,2),(18,20),(24,26),(30,32)] (boolAndL (boolAnd43 mBatch10)) (by decide) s78
lemma s129:SubRefuteFrom 886046772 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(26,24),(24,29),(14,16),(16,23),(14,22),(12,20),(2,0),(0,5)] (boolAndR (boolAnd43 mBatch10)) (by decide) s29
lemma s130:SubRefuteFrom 872628276 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(24,29),(12,17),(0,5)] (boolAndL (boolAnd40 mBatch11)) (by decide) s29
lemma s131:SubRefuteFrom 13844532 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=3727374) (A':=INP_ALL) [(14,15),(15,23),(15,13),(14,22),(15,20),(13,21),(15,17),(14,19),(13,16),(2,3),(3,5),(2,1),(1,4)] (boolAndR (boolAnd40 mBatch11)) (by decide) s8
lemma s132:SubRefuteFrom 340787220 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(20,28),(20,23),(20,17),(14,26),(17,22),(14,4),(4,19),(2,13)] (boolAndL (boolAnd41 mBatch11)) (by decide) s24
lemma s133:SubRefuteFrom 805503024 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(14,29),(20,28),(14,16),(16,23),(14,5),(5,4),(5,13),(4,19)] (boolAndR (boolAnd41 mBatch11)) (by decide) s24
lemma s134:SubRefuteFrom 886259764 (inpA 4094) 7:=prove_submatA c134 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s129)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s130)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s131)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s132)) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s133)) ball_nil))))) o134
lemma s135:SubRefuteFrom 903303168 (inpA 4031) 7:=mapBound (k:=7) (k':=7) (M':=886259764) (A':=(inpA 4094)) [(22,29),(4,5),(17,20),(16,26),(5,24),(4,18),(2,12)] (boolAndL (boolAnd42 mBatch11)) (by decide) s134
lemma s136:SubRefuteFrom 323825664 (inpA 4031) 6:=mapBound (k:=6) (k':=6) (M':=40812306432) (A':=(inpA 4091)) [(28,20),(25,32),(24,14),(22,23),(20,18),(18,35),(18,17),(17,16),(16,19),(14,12),(12,31),(12,13)] (boolAndR (boolAnd42 mBatch11)) (by decide) s80
lemma s137:SubRefuteFrom 596520960 (inpA 4031) 5:=mapBound (k:=5) (k':=5) (M':=369188886) (A':=(inpA 4094)) [(16,29),(16,24),(24,28),(24,4),(16,14),(14,26),(4,2),(2,13),(16,23),(14,19),(13,25),(4,18),(2,17),(1,12)] (boolAndL (boolAnd43 mBatch11)) (by decide) s45
lemma s138:SubRefuteFrom 119304192 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=323747859) (A':=INP_ALL) [(26,22),(22,20),(20,28),(19,24),(18,25),(0,1),(4,14),(1,13),(0,12)] (boolAndR (boolAnd43 mBatch11)) (by decide) s26
lemma s139:SubRefuteFrom 937390080 (inpA 4031) 9:=prove_submatA c139 (bc s135 (bc s136 (bc s137 (bc (subRefuteFrom_of_full 4031 (subRefute_of_all s138)) ball_nil)))) o139
lemma s140:SubRefuteFrom 937390080 (inpA 3967) 9:=mapBound (k:=9) (k':=9) (M':=937390080) (A':=(inpA 4031)) [(23,29),(22,26),(20,28),(19,24),(18,25),(14,16),(12,13)] (boolAndL (boolAnd40 mBatch12)) (by decide) s139
lemma s141:SubRefuteFrom 255652800 (inpA 3965) 9:=mapBound (k:=9) (k':=9) (M':=460064475) (A':=(inpA 4029)) [(26,22),(22,20),(21,27),(20,28),(19,24),(18,25),(3,0),(0,15),(0,10),(6,7),(4,14),(3,13),(1,12),(0,8)] (boolAndR (boolAnd40 mBatch12)) (by decide) s126
lemma s142:SubRefuteFrom 61069299256 (inpA 4093) 8:=prove_submatA c142 (bc s90 ball_nil) o142
lemma s143:SubRefuteFrom 460175040 (inpA 4093) 8:=mapBound (k:=8) (k':=8) (M':=460064475) (A':=(inpA 4093)) [(4,16),(3,15),(1,13),(0,12)] (boolAndL (boolAnd41 mBatch12)) (by decide) s111
lemma s144:SubRefuteFrom 511182750 (inpA 4093) 8:=mapBound (k:=8) (k':=8) (M':=460064475) (A':=(inpA 4093)) [(24,26),(18,20),(6,8),(0,2)] (boolAndR (boolAnd41 mBatch12)) (by decide) s111
lemma s145:SubRefuteFrom 64424755260 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=460062747) (A':=INP_ALL) [(24,28),(24,25),(28,35),(27,34),(25,33),(24,32),(17,15),(17,14),(17,18),(16,21),(15,22),(14,19),(3,4),(0,1),(1,5),(0,2)] (boolAndL (boolAnd42 mBatch12)) (by decide) s27
lemma s146:SubRefuteFrom 47983018028 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=460062747) (A':=INP_ALL) [(24,18),(24,0),(18,27),(27,35),(27,21),(21,3),(0,33),(24,32),(18,29),(21,26),(3,17),(18,15),(17,28),(15,22),(0,25),(4,14),(3,19),(0,1),(1,5),(0,2)] (boolAndR (boolAnd42 mBatch12)) (by decide) s27
lemma s147:SubRefuteFrom 30534533148 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(4,2),(2,26),(26,24),(24,34),(4,33),(0,32),(2,27),(4,16),(0,14),(2,12),(0,3)] (boolAndL (boolAnd43 mBatch12)) (by decide) s29
lemma s148:SubRefuteFrom 30534533120 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(17,20),(14,23),(13,19),(23,34),(20,33),(19,32),(17,28),(14,27),(13,26)] (boolAndR (boolAnd43 mBatch12)) (by decide) s24
lemma s149:SubRefuteFrom 65431388160 INP_ALL 5:=prove_submatA c149 (bc s148 (bc s34 ball_nil)) o149
lemma s150:SubRefuteFrom 56706990132 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(14,12),(12,26),(26,24),(24,35),(16,34),(14,32),(12,29),(2,0),(0,5)] (boolAndL (boolAnd40 mBatch13)) (by decide) s29
lemma s151:SubRefuteFrom 42949836840 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(14,35),(20,33),(14,15),(15,23),(14,5),(5,3),(5,13),(3,19)] (boolAndR (boolAnd40 mBatch13)) (by decide) s24
lemma s152:SubRefuteFrom 65431388220 INP_ALL 8:=prove_submatA c152 (bc s145 (bc s146 (bc s147 (bc s130 (bc s149 (bc s150 (bc s133 (bc s151 ball_nil)))))))) o152
lemma s153:SubRefuteFrom 374956032 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(2,4),(2,0),(2,25),(0,26),(4,28),(2,24),(14,16),(0,12),(12,22),(4,20),(2,19),(0,13)] (boolAndL (boolAnd41 mBatch13)) (by decide) s29
lemma s154:SubRefuteFrom 323825664 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=323747859) (A':=INP_ALL) [(4,16),(1,13),(0,12)] (boolAndR (boolAnd41 mBatch13)) (by decide) s26
lemma s155:SubRefuteFrom 357826560 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(20,23),(20,19),(23,28),(20,17),(19,26),(17,24),(14,22),(13,18)] (boolAndL (boolAnd42 mBatch13)) (by decide) s24
lemma s156:SubRefuteFrom 374865920 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(17,14),(14,13),(13,28),(13,23),(17,26),(14,25),(13,22)] (boolAndR (boolAnd42 mBatch13)) (by decide) s24
lemma s157:SubRefuteFrom 119275520 INP_ALL 3:=mapBound (k:=3) (k':=3) (M':=10117120) (A':=INP_ALL) [(23,26),(20,17),(19,14),(17,25),(14,24),(13,18)] (boolAndL (boolAnd43 mBatch13)) (by decide) s24
lemma s158:SubRefuteFrom 391999488 INP_ALL 7:=prove_submatA c158 (bc s153 (bc s154 (bc s138 (bc s75 (bc s25 (bc s155 (bc s156 (bc s157 ball_nil)))))))) o158
lemma s159:SubRefuteFrom 119304199 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=48318566445) (A':=INP_ALL) [(26,24),(24,20),(26,15),(25,33),(24,3),(20,17),(17,35),(15,5),(17,19),(15,18),(5,32),(5,13),(3,1),(2,12),(1,30)] (boolAndR (boolAnd43 mBatch13)) (by decide) s100
lemma s160:SubRefuteFrom 374865942 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=323747859) (A':=INP_ALL) [(24,26),(18,20),(0,2)] (boolAndL (boolAnd40 mBatch14)) (by decide) s26
lemma s161:SubRefuteFrom 119275527 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=10117158) (A':=INP_ALL) [(23,26),(20,17),(19,14),(17,25),(14,24),(13,18),(0,5),(0,2),(0,1)] (boolAndR (boolAnd40 mBatch14)) (by decide) s65
lemma s162:SubRefuteFrom 391905303 INP_ALL 6:=prove_submatA c162 (bc s160 (bc s26 (bc s161 (bc s28 (bc s155 ball_nil))))) o162
lemma s163:SubRefuteFrom 391999511 INP_ALL 8:=prove_submatA c163 (bc s158 (bc s159 (bc s162 (bc s62 (bc s26 (bc s160 (bc s29 (bc s161 ball_nil)))))))) o163
lemma s164:SubRefuteFrom 25088061440 INP_ALL 8:=mapBound (k:=8) (k':=8) (M':=391999511) (A':=INP_ALL) [(4,34),(2,32),(1,31),(0,30)] (boolAndL (boolAnd41 mBatch14)) (by decide) s163
lemma s165:SubRefuteFrom 58902183936 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=460062747) (A':=INP_ALL) [(3,4),(0,1),(4,27),(27,35),(3,24),(24,34),(1,21),(21,32),(0,18),(18,31),(4,29),(3,26),(1,23),(0,20)] (boolAndR (boolAnd41 mBatch14)) (by decide) s27
lemma s166:SubRefuteFrom 57996435456 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=460062747) (A':=INP_ALL) [(4,35),(3,34),(0,32),(1,31),(22,21),(21,23),(18,20),(4,28),(3,27),(1,24),(0,25),(4,17),(3,16),(1,14),(0,13)] (boolAndL (boolAnd42 mBatch14)) (by decide) s27
lemma s167:SubRefuteFrom 56720834560 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=65431388160) (A':=INP_ALL) [(27,15),(15,23),(15,33),(27,22),(23,35),(23,26),(22,14),(15,32),(17,28),(15,20),(14,34)] (boolAndR (boolAnd42 mBatch14)) (by decide) s149
lemma s168:SubRefuteFrom 647651328 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=352407573) (A':=INP_ALL) [(14,29),(14,12),(14,25),(16,26),(12,28),(14,24),(16,23),(14,4),(12,20),(4,19),(2,17),(0,13)] (boolAndL (boolAnd43 mBatch14)) (by decide) s29
lemma s169:SubRefuteFrom 40812306432 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=323747859) (A':=INP_ALL) [(4,35),(0,32),(1,31),(22,23),(18,20),(4,28),(1,24),(0,25),(4,17),(1,14),(0,13)] (boolAndR (boolAnd43 mBatch14)) (by decide) s26
lemma s170:SubRefuteFrom 23997186048 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=323747859) (A':=INP_ALL) [(4,1),(1,24),(24,34),(0,18),(18,32),(4,31),(1,26),(0,20)] (boolAndL (boolAnd40 mBatch15)) (by decide) s26
lemma s171:SubRefuteFrom 852172800 INP_ALL 4:=mapBound (k:=4) (k':=4) (M':=3727374) (A':=INP_ALL) [(14,2),(14,15),(2,21),(21,29),(20,28),(2,3),(2,13),(13,19),(15,25),(14,23),(13,1),(3,22),(2,17),(1,16)] (boolAndR (boolAnd40 mBatch15)) (by decide) s8
lemma s172:SubRefuteFrom 58902405120 INP_ALL 8:=prove_submatA c172 (bc s165 (bc s166 (bc s167 (bc s168 (bc s153 (bc s169 (bc s170 (bc s171 ball_nil)))))))) o172
lemma s173:SubRefuteFrom 187433675 INP_ALL 5:=mapBound (k:=5) (k':=5) (M':=46182170667) (A':=INP_ALL) [(27,24),(27,9),(27,21),(25,33),(24,3),(21,7),(21,23),(3,35),(9,5),(9,18),(7,30),(5,0),(5,6),(3,19),(0,31),(0,1)] (boolAndL (boolAnd41 mBatch15)) (by decide) s14
lemma s174:SubRefuteFrom 460064475 INP_ALL 7:=prove_submatA c174 (bc s108 (bc s27 (bc s173 ball_nil))) o174
lemma s175:SubRefuteFrom 50164064302 INP_ALL 7:=mapBound (k:=7) (k':=7) (M':=460064475) (A':=INP_ALL) [(24,18),(18,6),(18,27),(6,35),(27,21),(18,3),(0,9),(24,33),(9,32),(21,31),(3,29),(18,26),(6,28),(9,22),(0,4),(6,10),(10,17),(9,15),(0,14),(6,13),(4,25),(4,5),(3,19),(0,1),(1,7),(0,2)] (boolAndR (boolAnd41 mBatch15)) (by decide) s174
lemma s176:SubRefuteFrom 32715571230 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=385970199) (A':=INP_ALL) [(4,2),(2,26),(26,24),(24,34),(4,33),(0,32),(1,31),(2,27),(4,16),(0,14),(2,12),(1,13),(0,3)] (boolAndL (boolAnd42 mBatch15)) (by decide) s62
lemma s177:SubRefuteFrom 906190902 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=385970199) (A':=INP_ALL) [(24,29),(12,17),(0,5)] (boolAndR (boolAnd42 mBatch15)) (by decide) s62
lemma s178:SubRefuteFrom 49392312366 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=48318566445) (A':=INP_ALL) [(30,31),(12,13),(0,1)] (boolAndL (boolAnd43 mBatch15)) (by decide) s100
lemma s179:SubRefuteFrom 58888028214 INP_ALL 6:=mapBound (k:=6) (k':=6) (M':=385970199) (A':=INP_ALL) [(14,12),(12,26),(26,24),(24,35),(16,34),(14,32),(13,31),(12,29),(2,0),(0,5)] (boolAndR (boolAnd43 mBatch15)) (by decide) s62
lemma s180:SubRefuteFrom 67612434494 INP_ALL 9:=prove_submatA c180 (bc s152 (bc s175 (bc s176 (bc s177 (bc s178 (bc s179 ball_nil)))))) o180
lemma s181:SubRefuteFrom 50175934510 INP_ALL 8:=mapBound (k:=8) (k':=8) (M':=46903590955) (A':=INP_ALL) [(0,2),(18,20),(24,26),(30,32)] (boolAndL (boolAnd40 mBatch16)) (by decide) s21
lemma s182:SubRefuteFrom 511182750 INP_ALL 7:=mapBound (k:=7) (k':=7) (M':=460064475) (A':=INP_ALL) [(0,2),(6,8),(18,20),(24,26)] (boolAndR (boolAnd40 mBatch16)) (by decide) s174
lemma s183:SubRefuteFrom 255652800 INP_ALL 7:=mapBound (k:=7) (k':=7) (M':=460064475) (A':=INP_ALL) [(0,13),(1,12),(3,15),(4,14),(6,7),(8,10),(18,25),(19,24),(20,28),(21,27),(22,26)] (boolAndL (boolAnd41 mBatch16)) (by decide) s174
lemma s184:SubRefuteFrom 460175040 INP_ALL 7:=mapBound (k:=7) (k':=7) (M':=460064475) (A':=INP_ALL) [(0,12),(1,13),(3,15),(4,16)] (boolAndR (boolAnd41 mBatch16)) (by decide) s174
lemma s185:SubRefuteFrom 64424759100 INP_ALL 7:=mapBound (k:=7) (k':=7) (M':=460064475) (A':=INP_ALL) [(0,5),(1,2),(3,4),(6,11),(7,8),(9,10),(14,19),(15,22),(16,21),(17,18),(24,35),(25,32),(27,34),(28,33)] (boolAndL (boolAnd42 mBatch16)) (by decide) s174
lemma s186:SubRefuteFrom 57996438912 INP_ALL 7:=mapBound (k:=7) (k':=7) (M':=460064475) (A':=INP_ALL) [(0,32),(1,31),(3,34),(4,35),(6,8),(9,10),(9,11),(13,25),(14,24),(16,27),(17,28),(18,20),(21,22),(21,23)] (boolAndR (boolAnd42 mBatch16)) (by decide) s174
lemma tM2015:RootFree 68719476735 (inpA 2015) 13 (inpA 2015):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM2015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch16)) s33) ball_nil)
lemma tM2031:RootFree 68719476735 (inpA 2031) 13 (inpA 2031):=projectionRoot (D:=903303168) (k:=8) (lanes:=LM2031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch16)) s40) ball_nil)
lemma tM2039:RootFree 68719476735 (inpA 2039) 13 (inpA 2039):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM2039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch17)) s39) ball_nil)
lemma tM2043:RootFree 68719476735 (inpA 2043) 13 (inpA 2043):=projectionRoot (D:=64356331520) (k:=10) (lanes:=LM2043) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch17)) s79) ball_nil)
lemma tM2045:RootFree 68719476735 (inpA 2045) 13 (inpA 2045):=prove_rootFreeExact cM2045 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch17)) s87) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch17)) s90) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch17)) s89) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch17)) s91) ball_nil)))) oM2045
lemma tM2046:RootFree 68719476735 (inpA 2046) 13 (inpA 2046):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM2046) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch17)) s33) ball_nil)
lemma tM2047:RootFree 68719476735 (inpA 2047) 13 (inpA 2047):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM2047) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s33 ball_nil)
lemma tM3039:RootFree 68719476735 (inpA 3039) 13 (inpA 3039):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch17)) s92) ball_nil)
lemma tM3055:RootFree 68719476735 (inpA 3055) 13 (inpA 3055):=projectionRoot (D:=903303168) (k:=8) (lanes:=LM3055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch18)) s40) ball_nil)
lemma tM3063:RootFree 68719476735 (inpA 3063) 13 (inpA 3063):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM3063) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch18)) s39) ball_nil)
lemma tM3067:RootFree 68719476735 (inpA 3067) 13 (inpA 3067):=projectionRoot (D:=903303168) (k:=8) (lanes:=LM3067) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch18)) s97) ball_nil)
lemma tM3069:RootFree 68719476735 (inpA 3069) 13 (inpA 3069):=prove_rootFreeExact cM3069 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch18)) s105) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch18)) s106) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch18)) s107) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch18)) s112) ball_nil)))) oM3069
lemma tM3070:RootFree 68719476735 (inpA 3070) 13 (inpA 3070):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3070) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch18)) s78) ball_nil)
lemma tM3071:RootFree 68719476735 (inpA 3071) 13 (inpA 3071):=projectionRoot (D:=903303168) (k:=8) (lanes:=LM3071) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s97 ball_nil)
lemma tM3551:RootFree 68719476735 (inpA 3551) 13 (inpA 3551):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3551) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch19)) s32) ball_nil)
lemma tM3567:RootFree 68719476735 (inpA 3567) 13 (inpA 3567):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3567) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch19)) s32) ball_nil)
lemma tM3575:RootFree 68719476735 (inpA 3575) 13 (inpA 3575):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3575) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch19)) s32) ball_nil)
lemma tM3579:RootFree 68719476735 (inpA 3579) 13 (inpA 3579):=projectionRoot (D:=64356331520) (k:=10) (lanes:=LM3579) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch19)) s79) ball_nil)
lemma tM3581:RootFree 68719476735 (inpA 3581) 13 (inpA 3581):=prove_rootFreeExact cM3581 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch19)) s90) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch19)) s113) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch19)) s114) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch19)) s111) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch20)) s119) ball_nil))))) oM3581
lemma tM3582:RootFree 68719476735 (inpA 3582) 13 (inpA 3582):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3582) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch20)) s32) ball_nil)
lemma tM3583:RootFree 68719476735 (inpA 3583) 13 (inpA 3583):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s32 ball_nil)
lemma tM3807:RootFree 68719476735 (inpA 3807) 13 (inpA 3807):=projectionRoot (D:=67628433470) (k:=10) (lanes:=LM3807) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s120 ball_nil)
lemma tM3823:RootFree 68719476735 (inpA 3823) 13 (inpA 3823):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM3823) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch20)) s96) ball_nil)
lemma tM3831:RootFree 68719476735 (inpA 3831) 13 (inpA 3831):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM3831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch20)) s39) ball_nil)
lemma tM3835:RootFree 68719476735 (inpA 3835) 13 (inpA 3835):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM3835) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch20)) s96) ball_nil)
lemma tM3837:RootFree 68719476735 (inpA 3837) 13 (inpA 3837):=projectionRoot (D:=511182750) (k:=9) (lanes:=LM3837) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s127 ball_nil)
lemma tM3838:RootFree 68719476735 (inpA 3838) 13 (inpA 3838):=projectionRoot (D:=67628433470) (k:=10) (lanes:=LM3838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s128 ball_nil)
lemma tM3839:RootFree 68719476735 (inpA 3839) 13 (inpA 3839):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM3839) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s96 ball_nil)
lemma tM3935:RootFree 68719476735 (inpA 3935) 13 (inpA 3935):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3935) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch20)) s92) ball_nil)
lemma tM3951:RootFree 68719476735 (inpA 3951) 13 (inpA 3951):=projectionRoot (D:=937390080) (k:=9) (lanes:=LM3951) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch20)) s140) ball_nil)
lemma tM3959:RootFree 68719476735 (inpA 3959) 13 (inpA 3959):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM3959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch20)) s39) ball_nil)
lemma tM3963:RootFree 68719476735 (inpA 3963) 13 (inpA 3963):=projectionRoot (D:=937390080) (k:=9) (lanes:=LM3963) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch21)) s140) ball_nil)
lemma tM3965:RootFree 68719476735 (inpA 3965) 13 (inpA 3965):=projectionRoot (D:=255652800) (k:=9) (lanes:=LM3965) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s141 ball_nil)
lemma tM3966:RootFree 68719476735 (inpA 3966) 13 (inpA 3966):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3966) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch21)) s78) ball_nil)
lemma tM3967:RootFree 68719476735 (inpA 3967) 13 (inpA 3967):=projectionRoot (D:=937390080) (k:=9) (lanes:=LM3967) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s140 ball_nil)
lemma tM3999:RootFree 68719476735 (inpA 3999) 13 (inpA 3999):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM3999) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch21)) s92) ball_nil)
lemma tM4015:RootFree 68719476735 (inpA 4015) 13 (inpA 4015):=projectionRoot (D:=903303168) (k:=8) (lanes:=LM4015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch21)) s40) ball_nil)
lemma tM4023:RootFree 68719476735 (inpA 4023) 13 (inpA 4023):=projectionRoot (D:=937390080) (k:=9) (lanes:=LM4023) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch21)) s139) ball_nil)
lemma tM4027:RootFree 68719476735 (inpA 4027) 13 (inpA 4027):=projectionRoot (D:=937390080) (k:=9) (lanes:=LM4027) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch21)) s139) ball_nil)
lemma tM4029:RootFree 68719476735 (inpA 4029) 13 (inpA 4029):=projectionRoot (D:=460064475) (k:=9) (lanes:=LM4029) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s126 ball_nil)
lemma tM4030:RootFree 68719476735 (inpA 4030) 13 (inpA 4030):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM4030) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch21)) s78) ball_nil)
lemma tM4031:RootFree 68719476735 (inpA 4031) 13 (inpA 4031):=projectionRoot (D:=937390080) (k:=9) (lanes:=LM4031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s139 ball_nil)
lemma tM4063:RootFree 68719476735 (inpA 4063) 13 (inpA 4063):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM4063) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s92 ball_nil)
lemma tM4079:RootFree 68719476735 (inpA 4079) 13 (inpA 4079):=projectionRoot (D:=903303168) (k:=8) (lanes:=LM4079) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s40 ball_nil)
lemma tM4087:RootFree 68719476735 (inpA 4087) 13 (inpA 4087):=projectionRoot (D:=920346624) (k:=8) (lanes:=LM4087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s39 ball_nil)
lemma tM4091:RootFree 68719476735 (inpA 4091) 13 (inpA 4091):=projectionRoot (D:=64356331520) (k:=10) (lanes:=LM4091) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s79 ball_nil)
lemma tM4093:RootFree 68719476735 (inpA 4093) 13 (inpA 4093):=prove_rootFreeExact cM4093 (bc s89 (bc s113 (bc s107 (bc s142 (bc s143 (bc s144 ball_nil)))))) oM4093
lemma tM4094:RootFree 68719476735 (inpA 4094) 13 (inpA 4094):=projectionRoot (D:=64356089915) (k:=10) (lanes:=LM4094) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s78 ball_nil)
lemma tM4095:RootFree 68719476735 (inpA 4095) 13 (inpA 4095):=prove_rootFreeExactStep1 (k:=10) cM4095 (bc s152 (bc s21 (bc s164 (bc s172 (bc s22 (bc s180 (bc s163 (bc s181 (bc s175 (bc s182 (bc s183 (bc s184 (bc s185 (bc s186 (bc s62 (bc s162 ball_nil)))))))))))))))) (boolAndR (boolAnd43 mBatch21)) oM4095
abbrev allMasks:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev allRootW:List W:=mkInpwA 68719476735 16409575399 [] INP_ALL
abbrev validRoots:List (List W):=allRootW.sublists.filter (fun l=>reqIn 68719476735 [] l&&okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered:validRoots.all (fun l=>allMasks.any (fun m=>l.map W.tt==inpA m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper:INP_ALL.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem fullRootImpossible {m:ℕ} (h:RootFree 68719476735 (inpA m) 13 (inpA m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬livePor (bopM 68719476735) (uopM 68719476735) 16409575399 0 zs (inpA m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ inpA m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
  simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
 apply h zs (inpA m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
  (every:∀ m ∈ allMasks,RootFree 68719476735 (inpA m) 13 (inpA m)):SubRefute 68719476735 13:=by
 apply subRefute_of_all
 apply subRefuteFrom_of_rootFree
 have chk:checkNodeS 68719476735 16409575399 52309901336 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply coverByRoots (checkNodeA_mk (A:=INP_ALL) chk) ball_nil
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp rootsCovered l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact fullRootImpossible (every m hm) zs hz hp
lemma main_refute:SubRefute 68719476735 13:=fullRefute (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM2015 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM2031 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM2039 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM2043 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM2045 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM2046 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM2047 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3039 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3055 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3063 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3067 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3069 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3070 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3071 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3551 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3567 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3575 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3579 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3581 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3582 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3583 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3807 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3823 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3831 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3835 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3837 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3838 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3839 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3935 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3951 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3959 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3963 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3965 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3966 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3967 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM3999 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4015 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4023 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4027 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4029 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4030 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4031 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4063 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4079 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4087 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4091 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4093 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4094 (bc (P:=fun m:ℕ=>RootFree 68719476735 (inpA m) 13 (inpA m)) tM4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,okGateN g) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(16409575399:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:beh X_FULL i=0
      . exact Or.inl hx0
      . by_cases hx1:beh X_FULL i=CELL_FULL
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
 have hfin:beh (stepAll C.gates X_FULL) C.output=TARGET_FULL:=by
  rw [← hGOAL_eq,beh,stepAll_eq,List.map_map]
  congr 1;unfold X_FULL;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
 rw [← hTARGET_proper.2.2] at hb
 exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (16409575399:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125041__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def witness:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,11]⟩,⟨.or,[5,8]⟩,⟨.or,[2,10]⟩,⟨.or,[12,14]⟩,⟨.not,[15]⟩,⟨.or,[7,16]⟩,⟨.or,[6,12]⟩,⟨.or,[0,14]⟩,⟨.or,[7,18]⟩,⟨.or,[13,18]⟩,⟨.and,[17,21]⟩,⟨.or,[1,22]⟩,⟨.and,[19,20]⟩,⟨.or,[23,24]⟩],25⟩
theorem basis:PEqualNP.MetaComplexity.FanInTwo witness:=by
 intro g hg
 simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125041__k14_aux
open PEqualNP.Outside.V_meta_125041__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125041__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16409575399 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16409575399 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb _ hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
