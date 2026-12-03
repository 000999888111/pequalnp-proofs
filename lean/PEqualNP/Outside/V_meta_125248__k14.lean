import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125248__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e4:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>e4 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e4 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,e4 k (insert z av))
def e8:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>e8 u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e8 u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,e8 u (insert z av0) av)
def S5 (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def j5 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,S5 bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e2:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',j5 bop uop s z s'/\e2 zs s'
variable {bop uop goal}
theorem J9 {k n:ℕ} {av:Finset α} (h:e4 bop uop goal k av) (hle:k<=n) :
  e4 bop uop goal n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem y6 {k:ℕ} {av1 av2:Finset α} (h:e4 bop uop goal k av1) (hsub:av1 ⊆ av2) :
  e4 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem B2 {u:ℕ} {av0 av1 av2:Finset α}
  (h:e8 bop uop u av0 av1) (hsub:av2 ⊆ av1):e8 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem I9 {u m:ℕ} {av0 av:Finset α}
  (hr:e8 bop uop u av0 av) (hb:e4 bop uop goal m av) :
  e4 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using y6 hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem H1 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av) :
  e8 bop uop (u+1) av0 av:=Or.inl h
theorem H5 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e8 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem H6 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e8 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem Co {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e8 bop uop u av0 s) (hs:j5 bop uop s z s') :
  e8 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B2 (H5 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B2 (H6 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem H9 {k:ℕ} {av:Finset α} (h:e4 bop uop goal k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e2 bop uop goal zs s:=by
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
theorem Cc {zs:List α} {s:Finset α} (h:e2 bop uop goal zs s) :
  e4 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
  have hb:=ih htl
  have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,y6 hb hsub⟩)
  . exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,y6 hb hsub⟩)
theorem m6 {zs:List α} {s:Finset α} (h:e2 bop uop goal zs s) :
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
theorem Bx (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:e2 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem B5 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e2 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=m6 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def C3 (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,S5 bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i7:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',C3 bop uop ls s z s'/\i7 z zs s'
variable {bop uop goal}
theorem u5 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i7 bop uop goal ls zs s) :
  e2 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Cz {s0 s1 f7:Finset ℕ} {z1 z2:ℕ}
  (h1:j5 bop uop s0 z1 s1) (h2:j5 bop uop s1 z2 f7)
  (hnot:¬ C3 bop uop z1 s1 z2 f7) :
  (∃ s' ⊆ s0,j5 bop uop s' z1 f7) \/
  (z2 < z1/\∃ sm,j5 bop uop s0 z2 sm/\j5 bop uop sm z1 f7):=by
 rcases h1 with ⟨A1,g2,hok1,hz1_0,hs0,hs1⟩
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
 have hz1_nr1:z1 ∉ g2:=fun hm=>hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq:g2=A2 ∪ Q:=by
  ext x
  have hmem:x ∈ insert z1 g2<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 g2=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [hz1_nr1,hz1_nA2,hz1_nQ]
  . simpa [Finset.mem_insert,hx] using hmem
 by_cases hz2_0:z2 ∈ s0
 . left
   have hz2_nr1:z2 ∉ g2:=fun hm=>hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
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
def v5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\v5 xs ys)
 | _,_=>False
lemma Bw (pfx:List ℕ) {xs ys:List ℕ} (h:v5 xs ys) :
  v5 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Dd:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ v5 ys xs:=by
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
def g7 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,j5 bop uop s0 z sm/\g7 bop uop zs sm s
lemma Cm {p q:List ℕ} {s0 s1 f7:Finset ℕ}
  (h1:g7 bop uop p s0 s1) (h2:g7 bop uop q s1 f7) :
  g7 bop uop (p++q) s0 f7:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Da {p:List ℕ} {s0 s1 f7:Finset ℕ} {z:ℕ}
  (h1:g7 bop uop p s0 s1) (h2:j5 bop uop s1 z f7) :
  g7 bop uop (p++[z]) s0 f7 :=
 Cm h1 ⟨f7,h2,rfl⟩
lemma Bn {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:g7 bop uop p s0 s1) (h2:e2 bop uop goal q s1) :
  e2 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Ch {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:g7 bop uop p s0 s) :
  e8 bop uop p.length av0 s:=by
 have h0:e8 bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 f7:Finset ℕ),
   e8 bop uop u av0 s1->g7 bop uop p s1 f7->e8 bop uop (u+p.length) av0 f7:=by
  intro p;induction p with
  | nil=>intro u s1 f7 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 f7 hr ⟨sm,hst,htr⟩
   have hr':=Co hr hst
   have res:=ih (u+1) sm f7 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Cl {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e2 bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e2 bop uop goal ys s')->¬ v5 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   g7 bop uop pfx s0 s ->
   e2 bop uop goal sfx s ->
   i7 bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next,hst2,htr_tl⟩
  have hpor2:C3 bop uop (pfx.getLastD 0) s z2 s_next:=by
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
    have hsplit:∃ s_prev,g7 bop uop prev_rev.reverse s0 s_prev/\j5 bop uop s_prev z1 s:=by
     rw [hp] at hreach
     have go:∀ L s_cur,g7 bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,g7 bop uop L s_cur s_prev/\j5 bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold g7 at hr
       rcases hr with ⟨sm,hs1,hsm⟩
       unfold g7 at hsm;subst hsm
       exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm,j5 bop uop s_cur u sm/\g7 bop uop (us++[z1]) sm s at hr
       rcases hr with ⟨sm,hsu,htr_u⟩
       obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
       exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
    rcases Cz hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:e8 bop uop prev_rev.reverse.length av0 s' :=
       B2 (Ch hs0 hr_prev) hs'sub
      have htr_short:e2 bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:e4 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Cc htr_short
      have hb_all:e4 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       I9 hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=H9 hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:e2 bop uop goal ys s0 :=
       Bn hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:v5 ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact Bw prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':g7 bop uop (pfx++[z2]) s0 s_next:=Da hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem De {k:ℕ} {av0:Finset ℕ} (h:e4 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,i7 bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=H9 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e2 bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e2 bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e2 bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Dd t (fun xs=>∃ s ⊆ av0,e2 bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Cl hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem x0 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem f9 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ey {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem y3 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma K9 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e3 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d8 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma t7 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y7 (x l:ℕ):a4 x l=(x/64^l) % 64:=by
 unfold a4
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma h9 (x:ℕ):a4 x 0=x % 64:=by rw [y7];simp
lemma h8 (x l:ℕ):a4 x (l+1)=a4 (x/64) l:=by
 rw [y7,y7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m7 (x y l:ℕ):a4 (x&&&y) l=a4 x l&&&a4 y l:=by
 unfold a4
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w7 (x y l:ℕ):a4 (x|||y) l=a4 x l|||a4 y l:=by
 unfold a4
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma G7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 x l+a4 y l < 64) ->
  x+y < 64^L/\∀ l < L,a4 (x+y) l=a4 x l+a4 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [h9] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a4 (x/64) l+a4 (y/64) l < 64:=fun l hl=>by
   simpa [h8] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [h9,h9,h9,hmod]
    | succ l=>rw [h8,h8,h8,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 y l<=a4 x l) ->
  x - y < 64^L/\∀ l < L,a4 (x - y) l=a4 x l - a4 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [h9] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a4 (y/64) l<=a4 (x/64) l:=fun l hl=>by
   simpa [h8] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a4 b l<=a4 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [h9] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [h8] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [h9,h9,h9,hmod]
  | succ l=>rw [h8,h8,h8,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g6 L
def k0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k0 K rest
lemma u4:∀ (L x:ℕ),x < 64^L ->
  (x&&&g6 L=g6 L<->∀ l < L,32<=a4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g6]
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
  unfold g6
  have hm:(32+64*g6 L) % 64=32:=by omega
  have hd:(32+64*g6 L)/64=g6 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [h9];exact h0
    | succ l=>rw [h8];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [h9] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [h8] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma H0 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  k0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a4 (k0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold k0
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [h9];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [h8]
     have hdiv:((32+K - p.2)+64*k0 K rest)/64=k0 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma w2 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma D3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma C8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Dg {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cn {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dh {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dm {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r9 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma K6 (M a b:ℕ):b9 M a b=b9 M b a:=by
 simp [b9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma i0 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma i5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w6 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma H2 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e0 M' av (a&&&M')) (hb:e0 M' av (b&&&M'))
  (hz:z ∈ b9 M a b) :
  e0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b9 M' a' b'):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [i0] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,i0];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [i5] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma H3 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e0 M' av (a&&&M')) (hz:z ∈ d5 M a) :
  e0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d5 M' a'):=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w6 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d2 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma j3 (M' w:ℕ):d2 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d2;simp
theorem Bp {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e2 (b9 M) (d5 M) target zs s ->
   (∀ w ∈ s,e0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d2 M' w=true)).card<=zs.length /\
    e4 (b9 M') (d5 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d2 M' target=false:=by
   cases h:d2 M' target
   . rfl
   . rcases (j3 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d2 M' w=true)=∅:=by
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
  have hinv_rest:∀ w ∈ rest,e0 M' av (w&&&M'):=fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d2 M' w=true)).card <=
      (rest.filter (fun w=>d2 M' w=true)).card +
      (if d2 M' a=true then 1 else 0)+(if d2 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d2 M' w=true))
      (rest.filter (fun w=>d2 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d2 M' w=true)).card <=
       (if d2 M' a=true then 1 else 0)+(if d2 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d2 M' w=true)).card =
      (rest.filter (fun w=>d2 M' w=true)).card+(if d2 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d2 M' a=true->d2 M' b=true->d2 M' z=true:=by
     intro hfa hfb
     rw [j3] at hfa hfb ⊢
     simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [i0]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [i5]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d2 M' a=true\/d2 M' b=true\/d2 M' z=true
    . have hz_in:e0 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (j3 M' a).mp hfa with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h0];left;simp
           . rw [i5,h0,Nat.zero_or];exact hb_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [i5,h1,Nat.or_comm,m8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j3 M' b).mp hfb with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h0];left;simp
           . rw [i5,h0,Nat.or_zero];exact ha_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [i5,h1,m8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j3 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d2 M' a <;> cases hfb:d2 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d2 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d2 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d2 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases H2 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hflat_eq:d2 M' z=d2 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,j3,j3,w6 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d2 M' w=true)).card <=
      (rest.filter (fun w=>d2 M' w=true)).card+(if d2 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d2 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d2 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d2 M' w=true)).card =
      (rest.filter (fun w=>d2 M' w=true)).card+(if d2 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d2 M' a=true
    . have hz_in:e0 M' av (z&&&M'):=by
       rcases (j3 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases H3 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' (insert (z&&&M') av) (w&&&M'):=by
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
def m4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m4 l
theorem C4 (l:List Bool) (i:ℕ):(m4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m4];cases b
   . simp
   . simp;omega
def i9 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m4 (pairs.map fun pq=>w.testBit pq.1)
def i8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m4 (pairs.map fun pq=>w.testBit pq.2)
lemma I5 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i9 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [i9,C4,I5]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [i8,C4,I5]
lemma Fw (pairs:List (ℕ×ℕ)) (a b:ℕ):i9 pairs (a&&&b)=i9 pairs a&&&i9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i4,i4,i4]
 split_ifs <;> simp
lemma Gt (pairs:List (ℕ×ℕ)) (a b:ℕ):i9 pairs (a|||b)=i9 pairs a|||i9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i4,i4,i4]
 split_ifs <;> simp
lemma Fj (pairs:List (ℕ×ℕ)) (a b:ℕ):i8 pairs (a&&&b)=i8 pairs a&&&i8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Gs (pairs:List (ℕ×ℕ)) (a b:ℕ):i8 pairs (a|||b)=i8 pairs a|||i8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Fx {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  i9 pairs (M^^^a)=(2^pairs.length - 1)^^^i9 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Fk {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  i8 pairs (M^^^a)=(2^pairs.length - 1)^^^i8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def w8 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def C9 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def k9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>C9 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!C9 (p,q)).map fun q=>(p,q))
lemma B6 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ k9 M target cells<->pq ∈ w8 M target cells:=by
 simp only [k9,w8,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:C9 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma J1 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ k9 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [B6] at hpq
 simp only [w8,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def a9:ℕ:=9223372036854775807
structure E where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 lo0:ℕ
 hi0:ℕ
 s00:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
def g4 (w:E):Prop :=
 w.lo0=w.lo&&&a9/\w.hi0=w.hi&&&a9/\w.s00=w.s0&&&a9
lemma k5 (x y:ℕ):(x&&&a9)&&&(y&&&a9)=(x&&&y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
lemma j7 (x y:ℕ):(x&&&a9)|||(y&&&a9)=(x|||y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
lemma m0 (x y:ℕ):(x&&&a9)^^^(y&&&a9)=(x^^^y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
structure N where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def b3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def w1 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k7 (n:ℕ) (f:ℕ->Bool):b3 n f=f n:=by cases n <;> rfl
theorem t6 {α:Type} (n:ℕ) (f:ℕ->α):w1 n f=f n:=by cases n <;> rfl
def d9 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h6 (x y:Bool):d9 x y=(x||y):=by cases x <;> rfl
def i1 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def t5 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Fy (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only [d6]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Fb (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):t5 ls a s=true:=by
 unfold t5;simp only [d6]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d0 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d0 d w) ih) ws
theorem t0 (d:Bool):a8 d []=0:=rfl
theorem k4 (d:Bool) (w:E) (ws:List E):a8 d (w::ws)=(d0 d w)|||a8 d ws:=rfl
theorem J4 (d:Bool) (l1 l2:List E):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [t0]
 | cons x xs ih=>simp [k4,ih,Nat.or_assoc]
theorem C1 (d:Bool) (ws:List E) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(d0 d w).testBit r):=by
 induction ws with
 | nil=>simp [t0]
 | cons w ws ih=>simp [k4,ih]
def v0 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun c3 sA=>Nat.beq (Nat.lor c3 sA) m60)
  (fun w tl ih =>
   w1 (Nat.land w.hi w.s1) (fun wA =>
   w1 (a8 true tl) (fun suf =>
   fun c3 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.lor c3 w.s0) (fun g2 =>
      b3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (d9
          (Bool.rec (motive:=fun _=>Bool) false (ih g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) m60))
        (Nat.beq g2 c3))))
     true (Nat.beq (Nat.lor c3 sA) m60))))
  ws
def v2 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (v0 m60 ws 0 0) true (Nat.beq (a8 false ws) m60)
def E0 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Gu (z:ℕ) (ws:List E):E0 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (E0 z xs) true (Nat.beq z x.tt)=_
  rw [d6,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g0 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (E0 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem I7 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  g0 cell z ws=true:=by
 unfold g0;simp only [d6,Gu]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def m3 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem x3 (xs:List E):∀ acc k,m3 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change m3 xs (x::acc) k=_;rw [ih];simp
def g9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem K2 (target:ℕ) (ws:List E):g9 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g9];rfl
  | cons _ _=>simp [g9]
def k6 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d9 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d9 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def t4 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d9 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b3 (Nat.land a.tt b.tt) fun ab =>
     b3 (Nat.lor a.tt b.tt) fun aob =>
      d9 (Nat.beq a.tt target)
      (d9 (Nat.beq b.tt target)
      (d9 (Nat.beq ab target)
      (d9 (Nat.beq aob target)
      (d9 (Nat.beq ab ngoal)
      (d9 (Nat.beq aob ngoal)
       (b3 (Nat.xor cell a.tt) fun na =>
       b3 (Nat.xor cell b.tt) fun nb =>
        d9 (Nat.beq (Nat.land na b.tt) target)
        (d9 (Nat.beq (Nat.lor na b.tt) target)
        (d9 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun ab =>
      b3 (Nat.lor a.tt b.tt) fun aob =>
       d9 (Nat.beq a.tt target)
       (d9 (Nat.beq b.tt target)
       (d9 (Nat.beq c.tt target)
       (d9 (Nat.beq (Nat.land ab c.tt) target)
       (d9 (Nat.beq (Nat.lor aob c.tt) target)
       (d9 (Nat.beq (Nat.lor ab c.tt) target)
       (d9 (Nat.beq (Nat.land aob c.tt) target)
       (d9 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (d9 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (d9 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def v8 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem N0 (ws:List E):v8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v8 _+1=_+1;rw [ih]
def p8 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (v2 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a8 false c) m60))
  chkT
def c2 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def z7 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def c9 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem n2 (ws:List E):c2 ws=a8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (c2 ws)=Nat.lor w.s0 (a8 false ws);rw [ih]
theorem K8 (ws:List E):z7 ws=a8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (z7 ws)=Nat.lor w.s1 (a8 true ws);rw [ih]
theorem C7 {ws:List E} (h:∀ w ∈ ws,g4 w) :
  c9 ws=c2 ws&&&a9:=by
 induction ws with
 | nil=>simp [c9,c2]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||c9 ws)=(w.s0|||c2 ws)&&&a9
  rw [hw.2.2,htl,j7]
def C5 (m60 m63:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    b3 (Nat.xor zlo zhi) fun zs1 =>
    b3 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (m3 mid post fun m=>m3 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (c2 pre) (c2 mid)) (c2 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (c9 post)) zs00) m63)
def C6 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (C5 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def k8 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (C6 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i1 ls a.tt b.tt tt)
def n1 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (k8 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (k8 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def u9 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (n1 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def H7 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     m3 mid post fun m=>m3 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (c2 post)) zs0) m60)
def H8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (H7 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u7 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (H8 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i1 ls a.tt b.tt tt)
def y4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (u7 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (u7 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def B3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (y4 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def M7 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.lor (Nat.lor pmCut (z7 post)) zs1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b3 (Nat.land zlo zs1) fun zs0 =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m3 mid post fun m=>m3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  d9
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>p8 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (d9
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>p8 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (d9
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>p8 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>p8 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def M8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (M7 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (M8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i1 ls a.tt b.tt tt)
def z3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (v6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (v6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def D2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (z3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def S6 (m60 m63 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a:E) (preCut:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 b3 (Nat.lor (Nat.lor preCut (z7 post)) a.s1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b3 (Nat.xor m60 a.lo) fun zlo =>
   b3 (Nat.xor m60 a.hi) fun zhi =>
   b3 (Nat.land a.hi a.s1) fun zs0 =>
   b3 (Nat.xor m63 a.lo0) fun zlo0 =>
   b3 (Nat.xor m63 a.hi0) fun zhi0 =>
   b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m3 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  d9
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>p8 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>p8 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pza (nw::a::r))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))
def S7 (cell m60 m63 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 b3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (S6 m60 m63 guard maxNext sz next a preCut pre post tt pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def A5 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E):Bool :=
 b3 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (S7 cell m60 m63 guard maxNext sz pz next ws a preCut pre post tt)
   (t5 ls a.tt tt)
def F2 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (A5 cell m60 m63 guard maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def w9:ℕ:=1267650600228229401496703205375
def Bg {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma z8 {α:Type} (b:Bool) (f:Bool->α):Bg b f=f b:=by
 cases b <;> rfl
def t8 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b3 (v8 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   d9 (g9 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (d9 (D2 cell m60 guard maxNext sz ls pz next ws ws [] 0)
        (F2 cell m60 m63 guard maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (u9 cell m60 m63 guard ls pz next ws ws [] 0)
       (B3 cell m60 guard ls pz next ws ws [] 0)
       isSmall)
      (Nat.beq (c2 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def J (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 w1 (Nat.land m60 a9) fun m63 =>
  Bg (Nat.ble m60 w9) fun isSmall =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
    (fun _ _ ws=>g9 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
      (fun _ _ ws=>k6 target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
        (fun _ _ ws=>t4 cell target ngoal ws)
        (fun k2 _=>t8 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih)
        k1)
      k)
def g1 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def i6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List N :=
 if chkT then (if Nat.beq (a8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if v2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem K0 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  p8 m60 chkT chkS next ls pz c=(i6 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold p8 i6;simp only [d6]
 cases chkT <;> cases chkS <;> cases Nat.beq (a8 false c) m60 <;> cases v2 m60 c <;> simp
def f3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List N :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g0 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a8 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then i6 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then i6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then i6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then i6 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def g8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List N
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d0 d b
  let r:=g1 pre mid post
  f3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  f3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  g8 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List N
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d0 d a
  g8 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g3 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def t1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r post:List E):List N :=
 let tt:=Nat.xor cell a.tt
 if !t5 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g0 cell tt ws then [] else
 let m63:=Nat.land m60 a9
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let zlo0:=Nat.xor m63 a.lo0
 let zhi0:=Nat.xor m63 a.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩
 let baseZ:=Nat.lor (Nat.lor preCut (a8 d post)) (if d then a.s1 else zs0)
 (if Nat.ble sz maxNext&&Nat.beq baseZ m60
  then i6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then i6 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def m2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List N
 | [],_,_=>[]
 | a::post,pre,preCut =>
  t1 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  m2 cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (d0 d a))
def h5 (cell m60 guard:ℕ) (nk:ℕ) (st0:N):List N :=
 let sz:=v8 st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a8 false st0.ws) m60 then g3 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  g3 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  m2 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma C2 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem K5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  v6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold v6 M8 M7 f3 g1
 simp only [k7,d6,x3,h6,K0,K8,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i1 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C2,hd,Bool.and_assoc]
 . cases i1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C2,hd,Bool.and_assoc]
theorem Ei (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   z3 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g8 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (z3 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (v6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (v6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d6,d6,ih,K5,K5]
  simp only [g8,d0,d6,List.any_append]
  cases (f3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem J5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   D2 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g3 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (D2 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (z3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d6,ih,Ei]
  simp only [g3,d0,d6,List.any_append]
  cases (g8 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Hy (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut:ℕ) (pre post:List E) :
  A5 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws a preCut pre post =
   (t1 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold A5 S7 S6 t1
 simp only [k7,d6,x3,h6,K0,K8,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases t5 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g0 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,C2,hd,Bool.and_assoc]
theorem N1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   F2 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws rem pre preCut =
    (m2 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (F2 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut a.s1)) true
   (A5 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws a preCut pre post)=_
  rw [d6,ih,Hy]
  simp only [m2,d0,d6,List.any_append]
  cases (t1 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem I3 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) :
  k8 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (c2 pre) (c2 mid)) (g1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold k8 C6 C5 f3 g1
 simp only [k7,d6,x3,n2,i6,Bool.false_and]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=by
  rw [Nat.ble_eq];change maxNext.succ - 1<=maxNext;omega
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at h ⊢
 . split_ifs at h with hp hg hf hm63 hm60
   . simp only [hp,hg,hf,hble0,hm60,Bool.not_true,Bool.false_eq_true,Bool.and_self,↓reduceIte,
      List.any_append,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true]
     left;left;left;exact h
 . split_ifs at h with hp hg hf hm63 hm60
   . simp only [hp,hg,hf,hble0,hm60,Bool.not_true,Bool.false_eq_true,Bool.and_self,↓reduceIte,
      List.any_append,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true]
     left;left;left;exact h
theorem Cu (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut0,
   n1 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (c2 pre) (c2 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [n1] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (n1 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (k8 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (k8 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [d6,d6] at h
  simp only [g8,d0,d6,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact I3 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact I3 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (c2 pre) (c2 mid)) b.s0=Nat.lor (c2 pre) (c2 (b::mid)):=by
     change ((c2 pre|||c2 mid)|||b.s0)=(c2 pre|||(b.s0|||c2 mid))
     rw [Nat.or_assoc,Nat.or_comm (c2 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Cv (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   u9 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c2 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [u9] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (u9 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (n1 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [d6] at h
  simp only [g3,d0,d6,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (c2 pre) (c2 [])=c2 pre:=by
     change c2 pre|||0=c2 pre;simp
    rw [← h0]
    exact Cu cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (c2 pre) a.s0=c2 (a::pre):=by
     change c2 pre|||a.s0=a.s0|||c2 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem G9 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pre mid post:List E) (isOr:Bool)
  (ha:g4 a) (hb:g4 b) (hpre:∀ w ∈ pre,g4 w) (hmid:∀ w ∈ mid,g4 w)
  (hpost:∀ w ∈ post,g4 w) :
  (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (c2 pre) (c2 mid)) (g1 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  k8 cell m60 (Nat.land m60 a9) guard ls pz next ws a b
   (Nat.lor (c9 pre) (c9 mid)) pre mid post isOr=true:=by
 unfold k8 C6 C5 f3 g1
 simp only [k7,d6,x3,n2,i6,Bool.false_and]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=by
  rw [Nat.ble_eq];change maxNext.succ - 1<=maxNext;omega
 have hble1:Nat.ble (Nat.succ maxNext) maxNext=false:=by
  cases h:Nat.ble (Nat.succ maxNext) maxNext
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have hble2:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext=false:=by
  cases h:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have hpm0:Nat.lor (c9 pre) (c9 mid)=(Nat.lor (a8 false pre) (a8 false mid))&&&a9:=by
  change c9 pre|||c9 mid=(a8 false pre|||a8 false mid)&&&a9
  rw [C7 hpre,C7 hmid,n2,n2,j7]
 have hpost0:c9 post=a8 false post&&&a9:=by
  rw [C7 hpost,n2]
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil] at h ⊢
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0)) =
       (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))&&&a9:=by
      change (a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)) =
       ((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&a9
      rw [ha.1,hb.1,ha.2.1,hb.2.1,k5,k5,m0,k5]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (c9 pre) (c9 mid)) (c9 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 a9)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a8 false pre|||a8 false mid)&&&a9)|||(a8 false post&&&a9)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&a9)=m60&&&a9
      rw [j7,j7];exact congrArg (·&&&a9) hm60'
     have hp':i1 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':g0 cell (Nat.land a.tt b.tt) ws=true:=by
      simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0)) =
       (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))&&&a9:=by
      change (a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)) =
       ((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&a9
      rw [ha.1,hb.1,ha.2.1,hb.2.1,j7,j7,m0,k5]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (c9 pre) (c9 mid)) (c9 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 a9)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a8 false pre|||a8 false mid)&&&a9)|||(a8 false post&&&a9)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&a9)=m60&&&a9
      rw [j7,j7];exact congrArg (·&&&a9) hm60'
     have hp':i1 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':g0 cell (Nat.lor a.tt b.tt) ws=true:=by
      simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Bs (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) (ha:g4 a) (hpre:∀ w ∈ pre,g4 w) :
  ∀ rem mid,(∀ w ∈ rem,g4 w)->(∀ w ∈ mid,g4 w) ->
   (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (c2 pre) (c2 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   n1 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre rem mid
    (Nat.lor (c9 pre) (c9 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g8] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:g4 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,g4 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g8,d0,d6,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (n1 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (c9 pre) (c9 mid)) b.s00)) true
    (k8 cell m60 (Nat.land m60 a9) guard ls pz next ws a b (Nat.lor (c9 pre) (c9 mid)) pre mid post true))
   true
   (k8 cell m60 (Nat.land m60 a9) guard ls pz next ws a b (Nat.lor (c9 pre) (c9 mid)) pre mid post false)=true
  rw [d6,d6]
  rcases h with (hf | ht) | hr
  . rw [G9 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [G9 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (c2 pre) (c2 mid)) b.s0=Nat.lor (c2 pre) (c2 (b::mid)):=by
     change ((c2 pre|||c2 mid)|||b.s0)=(c2 pre|||(b.s0|||c2 mid))
     rw [Nat.or_assoc,Nat.or_comm (c2 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (c9 pre) (c9 mid)) b.s00=Nat.lor (c9 pre) (c9 (b::mid)):=by
     change ((c9 pre|||c9 mid)|||b.s00)=(c9 pre|||(b.s00|||c9 mid))
     rw [Nat.or_assoc,Nat.or_comm (c9 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Bt (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre,(∀ w ∈ rem,g4 w)->(∀ w ∈ pre,g4 w) ->
   (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c2 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   u9 cell m60 (Nat.land m60 a9) guard ls pz next ws rem pre (c9 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g3] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:g4 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,g4 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g3,d0,d6,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (u9 cell m60 (Nat.land m60 a9) guard ls pz next ws rest (a::pre) (Nat.lor (c9 pre) a.s00)) true
   (n1 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre rest [] (c9 pre))=true
  rw [d6]
  rcases h with hi | hr
  . have h0:Nat.lor (c2 pre) (c2 [])=c2 pre:=by change c2 pre|||0=c2 pre;simp
    have h00:Nat.lor (c9 pre) (c9 [])=c9 pre:=by change c9 pre|||0=c9 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Bs cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (c2 pre) a.s0=c2 (a::pre):=by
     change c2 pre|||a.s0=a.s0|||c2 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (c9 pre) a.s00=c9 (a::pre):=by
     change c9 pre|||a.s00=a.s00|||c9 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem G8 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u7 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u7 H8 H7 f3 g1
 simp only [k7,d6,x3,n2,i6,Bool.false_and]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=by
  rw [Nat.ble_eq];change maxNext.succ - 1<=maxNext;omega
 have hble1:Nat.ble (Nat.succ maxNext) maxNext=false:=by
  cases h:Nat.ble (Nat.succ maxNext) maxNext
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have hble2:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext=false:=by
  cases h:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil]
 . cases i1 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Br (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   y4 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (y4 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (u7 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (u7 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [d6,d6,ih,G8 cell m60 guard maxNext,G8 cell m60 guard maxNext]
  simp only [g8,d0,d6,List.any_append]
  cases (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem G5 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   B3 cell m60 guard ls pz next ws rem pre preCut =
    (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (B3 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (y4 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [d6,ih,Br cell m60 guard maxNext]
  simp only [g3,d0,d6,List.any_append]
  cases (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Fc (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:N) :
  t8 cell target m60 (Nat.land m60 a9) isSmall guard nk next st0.ls st0.pz st0.ws=true ->
   (g9 target st0.ws||(h5 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true:=by
 unfold t8 h5
 simp only [k7,h6,d6,J5,N1,n2,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (v8 st0.ws) (Nat.succ (Nat.succ nk))
   . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,Bool.or_eq_true] at hrest ⊢
     exact hrest
   . simp only [hsz,↓reduceIte] at hrest ⊢
     cases hc:Nat.beq (a8 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte] at hrest ⊢
       have hlen:=Nat.beq_eq.mp hsz
       rw [hlen]
       cases isSmall
       . simp only [↓reduceIte,Bool.false_eq_true] at hrest
         exact Cv cell m60 (Nat.land m60 a9) guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] 0 hrest
       . simp only [↓reduceIte] at hrest
         rw [G5 cell m60 guard (Nat.succ nk)] at hrest
         exact hrest
theorem Dl (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:N)
  (hlow:∀ w ∈ st0.ws,g4 w) :
  (g9 target st0.ws||(h5 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true ->
   t8 cell target m60 (Nat.land m60 a9) isSmall guard nk next st0.ls st0.pz st0.ws=true:=by
 unfold t8 h5
 simp only [k7,h6,d6,J5,N1,n2,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (v8 st0.ws) (Nat.succ (Nat.succ nk))
   . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,Bool.or_eq_true] at hrest ⊢
     exact hrest
   . simp only [hsz,↓reduceIte] at hrest ⊢
     cases hc:Nat.beq (a8 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte] at hrest ⊢
       have hlen:=Nat.beq_eq.mp hsz
       rw [hlen] at hrest
       cases isSmall
       . simp only [↓reduceIte,Bool.false_eq_true]
         exact Bt cell m60 guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
       . simp only [↓reduceIte]
         rw [G5 cell m60 guard (Nat.succ nk)]
         exact hrest
theorem J8 (cell target ngoal m60 guard k:ℕ) (ls pz:ℕ) (ws:List E) :
  J cell target ngoal m60 guard (k+3) ls pz ws =
   t8 cell target m60 (Nat.land m60 a9) (Nat.ble m60 w9) guard (k+2)
    (J cell target ngoal m60 guard (k+2)) ls pz ws:=by
 unfold J;rw [t6,z8]
theorem B9 (cell target ngoal m60 guard k:ℕ) (L:List N)
  (h1:L.all (fun s=>!g9 target s.ws)=true)
  (h2:(L.flatMap (h5 cell m60 guard (k+2))).all
   (fun s=>!J cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!J cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [J8]
 have hng:g9 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [Bool.not_eq_true']
 cases h:t8 cell target m60 (Nat.land m60 a9) (Nat.ble m60 w9) guard (k+2)
   (J cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws
 . rfl
 . exfalso
   have himp:=Fc cell target m60 (Nat.ble m60 w9) guard (k+2)
    (J cell target ngoal m60 guard (k+2)) s h
   rw [hng,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨c,hc,hnc⟩:=himp
   have hm:c ∈ L.flatMap (h5 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def U (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def X (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (U l)) guard) guard &&
 Nat.beq (a8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then v2 m60 l else true)
end FastEval
section Soundness
def x2 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a4 x l<=1/\(a4 x l=1->P l)
structure c5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=i9 pairs w.tt
 hhi:w.hi=i8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&a9
 hhi0:w.hi0=w.hi&&&a9
 hs00:w.s00=w.s0&&&a9
 ha:x2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:x2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Ew {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w):g4 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) :
  x2 w.c lanes.length (fun l=>d2 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r9 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w7]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=D3 ha1 hb1
 refine ⟨h1,fun he=>(j3 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma u6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Gi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c5 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0&&&b.lo0,a.hi0&&&b.hi0,(a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [i0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Fw]
 . rw [ha.hhi,hb.hhi,Fj]
 . dsimp only;rw [ha.hlo0,hb.hlo0,k5]
 . dsimp only;rw [ha.hhi0,hb.hhi0,k5]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,k5,k5,m0,k5]
 . refine ⟨r9 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w7]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i0]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨w2 ha.hb.1,fun l hl=>?_⟩
   rw [m7]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i0,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Jw {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c5 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0|||b.lo0,a.hi0|||b.hi0,(a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [i5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gt]
 . rw [ha.hhi,hb.hhi,Gs]
 . dsimp only;rw [ha.hlo0,hb.hlo0,j7]
 . dsimp only;rw [ha.hhi0,hb.hhi0,j7]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,j7,j7,m0,k5]
 . refine ⟨w2 ha.ha.1,fun l hl=>?_⟩
   rw [m7]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r9 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w7]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m8 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m8 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Gj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c5 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&a9
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  let lo0:=m63^^^a.lo0
  let hi0:=m63^^^a.hi0
  c5 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,lo0,hi0,lo0&&&(lo0^^^hi0),a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Fx (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Fk (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . dsimp only;rw [ha.hlo0,m0]
 . dsimp only;rw [ha.hhi0,m0]
 . dsimp only;rw [ha.hlo0,ha.hhi0,m0,m0,m0,k5]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases a9.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w6 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w6 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Bz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a4 (a.c&&&b.c) l<=a4 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m7,w7]
 . exact Cn h1 h2 h3 h4
 . exact Cw h1 h2 h3 h4
lemma Fg (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Fz (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma x1 (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ez (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma r5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (h:e2 (b9 M) (d5 M) target zs (ws.map E.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [C1,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Bx (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Fg M pairs[r].1 pairs[r].2) (Fz M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w4 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w4 (hwf w hw)] at hwr;simp [hr] at hwr
lemma u8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (h:e2 (b9 M) (d5 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=m6 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [C1,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=B5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (x1 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u6 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u6 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bo {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),e2 (b9 M) (d5 M) target zs s->s.card=zs.length ->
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
  have htcard:=m6 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=B5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (x1 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases x1 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases x1 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Ez M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=B5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (x1 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c5 M pairs lanes w)
  (R S:Finset ℕ) (c3 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),c3.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->c3.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor c3 sA) (a8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d8,d8]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,C1,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w4 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w4 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d0 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d0 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w4 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Bu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c5 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (c3 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),c3.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->c3.testBit r=false/\sA.testBit r=false) ->
   v0 (2^pairs.length - 1) ws c3 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S c3 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor c3 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d8];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S c3 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (w1 (Nat.land w.hi w.s1) (fun wA=>w1 (a8 true rest) (fun suf =>
   fun c3 sA=>Bool.rec (b3 (Nat.lor c3 w.s0) (fun g2=>b3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (d9
     (Bool.rec false (v0 (2^pairs.length - 1) rest g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (v0 (2^pairs.length - 1) rest c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (v0 (2^pairs.length - 1) rest g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (v0 (2^pairs.length - 1) rest c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) (2^pairs.length - 1)))
     (Nat.beq g2 c3))))
    true (Nat.beq (Nat.lor c3 sA) (2^pairs.length - 1))))) c3 sA=true
  simp only [t6,k7,d6]
  by_cases hdone:Nat.beq (Nat.lor c3 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor c3 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d8,Nat.testBit_lor,u6 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->c3.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d8,Nat.testBit_lor,e3,y5 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor c3 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d8,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d8,Nat.testBit_lor,u6 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),c3.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d8,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d8,Nat.testBit_lor,e3,y5 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor c3 w.s0) c3=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor c3 w.s0=c3:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),c3.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d8,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d8,Nat.testBit_lor,u6 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d8,Nat.testBit_lor,e3,y5 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) c3 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) c3 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor c3 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d8,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d8,Nat.testBit_lor,u6 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d8,Nat.testBit_lor,e3,y5 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c3 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c3 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h6,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y8 rest hwf_r R (S.erase w.tt) c3 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) c3 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y8 rest hwf_r (R.erase w.tt) S (Nat.lor c3 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor c3 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma B4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (h:e2 (b9 M) (d5 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  v2 (2^pairs.length - 1) ws=true:=by
 unfold v2;rw [d6]
 by_cases h0:Nat.beq (a8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=m6 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=u8 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bo hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bu ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma H4 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e2 (b9 M) (d5 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k6 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=y3 hnd h
  simp [k6,h6,ha]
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
  . have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k6,h6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k6,h6,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k6,h6,Bool.or_eq_true,Nat.beq_eq,d8];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=y3 hnd hs'
    simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k6,h6,hx,hae]
lemma Cs {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e2 (b9 M) (d5 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  t4 M target (M^^^target) ws=true:=by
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
 . have hr1:=H4 hnd h h1
   cases ws with
   | nil=>simp [k6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [t4,k6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k6,h6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [t4,k7,h6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k6] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=m6 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨f7,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [t4,h6,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [t4,k7,h6,Bool.or_eq_true,Nat.beq_eq,e3,d8,t7]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [t4,k7,h6,Bool.or_eq_true,Nat.beq_eq,e3,d8]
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
def d4 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a4 w.c l).sum
lemma Cg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d4 ws l<=((ws.map E.tt).toFinset.filter (fun t=>d2 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d4]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l4 hwf_w).2 l hl
  simp only [d4,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>d2 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d2 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d4 at iht;omega
  . have hc0:a4 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j6 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a4 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e8 (b9 M_l) (d5 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,e0 M_l av (w.tt&&&M_l)) /\
   a4 pz l+lb_l+d4 ws l=32+u+k
lemma w5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e4 (b9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (hinv:j6 avM_fn lanes k pz ws)
  (htr:e2 (b9 M) (d5 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g6 lanes.length=g6 lanes.length:=by
 rw [u4 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Bp hsub_l ht0_l ht1_l zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=I9 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (J9 hb_all (by omega))
 have hfc:=Cg hnd hwf hl
 omega
lemma Cd {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:N),
   (c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a8 d l1)) (g1 pre (l1.reverse++acc) post) post false \/
    c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a8 d l1)) (g1 pre (l1.reverse++acc) post) post true) ->
   c ∈ g8 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,g8,List.mem_append,List.reverse_nil,t0,d8,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,g8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k4,d8,Nat.or_assoc] using hc
lemma Ce {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:N),
   (c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (g1 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (g1 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g3 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g3,List.mem_append,List.reverse_nil,t0,d8,Nat.or_zero] at hc ⊢
  left;exact Cd l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g3,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,k4,d8,Nat.or_assoc] using hc
lemma Dk {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:N),
   c ∈ t1 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (a8 d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ m2 cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m2,List.mem_append,List.reverse_nil,t0,d8,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m2,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k4,d8,Nat.or_assoc] using hc
lemma J0 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d4 l1 l=d4 l2 l :=
 (hp.map _).sum_eq
lemma Bv {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c5 M pairs lanes a) (hwf_b:c5 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b9 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j6 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a4 pz l)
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
  j6 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l<=62 /\
   a4 pz0 l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l):=by
 have hac_bl:=l4 hwf_a
 have hbc_bl:=l4 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=w2 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact r9 (r9 hwf_a.ha.1 hwf_b.ha.1) (w2 hwf_a.hb.1)
  . exact r9 (w2 hwf_a.ha.1) (r9 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a4 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m7,w7]
  . exact Dh h1 h2 h3 h4
  . exact Dm h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a4 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m7]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (C8 h1 h2).1
 have hadd:=G7 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h7 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Bz hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a4 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a4 ((pz+(a.c&&&b.c)) - nw.c) l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:a4 (a.c&&&b.c) l<=a4 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e8 (b9 M_l) (d5 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e0 M_l av' (w.tt&&&M_l)) /\
    a4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a4 a.c l+a4 b.c l+d4 r l:=by
   rw [J0 hperm l];simp only [d4,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d4 (nw::r) l=a4 nw.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a4 a.c l=0/\a4 b.c l=0
  . rcases H2 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,H1 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a4 (a.c&&&b.c) l=0:=by rw [m7,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,H5 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a4 (a.c&&&b.c) l=0:=by rw [m7,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a4 a.c l=1\/a4 b.c l=1:=by omega
    have hz_in:e0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (j3 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h0];left;simp
         . rw [i5,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [i5,h1,Nat.or_comm,m8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (j3 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h0];left;simp
         . rw [i5,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [i5,h1,m8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Dg hca1 hcb1).2 hone
      rw [m7] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d4 (nw::b::r) l=a4 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d4 (nw::a::r) l=a4 a.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d4 (nw::a::b::r) l=a4 a.c l+a4 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Cb {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c5 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d5 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j6 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a4 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j6 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l<=62/\a4 pz0 l=a4 pz l - a4 a.c l):=by
 have hac_bl:=l4 hwf_a
 have hsub0:=h7 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e8 (b9 M_l) (d5 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e0 M_l av' (w.tt&&&M_l)) /\
    a4 (pz - a.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a4 a.c l+d4 r l:=by
   rw [J0 hperm l];simp only [d4,List.map_cons,List.sum_cons]
  have hsum_nwr:d4 (nw::r) l=a4 a.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a4 a.c l=0
  . rcases H3 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,H1 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,H6 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a4 a.c l=1:=by omega
    have hz_in:e0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w6 (hL_sub _ hmem)]
     rcases (j3 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=h7 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d4 (nw::a::r) l=a4 a.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Et {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e4 (b9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (hinv:j6 avM_fn lanes (k+3) pz ws)
  (hpor:i7 (b9 M) (d5 M) target ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ h5 M (2^pairs.length - 1) (g6 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c5 M pairs lanes w) /\
    j6 avM_fn lanes (k+2) c.pz c.ws /\
    i7 (b9 M) (d5 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=u5 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=y3 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=u5 htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=m6 htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32<=a4 pz l :=
   (u4 lanes.length pz hinv.1).mp (w5 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g6 lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ i6 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold i6;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=B4 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=u8 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ g3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c5 M pairs lanes w) /\
        j6 avM_fn lanes (k+2) c.pz c.ws /\
        i7 (b9 M) (d5 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:c5 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c5 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c5 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g0 M z ws=true :=
      I7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i1 ls a.tt b.tt z=true:=Fy ls a.tt b.tt z hpor_ab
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
     let zlo0:=if isOr then a.lo0|||b.lo0 else a.lo0&&&b.lo0
     let zhi0:=if isOr then a.hi0|||b.hi0 else a.hi0&&&b.hi0
     let zs00:=zlo0&&&(zlo0^^^zhi0)
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,za,zb,zc⟩
     have hwf_nw:c5 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 zlo0 zhi0 zs00 za zb zc nw ⊢
      . subst hz_eq;exact Gi hwf_a hwf_b
      . subst hz_eq;exact Jw hwf_a hwf_b
     have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(hperm.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Bv (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c5 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map E.tt).toFinset=insert z rest:=by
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
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':j6 avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w5 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [u4 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(u4 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a4 cpz l<=a4 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=l4 hwf_a;have hbc_bl:=l4 hwf_b
       have h31:∀ j < lanes.length,31<=a4 pz0 j:=by
        intro j hj
        have hq:a4 pz0 j+a4 nw.c j=a4 pz j+a4 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(l4 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(h7 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(h7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=h7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=h7 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:a8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)=a8 d r:=by
      simp [r,J4,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ f3 M m60 gd d (k+3) ws.length ls pz ws a b (d0 d a) (d0 d b)
       (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) r post isOr:=by
      unfold f3
      have hpor':i1 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e3,d8,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,e3,d8,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':g0 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e3,d8,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)) (if d then zs1 else zs0) =
        d0 d nw|||a8 d r:=by
       rw [hbase_cut,d8,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0,
        if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0,
        Nat.land (if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0) (Nat.xor (if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0) (if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0)),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:E)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,zlo0,zhi0,zs00,za,zb,zc]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d0 d nw|||a8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e3,d8,t7] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d0 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,k4] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a8 d r) (d0 d b)) m60=true:=by
         rw [Nat.beq_eq,d8,← hcut,k4,k4]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d0 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (d0 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a8 d r) (d0 d a)) m60=true:=by
         rw [Nat.beq_eq,d8,← hcut,k4,k4]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d0 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (d0 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g3 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Ce l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g1 (l0.reverse++[]) l1.reverse post=r:=by simp [g1,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold h5;simp only [N0]
    split_ifs with htight hcut0
    . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a8 false cws=m60:=by
       intro cws hnc hwfc hfc
       have hwr:ws.length<=rest.card+2:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
        have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
        have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
       have hclen:cws.length=k+3:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
       exact u8 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
      have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=K9 hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (K6 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
    . exfalso
      have h0:=u8 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      simp [h0] at hcut0
    . have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=K9 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>r5 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (K6 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>r5 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:g0 M z ws=true :=
     I7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:t5 ls a.tt z=true:=Fb ls a.tt z (by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
     . exact Or.inr (Or.inr hlt))
    obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
    let r:=l0++post
    have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
    have hnd_ar:((a::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
    have ha_nr:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp hnd_ar).1
    have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
    have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
    have hwf_a:c5 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c5 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let m63:=m60&&&a9
    let zlo0:=m63^^^a.lo0
    let zhi0:=m63^^^a.hi0
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
    have hwf_nw:c5 M pairs lanes nw:=by
     subst hzeq
     exact Gj (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
    have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt:=by
     intro v
     have hbase:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
      ext x;simp [(hperm.map E.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
    have hli:=Cb (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
    have hstep_inv:=hli.1
    have hpz0_lt:=hli.2.1
    have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
    have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
    let cws:=if keepA then nw::a::r else nw::r
    let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
    have hnd_c:(cws.map E.tt).Nodup:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
     . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
    have hwfc:∀ w ∈ cws,c5 M pairs lanes w:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
    have hfc:(cws.map E.tt).toFinset=insert z rest:=by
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
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=w5 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [u4 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(u4 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l4 hwf_a
       have hsa:=h7 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:a8 true cws=m60:=r5 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)=a8 true r:=by
     simp [r,J4]
    have hun:⟨z,cpz,cws⟩ ∈ t1 M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (a8 true l0)) r post:=by
     unfold t1
     have hpor':t5 ls a.tt (Nat.xor M a.tt)=true:=by simpa [t7,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':g0 M (Nat.xor M a.tt) ws=true:=by simpa [t7,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
       Nat.xor (Nat.land m60 a9) a.lo0,Nat.xor (Nat.land m60 a9) a.hi0,
       Nat.land (Nat.xor (Nat.land m60 a9) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 a9) a.lo0) (Nat.xor (Nat.land m60 a9) a.hi0)),
       a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq,m63,zlo0,zhi0]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)) a.s1=d0 true nw|||a8 true r:=by
      rw [hbase_cut,d8,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d0 true nw|||a8 true r) m60=true:=by simpa [Nat.beq_eq,k4] using hcut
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
    have hmem_un:⟨z,cpz,cws⟩ ∈ m2 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ m2 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Dk l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold h5;simp only [N0]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Df {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e4 (b9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c5 M pairs lanes w) ->
   j6 avM_fn lanes k pz ws ->
   i7 (b9 M) (d5 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   J M target (M^^^target) (2^pairs.length - 1) (g6 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=y3 hnd hpor
  simp [J,t6,z8,K2,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   unfold J;rw [t6,z8]
   exact H4 hnd (u5 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    unfold J;rw [t6,z8]
    exact Cs hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (u5 hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    rw [J8]
    apply Dl M target (2^pairs.length - 1) (Nat.ble (2^pairs.length - 1) w9) (g6 lanes.length) (k+2)
     (J M target (M^^^target) (2^pairs.length - 1) (g6 lanes.length) (k+2)) ⟨ls,pz,ws⟩
     (fun w hw=>Ew (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [K2,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Et hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def l6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*l6 tt rest
def l7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*l7 tt rest
lemma Ci (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x2 (l6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [l6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold l6
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*l6 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [h8]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*l6 tt rest)/64 =
       l6 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Cj (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x2 (l7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [l7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold l7
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [h8]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l7 tt rest)/64 =
       l7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma K4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c5 M pairs lanes w) (hlen:ws.length<=63) :
  U ws < 64^lanes.length /\
  ∀ l < lanes.length,a4 (U ws) l=d4 ws l/\d4 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [U,d4,y7],by simp [d4]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l4 hwf_w
  have hadd:=G7 lanes.length w.c (U rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a4 (w.c+U rest) l=a4 w.c l+d4 rest l /\
   a4 w.c l+d4 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def d7:ℕ:=36
def d3:ℕ:=68719476735
def e1:ℕ:=653341883
lemma Fa:d3=2^d7 - 1:=by decide +kernel
lemma n0 (r:ℕ):d3.testBit r=decide (r < d7):=by
 rw [Fa,Nat.testBit_two_pow_sub_one]
def L3:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Oh (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def m1:List (List Bool):=L3.map Oh
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def F3 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def y9 (M k:ℕ):Prop:=¬ e4 (b9 M) (d5 M) (e1&&&M) k (F3 M)
def v7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (i9 pairs w.tt)&&Nat.beq w.hi (i8 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo a9)&&Nat.beq w.hi0 (Nat.land w.hi a9) &&
 Nat.beq w.s00 (Nat.land w.s0 a9) &&
 Nat.beq w.a (l6 w.tt lanes)&&Nat.beq w.b (l7 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def u0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=i9 pairs w
 let hi:=i8 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo a9
 let hi0:=Nat.land hi a9
 let s00:=Nat.land s0 a9
 let a:=l6 w lanes
 let b:=l7 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def j4:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j4 xs acc else j4 xs (x::acc)
lemma K1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:v7 M pairs lanes w=true):c5 M pairs lanes w:=by
 unfold v7 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e3,d8,t7] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Ci w.tt lanes
 . rw [hb];exact Cj w.tt lanes
def g5 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d1 (E:List (List Bool)) (i:ℕ):ℕ:=m4 (E.map fun w=>w.getD i false)
theorem Do (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j9 (E:List (List Bool)) (i r:ℕ) :
  (d1 E i).testBit r=(E.getD r []).getD i false:=by
 rw [d1,C4,Do]
theorem D1 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem D0 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Dq {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g5 w g).getD i false=w.getD i false:=by
 simp only [g5,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Dp {w:List Bool} {g:Gate} :
  (g5 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g5,List.getD_eq_getElem?_getD]
theorem J6 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g5 w g)).getD r []=if r < E.length then g5 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem D4 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d1 (E.map (fun w=>g5 w g)) i=d1 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,j9,J6]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Dq (by rw [hl _ (D1 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [D0 (Nat.le_of_not_lt h)]
theorem El {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):d1 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (D1 h)];exact hi)
 . rw [D0 (Nat.le_of_not_lt h)];rfl
theorem Ff {E:List (List Bool)} (hN:E.length=d7) (i r:ℕ) (hr:d7<=r) :
  (d1 E i).testBit r=false:=by
 rw [j9,D0 (by omega)];rfl
lemma K7 {x:ℕ} (hx:∀ r,d7<=r->x.testBit r=false):x&&&d3=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,n0]
 by_cases h:r < d7 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma L7 {x:ℕ} (hx:∀ r,d7<=r->x.testBit r=false):x|||d3=d3:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,n0]
 by_cases h:r < d7 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def D5 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d7) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d7<=r->z.testBit r=false)) :
  d1 (E.map (fun w=>g5 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,J6]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Dp (w:=E.getD r []) (g:=g)
   rw [hl _ (D1 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Eq {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d7) (av:Finset ℕ) (hinv:∀ i,e0 d3 av (d1 E i))
  (g:Gate) (hg:D5 g) :
  ∃ z,(e0 d3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b9 d3 a b) \/
    (∃ a ∈ av,z ∈ d5 d3 a)) /\
   d1 (E.map (fun w=>g5 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ff hN
 have hmk:∀ r,d7<=r->d3.testBit r=false:=fun r hr=>by rw [n0];simp;omega
 have hmk':∀ r,r < d7->d3.testBit r=true:=fun r hr=>by rw [n0];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d1 E i,Or.inl (hinv i),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨d1 E i,Or.inl (hinv i),l9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨d3^^^d1 E i,?_,l9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^d1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^d1 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d1 E i&&&d1 E j,?_,l9 hl hN _ _ ?_⟩
    . by_cases hz0:d1 E i&&&d1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d1 E i&&&d1 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,K7 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,K7 (hi i)];exact hinv i
            . by_cases he:d1 E i=d1 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d1 E i|||d1 E j,?_,l9 hl hN _ _ ?_⟩
    . by_cases hz0:d1 E i|||d1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d1 E i|||d1 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,L7 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,L7 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d1 E i=d1 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d3^^^d1 E i,?_,l9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^d1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^d1 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def x4 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g5 w g)) E
theorem Es (gs:List Gate) :
  ∀ E,x4 gs E=E.map (fun w=>gs.foldl g5 w):=by
 induction gs with
 | nil=>intro E;simp [x4]
 | cons g gs ih=>intro E;show x4 gs (E.map (fun w=>g5 w g))=_;rw [ih,List.map_map];rfl
theorem Fd (gs:List Gate) (hg:∀ g ∈ gs,D5 g)
  (ht0:e1≠0) (ht1:e1≠d3) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=d7 ->
   (∀ i,e0 d3 av (d1 E i))->∀ o,d1 (x4 gs E) o=e1 ->
   e4 (b9 d3) (d5 d3) e1 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Eq hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g5 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g5,hl w0 hw0]
  have hN':(E.map (fun w=>g5 w g)).length=d7:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,e0 d3 av (d1 (E.map (fun w=>g5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [D4 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,e0 d3 (insert z av) (d1 (E.map (fun w=>g5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D4 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,e0 d3 (insert z av) (d1 (E.map (fun w=>g5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D4 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Mf:m1.length=d7:=by decide +kernel
lemma M9:∀ w ∈ m1,w.length=12:=by decide +kernel
lemma B7:e1≠0/\e1≠d3/\e1&&&d3=e1:=by decide +kernel
lemma Fi:(List.range 12).all (fun i =>
  let x:=d1 m1 i
  Nat.beq x 0||Nat.beq x d3||(F.map (fun u=>Nat.land u d3)).contains x)=true:=by decide +kernel
lemma Fh:m4 (L3.map (fun p=>(653341883:ℕ).testBit (6*p.1.val+p.2.val)))=e1:=by decide +kernel
def m9 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ct (i j w k:Nat) :
  (m9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m9]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m9,if_pos h] using h
   . simp only [m9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m9,if_pos h] using h.symm
   . simp only [m9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m9
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m9 i j (e5 xs w)
def C0:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (C0 xs)
theorem w3 (xs:List (Nat×Nat)) (w k:Nat) :
  (e5 xs w).testBit k=w.testBit (C0 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ct i j _ k).trans (ih _)
theorem Cq (xs:List (Nat×Nat)):Function.Injective (e5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(C0 xs).surjective k
 simpa only [w3] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Cp (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a&&&b)=e5 xs a&&&e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_land]
theorem Cy (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a|||b)=e5 xs a|||e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_lor]
theorem Cr (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a^^^b)=e5 xs a^^^e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_xor]
theorem Ck (xs:List (Nat×Nat)):e5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [w3]
theorem Cf (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  e4 (b9 m) (d5 m) g k s ->
  e4 (b9 (e5 xs m)) (d5 (e5 xs m))
   (e5 xs g) k (s.image (e5 xs)):=by
 let f:=e5 xs
 have fi:Function.Injective f:=Cq xs
 have z0:f 0=0:=Ck xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Cp xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Cy xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Cr xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def e9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e4 (b9 M) (d5 M) (e1&&&M) k (e9 M A)
def v4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::v4 xs (am/2) else v4 xs (am/2)
def B (am:ℕ):List ℕ:=v4 F am
theorem a5 {M k:ℕ} (h:H M F k):y9 M k:=h
theorem Ex {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e9 M A ⊆ e9 M A':=by
 intro x hx
 simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem G6 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (y6 hb (Ex h))
theorem b4 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 G6 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem J3 (L:List ℕ):∀ (am a:ℕ),a ∈ v4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [v4] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [v4] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem a6 (am:ℕ) {M k:ℕ} (h:y9 M k):H M (B am) k :=
 G6 (fun a ha=>J3 F am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i7 (b9 M) (d5 M) (e1&&&M) 0 zs S
theorem u3 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=De hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem r7 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S hle hS hreq hpor
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S hle hS ?_ hpor
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact hreq r hr'
 . refine h1 zs S hle ?_ hreq hpor
   intro x hx
   have hxA:=hS hx
   simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def e6 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def V (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=k9 M target (List.range d7)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j4 raw []).map (u0 pairs lanes)
def l5 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=k9 M target (List.range d7)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g6 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (v7 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem I2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>e6 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (U l),l⟩:N))).all
   (fun s=>!J M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 unfold l5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,t7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k9 M target (List.range d7)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=J1 M target (List.range d7)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e4 (b9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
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
 have hl_nd:(l.map E.tt).Nodup:=by
  have hsubl:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c5 M pairs lanes w:=fun w hw =>
  K1 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i7 (b9 M) (d5 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=u5 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=m6 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=H0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=K4 hwf_l (by omega)
 have hsub_bi:=h7 lanes.length (k0 K lanes) (U l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j6 (fun M'=>e9 M' A) lanes K (binit - U l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e9 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - U l)&&&guard=guard:=by
  rw [hguard]
  exact w5 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r5 hpairs hwf_l htr'
    rw [hl,t0] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d7,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d7
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,n0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d7,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d7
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
         rw [Nat.testBit_land,n0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,B6,w8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r5 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u8 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B4 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:e6 M req l=true:=by
  simp only [e6,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>e6 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Df (avM_fn:=fun M'=>e9 M' A) ht0 ht1 hpairs hL_props K 0
  (binit - U l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (U l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !J M target ngoal m60 guard K 0 (binit - U l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Eu (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e5 xs M=M')
  (hT:e5 xs (e1&&&M)=e1&&&M')
  (hA:(e9 M A).image (e5 xs)=e9 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Cf xs M (e1&&&M) k (e9 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
def Y (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=k9 M target (List.range d7)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g6 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Db (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l5 M target ngoal m60 guard binit K lanes inpw A =
   (Y M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (v7 M (k9 M target (List.range d7)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem J2:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j4 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [j4]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [j4,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [j4,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Dc:∀ (xs acc:List ℕ),acc.Nodup->(j4 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j4];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j4,if_pos hc];exact ih acc h
  . rw [j4,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem S4 (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(u0 pairs lanes w).tt=w:=by simp [u0,t6]
theorem Er (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (u0 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,S4]
theorem K3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (V M target lanes A).map E.tt =
   j4 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Er _ _ _
theorem Em {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  v7 M pairs lanes (u0 pairs lanes y)=true:=by
 unfold v7 u0
 simp only [t6,hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem J7 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ V M target lanes A) :
  ∃ x ∈ A,w=u0 (k9 M target (List.range d7)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [V,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(J2 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem B8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Y M target ngoal m60 guard binit K lanes=true) :
  l5 M target ngoal m60 guard binit K lanes (V M target lanes A) A=true:=by
 rw [Db,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [K3];exact Dc _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=J7 hw
   exact Em (by rw [e3,e3,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((V M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [K3]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (J2 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=J7 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,(S4 _ _ _).symm⟩)
def a7 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a7 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem By {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a7 M req I:=by
 induction hsub with
 | slnil=>simp [a7]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a7,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a7 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a7]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem j2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a7 M req (V M target lanes A)).filter
   (fun l=>e6 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (U l),l⟩:N))).all
   (fun s=>!J M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchkA:=B8 (A:=A) hchk
 apply I2 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (V M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [e6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a7 M req (V M target lanes A):=By hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem b2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a7 M [] (V M target lanes A)).filter
   (X m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (U l),l⟩:N))).all
   (fun s=>!J M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine u3 (j2 (req:=[]) hchk hL ?_)
 simpa [e6] using hRoots
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Ey ha hl
theorem Dn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>e6 M req l&&X m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ i7 (b9 M) (d5 M) target 0 zs (l.map E.tt).toFinset) :
  Z M A K req:=by
 unfold l5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,t7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k9 M target (List.range d7)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=J1 M target (List.range d7)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e4 (b9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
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
 have hl_nd:(l.map E.tt).Nodup:=by
  have hsubl:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c5 M pairs lanes w:=fun w hw =>
  K1 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i7 (b9 M) (d5 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=u5 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=m6 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=H0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=K4 hwf_l (by omega)
 have hsub_bi:=h7 lanes.length (k0 K lanes) (U l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j6 (fun M'=>e9 M' A) lanes K (binit - U l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e9 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - U l)&&&guard=guard:=by
  rw [hguard]
  exact w5 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r5 hpairs hwf_l htr'
    rw [hl,t0] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d7,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d7
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,n0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d7,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d7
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
         rw [Nat.testBit_land,n0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,B6,w8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r5 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u8 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B4 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:e6 M req l=true:=by
  simp only [e6,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>e6 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem a2 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a3 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b8 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a2 (a2 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a3 (a2 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a2 (a3 h)
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a3 (a3 h)
def z6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e5 xs M) M' &&
 Nat.beq (e5 xs (Nat.land e1 M)) (Nat.land e1 M') &&
 let y0:=(z6 M A).map (e5 xs)
 let L2:=z6 M' A'
 y0.all (fun x=>L2.contains x)&&L2.all (fun x=>y0.contains x)
theorem Bm {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ z6 M A<->x ∈ e9 M A:=by
 simp only [z6,e9,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e3]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem T (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:O xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold O at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e3,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Eu xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Bm]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Bq {l inpw:List E}
  (hsub:l.Sublist inpw) (hnd:(inpw.map E.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map E.tt):l=inpw:=by
 have hle:inpw.length<=l.length:=by
  have hcard:(inpw.map E.tt).toFinset.card<=(l.map E.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
theorem c7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=V M target lanes A
       if X m60 guard binit K inpw then
        !J M target ngoal m60 guard K 0 (Nat.sub binit (U inpw)) inpw
       else true)=true) :
  Z M A K A:=by
 have hchkA:=B8 (A:=A) hchk
 apply I2 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ V M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [e6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ V M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=V M target lanes A:=Bq hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Ek (cell target ngoal m60 guard k:ℕ) (st0:N)
  (h1:!g9 target st0.ws=true)
  (h2:(h5 cell m60 guard (k+2) st0).all
   (fun s=>!J cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  !J cell target ngoal m60 guard (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=B9 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
theorem B1 {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g9 target (V M target lanes A)=true)
  (h2:(h5 M m60 guard (k+2) ⟨0,Nat.sub binit (U (V M target lanes A)),V M target lanes A⟩).all
   (fun s=>!J M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  Z M A (k+3) A:=by
 apply c7 hchk hL
 dsimp only
 split_ifs
 . exact Ek M target ngoal m60 guard k _ h1 h2
 . rfl
abbrev Bh:List (ℕ×ℕ):=[]
abbrev hU:List E:=V 1835015 1048579 Bh F
abbrev iE (k:ℕ) (s:N):Bool:=!J 1835015 1048579 786436 0x1ff 0 k s.ls s.pz s.ws
abbrev c3:List N:=((a7 1835015 [] hU).filter (X 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (U l),l⟩)
abbrev y0:List (ℕ×ℕ):=[(1835015,4)]
abbrev hV:List E:=V 119275527 101711875 y0 (B 4094)
abbrev iF (k:ℕ) (s:N):Bool:=!J 119275527 101711875 17563652 0xfffff 32 k s.ls s.pz s.ws
abbrev g2:List N:=((a7 119275527 [] hV).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (U l),l⟩)
abbrev Bi:List (ℕ×ℕ):=[]
abbrev hW:List E:=V 3407885 3145737 Bi F
abbrev iG (k:ℕ) (s:N):Bool:=!J 3407885 3145737 262148 0xff 0 k s.ls s.pz s.ws
abbrev iO:List N:=((a7 3407885 [] hW).filter (X 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (U l),l⟩)
abbrev Bj:List (ℕ×ℕ):=[(3670030,4)]
abbrev hX:List E:=V 238551054 103809034 Bj F
abbrev iH (k:ℕ) (s:N):Bool:=!J 238551054 103809034 134742020 0x3ffff 32 k s.ls s.pz s.ws
abbrev iP:List N:=((a7 238551054 [] hX).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev Bk:List (ℕ×ℕ):=[(443025024,7),(238551936,7),(374867328,6)]
abbrev hY:List E:=V 511182720 108004480 Bk (B 3967)
abbrev iI (k:ℕ) (s:N):Bool:=!J 511182720 108004480 403178240 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev iQ:List N:=((a7 511182720 [] hY).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (U l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(3670912,4)]
abbrev Zy:List E:=V 3670926 3145866 Y8 F
abbrev cE (k:ℕ) (s:N):Bool:=!J 3670926 3145866 525060 0xfffff 32 k s.ls s.pz s.ws
abbrev eK:List N:=((a7 3670926 [] Zy).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(1573254,4)]
abbrev Zz:List E:=V 5768598 5244050 Y9 F
abbrev cF (k:ℕ) (s:N):Bool:=!J 5768598 5244050 524548 0x3ffff 32 k s.ls s.pz s.ws
abbrev eL:List N:=((a7 5768598 [] Zz).filter (X 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(3670926,6),(5768598,5)]
abbrev aA:List E:=V 7866270 7341210 Z0 F
abbrev cG (k:ℕ) (s:N):Bool:=!J 7866270 7341210 525060 0xffffffff 2080 k s.ls s.pz s.ws
abbrev eM:List N:=((a7 7866270 [] aA).filter (X 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (U l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(3407885,4)]
abbrev aB:List E:=V 3408717 3145737 Z1 F
abbrev cH (k:ℕ) (s:N):Bool:=!J 3408717 3145737 262980 0xfffff 32 k s.ls s.pz s.ws
abbrev eN:List N:=((a7 3408717 [] aB).filter (X 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(238551936,6),(119275968,5)]
abbrev aC:List E:=V 255591360 103809152 Z2 F
abbrev cI (k:ℕ) (s:N):Bool:=!J 255591360 103809152 151782208 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev eO:List N:=((a7 255591360 [] aC).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (U l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(766771245,7),(221512525,7),(738200364,5),(9701733,5)]
abbrev aD:List E:=V 766774125 615514153 Z3 F
abbrev cJ (k:ℕ) (s:N):Bool:=!J 766774125 615514153 151259972 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev eP:List N:=((a7 766774125 [] aD).filter (X 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨0,Nat.sub 9054240 (U l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(374867328,6),(357827904,5),(323749056,5),(119275968,5)]
abbrev aE:List E:=V 391906752 105907328 Z4 F
abbrev cK (k:ℕ) (s:N):Bool:=!J 391906752 105907328 285999424 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev eQ:List N:=((a7 391906752 [] aE).filter (X 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨0,Nat.sub 8788064 (U l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(57996217782,8),(58888031670,8),(23997186070,7),(23997187456,7),(54539062400,7),(56706993460,7),(40812153254,7)]
abbrev aF:List E:=V 58902187446 651166898 Z5 (B 4063)
abbrev cL (k:ℕ) (s:N):Bool:=!J 58902187446 651166898 58251020548 0x7ffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev eR:List N:=((a7 58902187446 [] aF).filter (X 0x7ffffffffffffffffffffffff 2233928386592 2373548910689 9)).map (fun l=>⟨0,Nat.sub 2373548910689 (U l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(6656000,4)]
abbrev aG:List E:=V 26850201600 6361088 Z6 (B 4059)
abbrev cM (k:ℕ) (s:N):Bool:=!J 26850201600 6361088 26843840512 0xfffff 32 k s.ls s.pz s.ws
abbrev eS:List N:=((a7 26850201600 [] aG).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (U l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(426086400,5)]
abbrev aH:List E:=V 426088000 6362112 Z7 (B 4079)
abbrev cN (k:ℕ) (s:N):Bool:=!J 426088000 6362112 419725888 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev eT:List N:=((a7 426088000 [] aH).filter (X 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[]
abbrev aI:List E:=V 30064887580 66584 Z8 (B 3039)
abbrev cO (k:ℕ) (s:N):Bool:=!J 30064887580 66584 30064820996 0xffffffff 0 k s.ls s.pz s.ws
abbrev eU:List N:=((a7 30064887580 [] aI).filter (X 0xffffffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (U l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[]
abbrev aJ:List E:=V 26843649625 70681 Z9 (B 3039)
abbrev cP (k:ℕ) (s:N):Bool:=!J 26843649625 70681 26843578944 0xfffffffff 0 k s.ls s.pz s.ws
abbrev eV:List N:=((a7 26843649625 [] aJ).filter (X 0xfffffffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (U l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[]
abbrev aK:List E:=V 22548665685 70673 Aa (B 3039)
abbrev cQ (k:ℕ) (s:N):Bool:=!J 22548665685 70673 22548595012 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev eW:List N:=((a7 22548665685 [] aK).filter (X 0x7ffffffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (U l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[]
abbrev aL:List E:=V 31138633565 70681 Ab (B 4063)
abbrev cR (k:ℕ) (s:N):Bool:=!J 31138633565 70681 31138562884 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev eX:List N:=((a7 31138633565 [] aL).filter (X 0xfffffffffffffff 0 0 6)).map (fun l=>⟨0,Nat.sub 0 (U l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(26850201600,7)]
abbrev Jt:List E:=V 31146235741 7410713 S1 (B 4059)
abbrev Mc (k:ℕ) (s:N):Bool:=!J 31146235741 7410713 31138825028 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oi:List N:=((a7 31146235741 [] Jt).filter (fun l=>e6 31146235741 [] l&&X 0x7ffffffffffffffffffffffff 32 34 9 l)).map (fun l=>⟨0,Nat.sub 34 (U l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(22554084693,7),(31146233885,8),(26850203200,7),(30064887580,6),(26843649625,6),(22548665685,6),(30072225820,6)]
abbrev Ju:List E:=V 31146235741 7410713 S2 (B 3039)
abbrev Md (k:ℕ) (s:N):Bool:=!J 31146235741 7410713 31138825028 0x7ffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Oj:List N:=((a7 31146235741 [258048] Ju).filter (fun l=>e6 31146235741 [258048] l&&X 0x7ffffffffffffffffffffffff 2233928386592 2443359168610 9 l)).map (fun l=>⟨0,Nat.sub 2443359168610 (U l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(13962104845,7),(22554084693,7),(26850203200,7),(31138633565,7),(31146233885,8),(22554170688,7),(13962051597,5),(26850201600,5),(22554169344,5)]
abbrev Jv:List E:=V 31146235741 7410713 S3 (B 4063)
abbrev Me (k:ℕ) (s:N):Bool:=!J 31146235741 7410713 31138825028 0x7ffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev Ok:List N:=((a7 31146235741 [17452565520,258048] Jv).filter (fun l=>e6 31146235741 [17452565520,258048] l&&X 0x7ffffffffffffffffffffffff 9150170671482912 10293939807070370 9 l)).map (fun l=>⟨0,Nat.sub 10293939807070370 (U l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(3407885,4)]
abbrev aM:List E:=V 3408717 3145737 Ac (B 4094)
abbrev cS (k:ℕ) (s:N):Bool:=!J 3408717 3145737 262980 0xfffff 32 k s.ls s.pz s.ws
abbrev eY:List N:=((a7 3408717 [] aM).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(596379840,6),(9963942,6),(620759397,5)]
abbrev aN:List E:=V 664537575 646971555 Ad (B 2045)
abbrev cT (k:ℕ) (s:N):Bool:=!J 664537575 646971555 17566020 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev eZ:List N:=((a7 664537575 [] aN).filter (X 0x7fffffffffffffff 133152 145570 8)).map (fun l=>⟨0,Nat.sub 145570 (U l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(3461120,4)]
abbrev aO:List E:=V 221564928 70258688 Ae (B 4091)
abbrev cU (k:ℕ) (s:N):Bool:=!J 221564928 70258688 151306240 0xfffff 32 k s.ls s.pz s.ws
abbrev fA:List N:=((a7 221564928 [] aO).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (U l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(5505045,4)]
abbrev aP:List E:=V 5506389 5243921 Af (B 4094)
abbrev cV (k:ℕ) (s:N):Bool:=!J 5506389 5243921 262468 0xfffff 32 k s.ls s.pz s.ws
abbrev fB:List N:=((a7 5506389 [] aP).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(9177315,6)]
abbrev aQ:List E:=V 596379875 578814115 Ag (B 2045)
abbrev cW (k:ℕ) (s:N):Bool:=!J 596379875 578814115 17565760 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev fC:List N:=((a7 596379875 [] aQ).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(664537575,9),(647498150,7),(9320640,7),(596379875,7),(9853285,7),(620910949,7)]
abbrev aR:List E:=V 664697319 646983843 Ah (B 2045)
abbrev cX (k:ℕ) (s:N):Bool:=!J 664697319 646983843 17713476 0x7ffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev fD:List N:=((a7 664697319 [] aR).filter (X 0x7ffffffffffffffffffffffff 34905131040 38177487073 10)).map (fun l=>⟨0,Nat.sub 38177487073 (U l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(9699365,4)]
abbrev aS:List E:=V 630456357 613416993 Ai (B 4094)
abbrev cY (k:ℕ) (s:N):Bool:=!J 630456357 613416993 17039364 0x3ffff 32 k s.ls s.pz s.ws
abbrev fE:List N:=((a7 630456357 [] aS).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(9177315,6),(9318435,6)]
abbrev aT:List E:=V 9320675 8401059 Aj (B 2046)
abbrev cZ (k:ℕ) (s:N):Bool:=!J 9320675 8401059 919616 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev fF:List N:=((a7 9320675 [] aT).filter (X 0x7ffffffff 2080 2210 8)).map (fun l=>⟨0,Nat.sub 2210 (U l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(238551936,7)]
abbrev aU:List E:=V 255591360 103809152 Ak (B 4087)
abbrev dA (k:ℕ) (s:N):Bool:=!J 255591360 103809152 151782208 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev fG:List N:=((a7 255591360 [] aU).filter (X 0x7ffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(1835015,4)]
abbrev aV:List E:=V 1835463 1048707 Al F
abbrev dB (k:ℕ) (s:N):Bool:=!J 1835463 1048707 786756 0xfffff 32 k s.ls s.pz s.ws
abbrev fH:List N:=((a7 1835463 [] aV).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(1835463,6)]
abbrev aW:List E:=V 6030807 5244051 Am F
abbrev dC (k:ℕ) (s:N):Bool:=!J 6030807 5244051 786756 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev fI:List N:=((a7 6030807 [] aW).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev An:List (ℕ×ℕ):=[(477103900,7),(503318430,7),(443025050,7),(7866270,7),(374865942,6),(374867328,6),(443025024,6),(238551054,6),(3670926,6),(238551936,6)]
abbrev aX:List E:=V 511182750 108004506 An F
abbrev dD (k:ℕ) (s:N):Bool:=!J 511182750 108004506 403178244 0xfffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev fJ:List N:=((a7 511182750 [] aX).filter (X 0xfffffffffffffff 585610922974906400 622211605660571745 8)).map (fun l=>⟨0,Nat.sub 622211605660571745 (U l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(352408896,6)]
abbrev aY:List E:=V 486659904 67179520 Ao F
abbrev dE (k:ℕ) (s:N):Bool:=!J 486659904 67179520 419480384 0xffffffff 32 k s.ls s.pz s.ws
abbrev fK:List N:=((a7 486659904 [] aY).filter (X 0xffffffff 32 31 5)).map (fun l=>⟨0,Nat.sub 31 (U l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(6030807,7),(23628088704,5),(7518028231,6),(22554083349,5)]
abbrev aZ:List E:=V 24702092759 5244051 Ap F
abbrev dF (k:ℕ) (s:N):Bool:=!J 24702092759 5244051 24696848708 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev fL:List N:=((a7 24702092759 [] aZ).filter (X 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨0,Nat.sub 9050272 (U l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(511182750,9),(32220120990,8),(32715573150,8),(23997187456,7),(23997186070,7),(15270936590,7),(28360312448,7),(15036056462,7),(469763868,6)]
abbrev bA:List E:=V 32723437470 108004506 Aq F
abbrev dG (k:ℕ) (s:N):Bool:=!J 32723437470 108004506 32615432964 0xfffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev fM:List N:=((a7 32723437470 [] bA).filter (X 0xfffffffffffffffffffffffff 9150170671482912 10003531315157088 9)).map (fun l=>⟨0,Nat.sub 10003531315157088 (U l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(391906752,7),(6030807,7),(385877463,7),(374867328,6),(374865942,6),(352322901,6),(119275527,6),(1835463,6),(357826581,6),(323749056,5)]
abbrev Qt:List E:=V 391906775 105907347 S8 F
abbrev Tc (k:ℕ) (s:N):Bool:=!J 391906775 105907347 285999428 0x7fffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev Vk:List N:=((a7 391906775 [] Qt).filter (X 0x7fffffffffffffff 585610922974906400 640226004170315873 8)).map (fun l=>⟨0,Nat.sub 640226004170315873 (U l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(7635468295,7),(1835463,6)]
abbrev Qu:List E:=V 7635468743 101712003 S9 F
abbrev Td (k:ℕ) (s:N):Bool:=!J 7635468743 101712003 7533756740 0x3fffffffffffff 2080 k s.ls s.pz s.ws
abbrev Vl:List N:=((a7 7635468743 [] Qu).filter (X 0x3fffffffffffff 2080 2144 7)).map (fun l=>⟨0,Nat.sub 2144 (U l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(15270936590,7),(7635468295,7)]
abbrev Qv:List E:=V 16361717775 103809035 T0 F
abbrev Te (k:ℕ) (s:N):Bool:=!J 16361717775 103809035 16257908740 0x7fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Vm:List N:=((a7 16361717775 [] Qv).filter (X 0x7fffffffffffffff 2080 2080 7)).map (fun l=>⟨0,Nat.sub 2080 (U l),l⟩)
abbrev L9:List (ℕ×ℕ):=[(391906775,9),(22906406229,8),(25087967255,8),(23997187456,7),(25081939415,8),(1835463,7)]
abbrev Ga:List E:=V 25087968727 105907347 L9 (B 3839)
abbrev Gk (k:ℕ) (s:N):Bool:=!J 25087968727 105907347 24982061380 0x7ffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Hd:List N:=((a7 25087968727 [] Ga).filter (fun l=>e6 25087968727 [] l&&X 0x7ffffffffffffffffffffffff 34905131040 37069920352 9 l)).map (fun l=>⟨0,Nat.sub 37069920352 (U l),l⟩)
abbrev M0:List (ℕ×ℕ):=[(391906775,9),(24702092759,8),(25081939415,8),(23997186070,7),(7635468295,7),(23997187456,7),(22906404885,7),(352322901,6),(1835463,6),(323749056,5)]
abbrev Gb:List E:=V 25087968727 105907347 M0 F
abbrev Gl (k:ℕ) (s:N):Bool:=!J 25087968727 105907347 24982061380 0x7ffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev He:List N:=((a7 25087968727 [4363141380] Gb).filter (fun l=>e6 25087968727 [4363141380] l&&X 0x7ffffffffffffffffffffffff 585610922974906400 658526275703019616 9 l)).map (fun l=>⟨0,Nat.sub 658526275703019616 (U l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(352408896,7),(218157069,7),(469763868,7),(352322901,7),(469876764,7)]
abbrev Qw:List E:=V 486659933 67179545 T1 (B 4079)
abbrev Tf (k:ℕ) (s:N):Bool:=!J 486659933 67179545 419480388 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Vn:List N:=((a7 486659933 [] Qw).filter (X 0x7fffffffffffffff 545392672 579479714 9)).map (fun l=>⟨0,Nat.sub 579479714 (U l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(1835015,4)]
abbrev Qx:List E:=V 3932175 3145739 T2 F
abbrev Tg (k:ℕ) (s:N):Bool:=!J 3932175 3145739 786436 0x7fff 32 k s.ls s.pz s.ws
abbrev Vo:List N:=((a7 3932175 [] Qx).filter (X 0x7fff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(221511693,7),(119275527,7),(238551054,6),(3932175,5),(251658255,5)]
abbrev Qy:List E:=V 255590415 103809035 T3 (B 4094)
abbrev Th (k:ℕ) (s:N):Bool:=!J 255590415 103809035 151781380 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev Vp:List N:=((a7 255590415 [] Qy).filter (X 0x7ffffffff 545392672 596519009 8)).map (fun l=>⟨0,Nat.sub 596519009 (U l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(872418612,7),(822086769,6),(352322901,6)]
abbrev Qz:List E:=V 889195893 603980849 T4 (B 3069)
abbrev Ti (k:ℕ) (s:N):Bool:=!J 889195893 603980849 285215044 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev Vq:List N:=((a7 889195893 [] Qz).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (U l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(374865920,4)]
abbrev Ra:List E:=V 374865942 105906194 T5 (B 3070)
abbrev Tj (k:ℕ) (s:N):Bool:=!J 374865942 105906194 268959748 0x3ffff 32 k s.ls s.pz s.ws
abbrev Vr:List N:=((a7 374865942 [] Ra).filter (X 0x3ffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (U l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(374865942,7),(357826581,7),(323747859,6),(385875991,5)]
abbrev Rb:List E:=V 391905303 105906195 T6 (B 3070)
abbrev Tk (k:ℕ) (s:N):Bool:=!J 391905303 105906195 285999108 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev Vs:List N:=((a7 391905303 [] Rb).filter (X 0x7ffffffff 8521760 9316449 8)).map (fun l=>⟨0,Nat.sub 9316449 (U l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(620757029,4)]
abbrev Rc:List E:=V 654313959 637534371 T7 (B 3967)
abbrev Tl (k:ℕ) (s:N):Bool:=!J 654313959 637534371 16779588 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev Vt:List N:=((a7 654313959 [] Rc).filter (X 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (U l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(7866270,7),(6030807,7),(7604061,7)]
abbrev Rd:List E:=V 8128479 7341211 T8 (B 3071)
abbrev Tm (k:ℕ) (s:N):Bool:=!J 8128479 7341211 787268 0x3fffffffffffff 133152 k s.ls s.pz s.ws
abbrev Vu:List N:=((a7 8128479 [] Rd).filter (X 0x3fffffffffffff 133152 137313 8)).map (fun l=>⟨0,Nat.sub 137313 (U l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(374865920,4)]
abbrev Re:List E:=V 391906752 105907328 T9 (B 4029)
abbrev Tn (k:ℕ) (s:N):Bool:=!J 391906752 105907328 285999424 0xfffffffff 32 k s.ls s.pz s.ws
abbrev Vv:List N:=((a7 391906752 [] Re).filter (X 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (U l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(391906752,8),(460064448,7),(255591360,7),(494143296,7)]
abbrev Rf:List E:=V 528222144 108004480 U0 (B 4029)
abbrev To (k:ℕ) (s:N):Bool:=!J 528222144 108004480 420217664 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Vw:List N:=((a7 528222144 [] Rf).filter (X 0xffffffffffffff 8521760 9054369 9)).map (fun l=>⟨0,Nat.sub 9054369 (U l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(187478016,7),(221564928,6),(238608384,6)]
abbrev Rg:List E:=V 255651840 103821312 U1 (B 3567)
abbrev Tp (k:ℕ) (s:N):Bool:=!J 255651840 103821312 151830528 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev Vx:List N:=((a7 255651840 [] Rg).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (U l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(221564928,6),(187478016,6),(119304192,6),(238608384,6),(3727360,4),(3461120,4),(2928640,4),(1863680,4)]
abbrev Rh:List E:=V 255651840 103821312 U2 F
abbrev Tq (k:ℕ) (s:N):Bool:=!J 255651840 103821312 151830528 0xfffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Vy:List N:=((a7 255651840 [] Rh).filter (X 0xfffffffff 142971416741920 156374986528865 7)).map (fun l=>⟨0,Nat.sub 156374986528865 (U l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(3727374,6),(3461133,6),(2928651,5),(1863680,4),(1835015,4)]
abbrev Ri:List E:=V 3993615 3158027 U3 F
abbrev Tr (k:ℕ) (s:N):Bool:=!J 3993615 3158027 835588 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev Vz:List N:=((a7 3993615 [] Ri).filter (X 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨0,Nat.sub 579475488 (U l),l⟩)
abbrev M1:List (ℕ×ℕ):=[(221564941,9)]
abbrev Gc:List E:=V 255651855 103821323 M1 (B 3579)
abbrev Gm (k:ℕ) (s:N):Bool:=!J 255651855 103821323 151830532 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev Hf:List N:=((a7 255651855 [] Gc).filter (fun l=>e6 255651855 [] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev M2:List (ℕ×ℕ):=[(255590415,9)]
abbrev Gd:List E:=V 255651855 103821323 M2 (B 3582)
abbrev Gn (k:ℕ) (s:N):Bool:=!J 255651855 103821323 151830532 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev Hg:List N:=((a7 255651855 [258048] Gd).filter (fun l=>e6 255651855 [258048] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev M3:List (ℕ×ℕ):=[(187478016,7),(221564941,8),(238608384,6),(3993615,7),(251719695,7),(187432971,6),(221564928,6),(238551054,6)]
abbrev Ge:List E:=V 255651855 103821323 M3 (B 3583)
abbrev Go (k:ℕ) (s:N):Bool:=!J 255651855 103821323 151830532 0x7fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Hh:List N:=((a7 255651855 [63,258048] Ge).filter (fun l=>e6 255651855 [63,258048] l&&X 0x7fffffffffffffff 142971416741920 156374970021986 9 l)).map (fun l=>⟨0,Nat.sub 156374970021986 (U l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(238551936,6),(3670926,6),(170394240,4),(1573254,4)]
abbrev Rj:List E:=V 238551950 103809162 U4 (B 4093)
abbrev Ts (k:ℕ) (s:N):Bool:=!J 238551950 103809162 134742788 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev Wa:List N:=((a7 238551950 [] Rj).filter (X 0x7ffffffff 8521760 9320545 7)).map (fun l=>⟨0,Nat.sub 9320545 (U l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(9961510,4)]
abbrev Rk:List E:=V 647495718 646971426 U5 (B 4094)
abbrev Tt (k:ℕ) (s:N):Bool:=!J 647495718 646971426 524292 0x3fff 32 k s.ls s.pz s.ws
abbrev Wb:List N:=((a7 647495718 [] Rk).filter (X 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (U l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(511182720,8),(238551950,8),(6817434,6),(238551936,6),(443025024,6),(3670926,6),(469763868,6)]
abbrev Rl:List E:=V 511182750 108004506 U6 (B 3581)
abbrev Tu (k:ℕ) (s:N):Bool:=!J 511182750 108004506 403178244 0xfffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Wc:List N:=((a7 511182750 [] Rl).filter (X 0xfffffffffffffff 2233928386592 2443359172705 9)).map (fun l=>⟨0,Nat.sub 2443359172705 (U l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(1864128,7),(3461965,7),(3670926,6),(1835463,7)]
abbrev Rm:List E:=V 3994575 3158155 U7 (B 3837)
abbrev Tv (k:ℕ) (s:N):Bool:=!J 3994575 3158155 836420 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Wd:List N:=((a7 3994575 [] Rm).filter (X 0xffffffffffffffff 8521760 9058466 9)).map (fun l=>⟨0,Nat.sub 9058466 (U l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(3670030,4)]
abbrev Rn:List E:=V 15036056462 3145866 U8 (B 3935)
abbrev Tw (k:ℕ) (s:N):Bool:=!J 15036056462 3145866 15032910596 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev We:List N:=((a7 15036056462 [] Rn).filter (X 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (U l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(15270936590,8),(15270937472,8),(15036056462,8),(15267267470,7)]
abbrev Ro:List E:=V 15270937486 103809162 U9 (B 3935)
abbrev Tx (k:ℕ) (s:N):Bool:=!J 15270937486 103809162 15167128324 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Wf:List N:=((a7 15270937486 [] Ro).filter (X 0xffffffffffffff 8521760 9050209 9)).map (fun l=>⟨0,Nat.sub 9050209 (U l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(1864128,6),(2929344,6),(3670912,4),(3461120,4),(3727360,4)]
abbrev Rp:List E:=V 3994560 3158144 V0 F
abbrev Ty (k:ℕ) (s:N):Bool:=!J 3994560 3158144 836416 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev Wg:List N:=((a7 3994560 [] Rp).filter (X 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨0,Nat.sub 579479584 (U l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(3993615,7),(2929355,7),(3994560,7),(3461965,7),(3670926,6),(1835463,6),(3727374,6),(1864128,6),(2929344,6),(2928651,5),(1331205,4),(3670912,4)]
abbrev Rq:List E:=V 3994575 3158155 V1 F
abbrev Tz (k:ℕ) (s:N):Bool:=!J 3994575 3158155 836420 0xffffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev Wh:List N:=((a7 3994575 [] Rq).filter (X 0xffffffffffffffff 2398662340505216616480 2698476546784191977569 8)).map (fun l=>⟨0,Nat.sub 2698476546784191977569 (U l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(5506389,6),(3408717,6)]
abbrev Rr:List E:=V 7604061 7341081 V2 (B 4094)
abbrev Ua (k:ℕ) (s:N):Bool:=!J 7604061 7341081 262980 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev Wi:List N:=((a7 7604061 [] Rr).filter (X 0x7ffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (U l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(715653162,6),(647495718,6)]
abbrev Rs:List E:=V 783810606 649068586 V3 (B 4087)
abbrev Ub (k:ℕ) (s:N):Bool:=!J 783810606 649068586 134742020 0x7ffffff 2080 k s.ls s.pz s.ws
abbrev Wj:List N:=((a7 783810606 [] Rs).filter (X 0x7ffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (U l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(9963942,6),(3670926,6),(11012778,5)]
abbrev Rt:List E:=V 12061614 11534506 V4 (B 4094)
abbrev Uc (k:ℕ) (s:N):Bool:=!J 12061614 11534506 527108 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev Wk:List N:=((a7 12061614 [] Rt).filter (X 0x7ffffffff 133152 137248 6)).map (fun l=>⟨0,Nat.sub 137248 (U l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(3408717,5)]
abbrev Ru:List E:=V 7604061 7341081 V5 F
abbrev Ud (k:ℕ) (s:N):Bool:=!J 7604061 7341081 262980 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev Wl:List N:=((a7 7604061 [] Ru).filter (X 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (U l),l⟩)
abbrev M4:List (ℕ×ℕ):=[(715655850,7),(771754926,7),(783810606,7),(12061614,7),(9963942,6),(238551054,6),(738200364,6)]
abbrev Gf:List E:=V 783813550 649068714 M4 (B 4094)
abbrev Gp (k:ℕ) (s:N):Bool:=!J 783813550 649068714 134744836 0xfffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Hi:List N:=((a7 783813550 [] Gf).filter (fun l=>e6 783813550 [] l&&X 0xfffffffffffffff 2233928386592 2373548644449 8 l)).map (fun l=>⟨0,Nat.sub 2373548644449 (U l),l⟩)
abbrev M5:List (ℕ×ℕ):=[(715655808,6),(238551936,6),(647498150,7),(783810606,7),(771754926,7),(749731884,6)]
abbrev Gg:List E:=V 783813550 649068714 M5 (B 4079)
abbrev Gq (k:ℕ) (s:N):Bool:=!J 783813550 649068714 134744836 0xfffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Hj:List N:=((a7 783813550 [63] Gg).filter (fun l=>e6 783813550 [63] l&&X 0xfffffffffffffff 34905131040 37069658274 8 l)).map (fun l=>⟨0,Nat.sub 37069658274 (U l),l⟩)
abbrev M6:List (ℕ×ℕ):=[(3670926,6),(9963942,6),(715655808,6),(238551054,6),(771754926,6),(738200364,5),(238551936,6),(647498150,7),(715655850,7)]
abbrev Gh:List E:=V 783813550 649068714 M6 F
abbrev Gr (k:ℕ) (s:N):Bool:=!J 783813550 649068714 134744836 0xfffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev Hk:List N:=((a7 783813550 [1056964608,63] Gh).filter (fun l=>e6 783813550 [1056964608,63] l&&X 0xfffffffffffffff 9150170671482912 9436184388970658 8 l)).map (fun l=>⟨0,Nat.sub 9436184388970658 (U l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(654471207,7),(596520995,7),(647651366,7),(119304199,7),(630607909,7),(664535079,7),(620908581,6),(9850917,6),(596520960,6),(119304192,6),(10117158,6),(119275527,6)]
abbrev Rv:List E:=V 664694823 646983715 V6 F
abbrev Ue (k:ℕ) (s:N):Bool:=!J 664694823 646983715 17711108 0xfffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev Wm:List N:=((a7 664694823 [] Rv).filter (X 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8)).map (fun l=>⟨0,Nat.sub 2548578736785701869665 (U l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(903303221,9),(664694823,9)]
abbrev Rw:List E:=V 937390135 651243571 V7 F
abbrev Uf (k:ℕ) (s:N):Bool:=!J 937390135 651243571 286146564 0x7ffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Wn:List N:=((a7 937390135 [] Rw).filter (X 0x7ffffffffffffffffffffff 2080 2080 9)).map (fun l=>⟨0,Nat.sub 2080 (U l),l⟩)
abbrev N2:List (ℕ×ℕ):=[(869216256,9),(58902187446,10),(42530404839,10),(56922430837,10),(58902405174,10)]
abbrev Hz:List E:=V 68719476735 653341883 N2 (B 2015)
abbrev N3:List (ℕ×ℕ):=[(869216256,9)]
abbrev Ia:List E:=V 68719476735 653341883 N3 (B 2031)
abbrev N4:List (ℕ×ℕ):=[(869216256,9)]
abbrev Ib:List E:=V 68719476735 653341883 N4 (B 2039)
abbrev N5:List (ℕ×ℕ):=[(869216256,9)]
abbrev Ic:List E:=V 68719476735 653341883 N5 (B 2043)
abbrev N6:List (ℕ×ℕ):=[(664697319,11)]
abbrev Id:List E:=V 68719476735 653341883 N6 (B 2045)
abbrev N7:List (ℕ×ℕ):=[(9320675,9)]
abbrev Ie:List E:=V 68719476735 653341883 N7 (B 2046)
abbrev N8:List (ℕ×ℕ):=[(869216256,9)]
abbrev If:List E:=V 68719476735 653341883 N8 (B 2047)
abbrev N9:List (ℕ×ℕ):=[(56706993460,8),(32723558430,10),(56922430837,10),(55630052544,10)]
abbrev Ig:List E:=V 68719476735 653341883 N9 (B 3039)
abbrev O0:List (ℕ×ℕ):=[(486659933,10)]
abbrev Ih:List E:=V 68719476735 653341883 O0 (B 3055)
abbrev O1:List (ℕ×ℕ):=[(511182720,9)]
abbrev Ii:List E:=V 68719476735 653341883 O1 (B 3063)
abbrev O2:List (ℕ×ℕ):=[(391999488,9)]
abbrev Ij:List E:=V 68719476735 653341883 O2 (B 3067)
abbrev O3:List (ℕ×ℕ):=[(889195893,9)]
abbrev Ik:List E:=V 68719476735 653341883 O3 (B 3069)
abbrev O4:List (ℕ×ℕ):=[(391905303,9)]
abbrev Il:List E:=V 68719476735 653341883 O4 (B 3070)
abbrev O5:List (ℕ×ℕ):=[(872418612,7),(872628276,7),(392000960,9),(869219520,9),(14421495,9)]
abbrev Im:List E:=V 68719476735 653341883 O5 (B 3071)
abbrev O6:List (ℕ×ℕ):=[(15270937486,10)]
abbrev In:List E:=V 68719476735 653341883 O6 (B 3551)
abbrev O7:List (ℕ×ℕ):=[(486659933,10)]
abbrev Io:List E:=V 68719476735 653341883 O7 (B 3567)
abbrev O8:List (ℕ×ℕ):=[(255651855,10)]
abbrev Ip:List E:=V 68719476735 653341883 O8 (B 3575)
abbrev O9:List (ℕ×ℕ):=[(255651855,10)]
abbrev Iq:List E:=V 68719476735 653341883 O9 (B 3579)
abbrev P0:List (ℕ×ℕ):=[(511182750,10)]
abbrev Ir:List E:=V 68719476735 653341883 P0 (B 3581)
abbrev P1:List (ℕ×ℕ):=[(255590415,9)]
abbrev Is:List E:=V 68719476735 653341883 P1 (B 3582)
abbrev P2:List (ℕ×ℕ):=[(255651855,10)]
abbrev It:List E:=V 68719476735 653341883 P2 (B 3583)
abbrev P3:List (ℕ×ℕ):=[(255590415,9),(56922430837,10),(42530404839,10),(25088062912,10),(58902187446,10),(58902405174,10)]
abbrev Iu:List E:=V 68719476735 653341883 P3 (B 3807)
abbrev P4:List (ℕ×ℕ):=[(255590415,9)]
abbrev Iv:List E:=V 68719476735 653341883 P4 (B 3823)
abbrev P5:List (ℕ×ℕ):=[(255590415,9)]
abbrev Iw:List E:=V 68719476735 653341883 P5 (B 3831)
abbrev P6:List (ℕ×ℕ):=[(391999488,9)]
abbrev Ix:List E:=V 68719476735 653341883 P6 (B 3835)
abbrev P7:List (ℕ×ℕ):=[(3994575,10)]
abbrev Iy:List E:=V 68719476735 653341883 P7 (B 3837)
abbrev P8:List (ℕ×ℕ):=[(255590415,9)]
abbrev Iz:List E:=V 68719476735 653341883 P8 (B 3838)
abbrev P9:List (ℕ×ℕ):=[(255590415,9)]
abbrev Ja:List E:=V 68719476735 653341883 P9 (B 3839)
abbrev Q0:List (ℕ×ℕ):=[(15270937486,10)]
abbrev Jb:List E:=V 68719476735 653341883 Q0 (B 3935)
abbrev Q1:List (ℕ×ℕ):=[(511182720,9)]
abbrev Jc:List E:=V 68719476735 653341883 Q1 (B 3951)
abbrev Q2:List (ℕ×ℕ):=[(511182720,9)]
abbrev Jd:List E:=V 68719476735 653341883 Q2 (B 3959)
abbrev Q3:List (ℕ×ℕ):=[(391999488,9)]
abbrev Je:List E:=V 68719476735 653341883 Q3 (B 3963)
abbrev Q4:List (ℕ×ℕ):=[(511182720,9)]
abbrev Jf:List E:=V 68719476735 653341883 Q4 (B 3965)
abbrev Q5:List (ℕ×ℕ):=[(255590415,9)]
abbrev Jg:List E:=V 68719476735 653341883 Q5 (B 3966)
abbrev Q6:List (ℕ×ℕ):=[(511182720,9)]
abbrev Jh:List E:=V 68719476735 653341883 Q6 (B 3967)
abbrev Q7:List (ℕ×ℕ):=[(55630052544,10),(25087968727,10),(56922430837,10),(13962104845,8),(40349356069,8)]
abbrev Ji:List E:=V 68719476735 653341883 Q7 (B 3999)
abbrev Q8:List (ℕ×ℕ):=[(486659933,10)]
abbrev Jj:List E:=V 68719476735 653341883 Q8 (B 4015)
abbrev Q9:List (ℕ×ℕ):=[(2929344,7),(1835463,7),(3461133,7),(1864128,7)]
abbrev Jk:List E:=V 68719476735 653341883 Q9 (B 4023)
abbrev R0:List (ℕ×ℕ):=[(391999488,9)]
abbrev Jl:List E:=V 68719476735 653341883 R0 (B 4027)
abbrev R1:List (ℕ×ℕ):=[(528222144,10)]
abbrev Jm:List E:=V 68719476735 653341883 R1 (B 4029)
abbrev R2:List (ℕ×ℕ):=[(255590415,9)]
abbrev Jn:List E:=V 68719476735 653341883 R2 (B 4030)
abbrev R3:List (ℕ×ℕ):=[(9850917,7),(698781696,7),(221564928,7),(620908581,7),(391906775,9),(869219520,9)]
abbrev Jo:List E:=V 68719476735 653341883 R3 (B 4031)
abbrev R4:List (ℕ×ℕ):=[(58902187446,10),(58902405174,10),(32723558430,10),(55630052544,10),(42530404839,10),(32723437470,10),(56922430837,10)]
abbrev D7:List E:=V 68719476735 653341883 R4 (B 4063)
abbrev f5:List N:=h5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 ⟨0,Nat.sub 2443359172835 (U D7),D7⟩
abbrev k3:List N:=((f5.drop 5).take 1).flatMap (h5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11)
abbrev e7:List N:=((f5.drop 9).take 1).flatMap (h5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11)
abbrev R5:List (ℕ×ℕ):=[(486659933,10)]
abbrev Jp:List E:=V 68719476735 653341883 R5 (B 4079)
abbrev R6:List (ℕ×ℕ):=[(511182720,9)]
abbrev Jq:List E:=V 68719476735 653341883 R6 (B 4087)
abbrev R7:List (ℕ×ℕ):=[(391999488,9)]
abbrev Jr:List E:=V 68719476735 653341883 R7 (B 4091)
abbrev R8:List (ℕ×ℕ):=[(10385895,9),(869219520,9),(783813550,9),(889412981,9),(391906775,9)]
abbrev D8:List E:=V 68719476735 653341883 R8 (B 4093)
abbrev z4:List N:=h5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 ⟨0,Nat.sub 613566756 (U D8),D8⟩
abbrev R9:List (ℕ×ℕ):=[(255590415,9)]
abbrev Js:List E:=V 68719476735 653341883 R9 (B 4094)
abbrev S0:List (ℕ×ℕ):=[(732868608,8),(221564941,8),(10385895,9),(889412981,9),(511303710,9),(391906775,9),(392000960,9),(3994575,9),(783813550,9),(937390135,10)]
abbrev D9:List E:=V 68719476735 653341883 S0 (B 4095)
abbrev z5:List N:=h5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 ⟨0,Nat.sub 640797889837287781 (U D9),D9⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hZ:Y 1835015 1048579 786436 0x1ff 0 0 3 Bh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iA:Y 119275527 101711875 17563652 0xfffff 32 34 6 y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iB:Y 3407885 3145737 262148 0xff 0 0 3 Bi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iC:Y 238551054 103809034 134742020 0x3ffff 32 33 5 Bj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iD:Y 511182720 108004480 403178240 0x7ffffffff 133152 141409 8 Bk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bB:Y 3670926 3145866 525060 0xfffff 32 33 5 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC:Y 5768598 5244050 524548 0x3ffff 32 32 4 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bD:Y 7866270 7341210 525060 0xffffffff 2080 2144 6 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bE:Y 3408717 3145737 262980 0xfffff 32 32 4 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bF:Y 255591360 103809152 151782208 0x7ffffffff 2080 2144 6 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bG:Y 766774125 615514153 151259972 0xffffffffffffffff 8521760 9054240 7 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bH:Y 391906752 105907328 285999424 0xfffffffff 8521760 8788064 6 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bI:Y 58902187446 651166898 58251020548 0x7ffffffffffffffffffffffff 2233928386592 2373548910689 9 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:Y 26850201600 6361088 26843840512 0xfffff 32 34 6 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bK:Y 426088000 6362112 419725888 0x7ffffffff 32 33 6 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL:Y 30064887580 66584 30064820996 0xffffffff 0 0 5 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:Y 26843649625 70681 26843578944 0xfffffffff 0 0 5 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:Y 22548665685 70673 22548595012 0x7ffffffff 0 0 5 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:Y 31138633565 70681 31138562884 0xfffffffffffffff 0 0 6 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:Y 31146235741 7410713 31138825028 0x7ffffffffffffffffffffffff 32 34 9 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:Y 31146235741 7410713 31138825028 0x7ffffffffffffffffffffffff 2233928386592 2443359168610 9 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:Y 31146235741 7410713 31138825028 0x7ffffffffffffffffffffffff 9150170671482912 10293939807070370 9 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bP:Y 3408717 3145737 262980 0xfffff 32 33 5 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bQ:Y 664537575 646971555 17566020 0x7fffffffffffffff 133152 145570 8 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR:Y 221564928 70258688 151306240 0xfffff 32 34 6 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bS:Y 5506389 5243921 262468 0xfffff 32 33 5 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bT:Y 596379875 578814115 17565760 0x7ffffffff 32 32 6 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bU:Y 664697319 646983843 17713476 0x7ffffffffffffffffffffffff 34905131040 38177487073 10 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bV:Y 630456357 613416993 17039364 0x3ffff 32 33 5 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bW:Y 9320675 8401059 919616 0x7ffffffff 2080 2210 8 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bX:Y 255591360 103809152 151782208 0x7ffffffff 32 32 7 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bY:Y 1835463 1048707 786756 0xfffff 32 33 5 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bZ:Y 6030807 5244051 786756 0x7ffffffff 32 32 6 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cA:Y 511182750 108004506 403178244 0xfffffffffffffff 585610922974906400 622211605660571745 8 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cB:Y 486659904 67179520 419480384 0xffffffff 32 31 5 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cC:Y 24702092759 5244051 24696848708 0x7fffffffffffffff 8521760 9050272 7 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:Y 32723437470 108004506 32615432964 0xfffffffffffffffffffffffff 9150170671482912 10003531315157088 9 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rx:Y 391906775 105907347 285999428 0x7fffffffffffffff 585610922974906400 640226004170315873 8 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:Y 7635468743 101712003 7533756740 0x3fffffffffffff 2080 2144 7 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rz:Y 16361717775 103809035 16257908740 0x7fffffffffffffff 2080 2080 7 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:Y 25087968727 105907347 24982061380 0x7ffffffffffffffffffffffff 34905131040 37069920352 9 L9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:Y 25087968727 105907347 24982061380 0x7ffffffffffffffffffffffff 585610922974906400 658526275703019616 9 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:Y 486659933 67179545 419480388 0x7fffffffffffffff 545392672 579479714 9 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:Y 3932175 3145739 786436 0x7fff 32 32 4 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:Y 255590415 103809035 151781380 0x7ffffffff 545392672 596519009 8 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:Y 889195893 603980849 285215044 0xfffffffff 133152 141473 8 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Se:Y 374865942 105906194 268959748 0x3ffff 32 34 6 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sf:Y 391905303 105906195 285999108 0x7ffffffff 8521760 9316449 8 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sg:Y 654313959 637534371 16779588 0x7ffffffff 32 34 6 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sh:Y 8128479 7341211 787268 0x3fffffffffffff 133152 137313 8 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:Y 391906752 105907328 285999424 0xfffffffff 32 35 7 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sj:Y 528222144 108004480 420217664 0xffffffffffffff 8521760 9054369 9 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sk:Y 255651840 103821312 151830528 0xfffffffff 133152 141473 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:Y 255651840 103821312 151830528 0xfffffffff 142971416741920 156374986528865 7 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:Y 3993615 3158027 835588 0x7ffffffff 545392672 579475488 6 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Y 255651855 103821323 151830532 0x7fffffffffffffff 32 32 9 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Y 255651855 103821323 151830532 0x7fffffffffffffff 32 32 9 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Y 255651855 103821323 151830532 0x7fffffffffffffff 142971416741920 156374970021986 9 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:Y 238551950 103809162 134742788 0x7ffffffff 8521760 9320545 7 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:Y 647495718 646971426 524292 0x3fff 32 33 5 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sp:Y 511182750 108004506 403178244 0xfffffffffffffff 2233928386592 2443359172705 9 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sq:Y 3994575 3158155 836420 0xffffffffffffffff 8521760 9058466 9 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:Y 15036056462 3145866 15032910596 0x7ffffffff 32 35 7 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ss:Y 15270937486 103809162 15167128324 0xffffffffffffff 8521760 9050209 9 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:Y 3994560 3158144 836416 0x7ffffffff 545392672 579479584 6 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sv:Y 3994575 3158155 836420 0xffffffffffffffff 2398662340505216616480 2698476546784191977569 8 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sw:Y 7604061 7341081 262980 0x7ffffffff 2080 2080 6 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sx:Y 783810606 649068586 134742020 0x7ffffff 2080 2080 6 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:Y 12061614 11534506 527108 0x7ffffffff 133152 137248 6 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:Y 7604061 7341081 262980 0x7ffffffff 32 32 5 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Y 783813550 649068714 134744836 0xfffffffffffffff 2233928386592 2373548644449 8 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Y 783813550 649068714 134744836 0xfffffffffffffff 34905131040 37069658274 8 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Y 783813550 649068714 134744836 0xfffffffffffffff 9150170671482912 9436184388970658 8 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ta:Y 664694823 646983715 17711108 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tb:Y 937390135 651243571 286146564 0x7ffffffffffffffffffffff 2080 2080 9 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jx:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523236 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jy:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jz:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ka:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kb:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kc:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kd:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ke:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320677 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kf:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ki:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kj:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566886 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kp:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kq:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ks:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38177487076 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ku:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kv:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kw:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kx:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ky:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kz:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma La:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630601955 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lh:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 10119590 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lj:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268805030 13 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2443359172835 13 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566756 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 640797889837287781 13 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((O [(24,18),(18,28),(24,27),(18,26),(18,20),(20,22),(0,2),(18,21),(2,25),(0,19),(0,1),(2,10),(1,9),(0,7)] 443025024 119275527 (B 3967) (B 4094)&&O [(19,25),(25,1),(1,27),(19,20),(20,26),(19,2),(2,21),(2,18),(1,24),(2,9),(1,8),(0,7)] 238551936 119275527 (B 3967) (B 4094))&&(O [(18,19),(0,1)] 3670030 3407885 F F&&O [(27,28),(21,22),(3,10),(2,8),(1,7)] 374867328 238551054 F F))&&((O [(25,29),(25,24),(25,26),(24,27),(7,23),(10,18),(10,8),(18,9),(10,19),(9,22),(8,20),(7,21),(10,17),(9,16),(8,13),(7,12)] 869216256 511182720 (B 2047) (B 3967)&&O [(1,21),(2,19),(1,18),(0,20),(2,9),(1,8),(0,7)] 3670912 1835015 F F)&&(O [(2,8),(8,19),(2,18),(1,0),(0,7)] 1573254 1835015 F F&&O [(10,9),(10,7),(9,8),(8,4),(4,29),(7,27),(7,2),(10,26),(9,24),(8,23),(7,18),(4,22),(4,5),(3,21),(2,19),(1,0),(0,20)] 766771245 7866270 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((O [(2,3),(20,21),(8,9),(3,27),(2,26),(1,25)] 238551936 3670926 F F&&O [(3,9),(21,26),(9,25),(8,18),(3,24),(2,19),(0,7)] 119275968 3408717 F F)&&(O [(21,26),(9,24),(8,18),(3,25),(2,19),(0,7)] 221512525 255591360 F F&&O [(18,20),(21,29),(20,27),(18,26),(9,6),(6,11),(3,0),(0,5)] 738200364 3408717 F F))&&((O [(21,23),(9,11),(3,5)] 9701733 3408717 F F&&O [(9,35),(11,34),(6,32),(8,31),(5,22),(2,19),(11,27),(9,29),(9,10),(8,24),(6,26),(6,7),(5,21),(3,23),(3,4),(2,18),(0,20),(0,1)] 57996217782 766774125 F F)&&(O [(9,6),(6,11),(6,3),(3,2),(11,35),(9,0),(2,5),(8,34),(0,32),(5,31),(3,28),(2,25),(11,27),(9,26),(9,10),(8,24),(6,29),(6,7),(5,21),(3,20),(3,4),(2,18),(0,23),(0,1)] 58888031670 766774125 F F&&O [(18,0),(0,6),(6,21),(21,28),(0,3),(18,9),(0,20),(9,26),(6,2),(6,8),(3,24),(2,22),(0,10)] 357827904 3408717 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((O [(18,0),(18,20),(0,28),(20,25),(0,2),(18,8),(2,21),(6,24),(8,22),(0,3),(6,9),(3,19),(2,10),(0,7)] 323749056 3408717 F F&&O [(6,10),(24,34),(22,26),(6,8),(18,32),(10,31),(8,4),(6,2),(6,1),(4,25),(2,19),(1,7)] 23997186070 391906752 F F)&&(O [(24,34),(22,26),(18,32),(10,25),(8,19),(6,31)] 23997187456 391906752 F F&&O [(24,18),(18,6),(18,25),(6,19),(19,35),(25,7),(24,34),(19,26),(7,20),(20,31),(19,8),(18,29),(6,28),(7,22),(8,23),(7,10),(6,11)] 54539062400 391906752 F F))&&((O [(24,6),(18,25),(6,19),(19,35),(6,7),(25,34),(24,32),(18,29),(7,28),(19,11),(18,10),(11,27),(10,21),(6,5),(6,9),(7,4),(6,2),(5,26),(4,20),(2,8)] 56706993460 255591360 F F&&O [(24,6),(24,18),(6,35),(18,32),(24,31),(24,23),(23,25),(6,11),(6,7),(18,5),(11,27),(2,9),(7,21),(6,1),(5,26),(2,8),(1,20)] 40812153254 255591360 F F)&&(O [(21,20),(20,22),(3,16),(2,15),(0,12)] 6656000 3407885 F F&&O [(9,8),(8,6),(6,21),(21,20),(20,28),(9,27),(8,24),(6,22),(3,16),(2,15),(0,12)] 426086400 3408717 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((O [(28,34),(27,32),(24,30),(20,21),(8,4),(8,2),(8,0),(8,9),(4,16),(2,15),(0,12)] 22554084693 426088000 (B 4063) (B 4079)&&O [(11,34),(9,33),(6,32),(8,30),(22,5),(11,29),(9,27),(8,24),(6,26),(11,16),(9,15),(8,14),(6,12),(5,4),(4,23),(3,21),(2,18),(0,20)] 31146233885 766774125 F F)&&(O [(28,34),(27,33),(24,30)] 26850203200 426088000 (B 4063) (B 4079)&&O [(30,33),(30,32),(4,0),(0,3),(4,10),(0,6),(6,9),(3,22),(10,21),(9,20),(6,14),(4,16),(3,12),(0,15),(0,2)] 30072225820 26843649625 (B 3039) (B 3039)))&&((O [(24,33),(6,32),(18,30),(24,15),(18,25),(6,7),(18,14),(18,19),(15,27),(14,9),(9,21),(9,12),(7,3),(7,2),(6,0),(3,26),(2,8),(0,20)] 13962104845 255591360 F F&&O [(28,34),(27,32),(24,30),(20,21),(14,15),(8,9)] 22554170688 426088000 (B 4063) (B 4079))&&(O [(9,33),(8,32),(6,30)] 13962051597 3408717 F F&&O [(9,8),(8,6),(6,21),(21,20),(20,34),(9,33),(8,30),(6,22),(3,16),(2,15),(0,12)] 26850201600 3408717 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((O [(9,8),(8,6),(6,21),(21,34),(9,32),(8,30),(6,22),(3,16),(2,14),(0,12)] 22554169344 3408717 F F&&((B 3039)).all (fun a=>((B 4063)).contains a))&&(((B 3039)).all (fun a=>((B 4063)).contains a)&&((B 4063)).all (fun a=>a==17452565520||((B 3039)).contains a)))&&((((B 4063)).all (fun a=>a==258048||((B 4059)).contains a)&&O [(33,35),(33,31),(31,34),(21,20),(20,22),(22,29),(21,26),(20,25),(18,24),(15,17),(15,13),(13,16),(9,11),(9,7),(7,10),(3,5),(3,1),(1,4)] 42530404839 31146235741 (B 4063) (B 4063))&&(O [(33,35),(21,23),(15,17),(9,11),(3,5)] 56922430837 31146235741 (B 4063) (B 4063)&&O [(11,17),(10,16),(8,14),(7,13)] 58902405174 58902187446 (B 4063) (B 4063))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((O [(3,21),(3,0),(21,29),(0,25),(3,18),(18,6),(9,24),(6,23),(0,20),(6,8),(3,19),(2,11),(0,7)] 596379840 3408717 (B 2047) (B 4094)&&O [(21,23),(9,11),(3,5)] 9963942 3670926 F F)&&(O [(21,29),(20,26),(18,24),(9,11),(3,5)] 620759397 3408717 F F&&((B 2045)).all (fun a=>((B 2047)).contains a)))&&((O [(4,10),(10,22),(4,1),(22,29),(1,26),(4,2),(10,25),(2,23),(7,20),(4,11),(3,5),(2,9),(1,21)] 647498150 7866270 F F&&O [(1,21),(1,2),(2,19),(1,18),(0,20),(2,15),(1,14),(0,12)] 3461120 1835015 F F)&&(O [(23,19),(19,17),(23,12),(13,11),(19,18),(18,24),(17,14),(11,7),(14,6),(13,20),(12,26),(11,15),(7,21),(6,27)] 9320640 221564928 (B 2047) (B 4091)&&O [(21,22),(3,4)] 5505045 3407885 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((O [(0,23),(19,18),(18,6),(0,2),(0,11),(6,7),(7,20),(6,8),(4,5),(2,1),(1,22),(0,10)] 9177315 5506389 (B 2047) (B 4094)&&((B 2045)).all (fun a=>((B 2047)).contains a))&&(O [(23,17),(23,14),(23,25),(12,11),(14,5),(14,19),(17,27),(14,9),(12,21),(11,24),(9,2),(2,6),(7,0),(6,18),(5,26),(2,8),(0,20)] 9853285 255591360 F F&&O [(25,29),(25,17),(7,14),(7,12),(19,11),(14,5),(17,27),(14,9),(12,21),(11,24),(9,2),(2,6),(7,0),(6,18),(5,26),(2,8),(0,20)] 620910949 255591360 F F))&&((((B 2045)).all (fun a=>((B 2047)).contains a)&&O [(21,23),(3,5)] 9699365 3407885 F F)&&(O [(19,17),(19,13),(19,24),(17,2),(13,26),(12,20),(2,1),(1,29),(0,23)] 9318435 630456357 (B 2047) (B 4094)&&((B 2046)).all (fun a=>((B 2047)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:(((((B 2046)).all (fun a=>((B 2047)).contains a)&&O [(25,26),(24,27),(0,1),(1,2),(2,21),(2,18),(1,19),(0,20),(2,9),(1,8),(0,7)] 238551936 119275527 (B 4087) (B 4094))&&(O [(24,6),(18,25),(6,19),(19,35),(6,7),(25,34),(24,32),(18,29),(7,28),(19,11),(18,10),(11,27),(10,21),(6,5),(6,9),(7,4),(6,2),(5,26),(4,20),(2,8)] 56706993460 255591360 (B 3071) (B 4087)&&O [(20,4),(4,10),(20,22),(2,28),(8,27),(10,0),(4,6),(8,18),(0,26),(6,21),(4,1),(0,7),(2,19),(1,9),(0,3)] 477103900 6030807 F F))&&((O [(19,18),(19,20),(18,22),(22,28),(20,27),(19,26),(18,25),(7,10),(6,9),(1,4),(0,3)] 503318430 6030807 F F&&O [(2,20),(20,28),(8,27),(7,21),(3,10),(2,25),(1,22)] 443025050 7866270 F F)&&(O [(27,28),(21,22),(3,4)] 374865942 238551054 F F&&O [(9,21),(21,20),(20,28),(7,3),(9,2),(8,27),(7,1),(3,25),(2,22),(1,10)] 443025024 3670926 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:(((O [(11,34),(9,33),(6,32),(8,31),(22,5),(2,19),(11,10),(10,29),(9,27),(8,24),(6,26),(6,7),(5,4),(4,23),(3,21),(2,18),(0,20),(0,1)] 32220120990 766774125 F F&&O [(9,6),(6,21),(21,34),(8,18),(18,32),(8,3),(9,31),(8,2),(6,22),(3,19),(2,10),(0,7)] 23628088704 3408717 F F)&&(O [(19,20),(20,28),(19,26),(18,24),(1,0),(0,7),(7,16),(2,14),(1,12),(0,10)] 352408896 1835463 F F&&O [(27,15),(15,9),(9,32),(27,31),(15,30),(15,20),(20,26),(9,14),(15,8),(9,19),(15,18),(14,7),(7,2),(9,1),(9,0),(8,24),(7,12),(2,28),(1,16),(0,10)] 7518028231 486659904 F F))&&((O [(9,8),(8,6),(6,21),(21,34),(9,32),(8,30),(6,22),(3,4)] 22554083349 3408717 F F&&O [(31,34),(30,33),(19,18),(19,20),(18,22),(22,28),(20,27),(19,26),(18,25),(7,10),(6,9),(1,4),(0,3)] 32715573150 24702092759 F F)&&(O [(24,18),(18,33),(18,28),(6,22),(6,10),(24,32),(22,31),(10,26),(6,8),(18,27),(10,21),(8,3),(6,2),(6,1),(3,25),(2,19),(1,7)] 15270936590 391906752 F F&&O [(24,6),(18,27),(27,9),(6,34),(9,21),(24,33),(9,25),(21,7),(7,31),(18,28),(6,26),(9,8),(8,22),(7,20),(6,10)] 28360312448 255591360 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:(((O [(24,6),(6,18),(18,33),(24,32),(6,31),(24,3),(6,25),(6,7),(18,2),(2,27),(2,9),(7,21),(6,1),(3,26),(2,8),(1,20)] 15036056462 255591360 F F&&O [(19,18),(18,20),(20,28),(19,27),(18,26),(7,10),(6,9),(1,4),(0,3)] 469763868 1835463 F F)&&(O [(10,16),(9,15),(8,14),(7,13)] 32723558430 32723437470 F F&&O [(19,22),(22,28),(20,26),(19,25),(18,24),(7,10),(1,4)] 385877463 6030807 F F))&&((O [(19,20),(20,28),(19,26),(18,24),(7,10),(1,4)] 352322901 1835463 F F&&O [(3,2),(1,26),(3,7),(2,9),(7,8),(9,25),(8,24),(7,18),(3,0),(2,19),(1,21),(0,20)] 119275527 3670926 F F)&&(O [(9,8),(8,3),(3,28),(7,26),(7,2),(9,24),(8,22),(7,18),(3,21),(3,4),(2,19),(1,0),(0,20)] 357826581 3670926 F F&&O [(18,24),(18,6),(24,32),(6,20),(6,26),(24,8),(20,31),(20,21),(8,27),(18,9),(9,30),(8,2),(6,1),(6,0),(2,19),(1,25),(0,7)] 7635468295 255591360 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((O [(31,34),(19,28),(19,25),(20,26),(19,22),(18,24),(7,10),(1,4)] 22906406229 7635468743 F F&&O [(33,34),(27,28),(21,22),(3,4)] 25087967255 16361717775 F F)&&(O [(31,34),(19,22),(22,28),(20,26),(19,25),(18,24),(7,10),(1,4)] 25081939415 24702092759 F F&&O [(19,7),(7,6),(8,12),(19,18),(18,24),(8,2),(2,1),(12,0),(8,15),(7,21),(6,27),(2,14),(1,20),(0,26)] 1835463 221564928 (B 3839) (B 4091)))&&((O [(24,6),(6,27),(27,34),(24,21),(18,32),(24,9),(9,26),(21,30),(6,28),(18,8),(9,22),(8,4),(6,2),(6,0),(4,25),(2,19),(0,7)] 22906404885 255591360 F F&&(F).all (fun a=>a==4363141380||((B 3839)).contains a))&&(O [(32,35),(26,29),(20,23),(2,1),(1,0),(0,8),(8,17),(4,16),(2,13),(1,12),(0,11)] 55630052544 25087968727 F F&&O [(14,28),(14,15),(12,16),(16,10),(14,8),(16,20),(15,6),(14,18),(12,21),(10,26),(8,24),(6,27)] 352408896 221564928 (B 4079) (B 4091))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((O [(2,0),(15,27),(14,24),(12,26),(3,21),(2,18),(0,20)] 218157069 221564928 (B 4079) (B 4091)&&O [(14,12),(12,28),(14,10),(15,9),(12,8),(15,4),(14,3),(12,2),(10,26),(9,27),(8,24),(4,20),(3,21),(2,18)] 469763868 221564928 (B 4079) (B 4091))&&(O [(14,28),(12,10),(15,8),(14,6),(15,4),(14,2),(12,0),(10,26),(8,24),(6,27),(4,20),(2,18),(0,21)] 352322901 221564928 (B 4079) (B 4091)&&O [(14,28),(12,16),(12,3),(16,26),(15,27),(14,24),(12,2),(4,20),(3,21),(2,18)] 469876764 221564928 (B 4079) (B 4091)))&&((O [(19,27),(19,25),(20,26),(19,21),(18,24),(1,3)] 221511693 119275527 (B 4094) (B 4094)&&O [(19,21),(21,27),(20,26),(19,25),(18,24),(1,3)] 251658255 3932175 F F)&&(O [(27,24),(25,26),(24,28),(3,0),(0,1),(1,2),(2,22),(3,21),(2,18),(1,19),(0,20),(3,10),(2,9),(1,8),(0,7)] 511182720 255590415 (B 4087) (B 4094)&&O [(27,28),(21,22),(3,16),(2,14),(1,13),(0,12)] 391999488 255590415 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((O [(26,2),(26,20),(2,29),(20,28),(20,11),(2,10),(11,24),(10,0),(8,18),(0,25),(0,1),(2,19),(1,5),(0,4)] 872418612 119275527 (B 3071) (B 4094)&&O [(20,2),(2,29),(20,28),(8,24),(8,18),(8,11),(2,22),(2,5),(0,10)] 822086769 5506389 (B 3071) (B 4094))&&(((B 3069)).all (fun a=>((B 3071)).contains a)&&((B 3069)).all (fun a=>((B 3071)).contains a)))&&((O [(18,21),(21,28),(20,3),(0,2),(18,26),(3,25),(2,22),(0,19)] 374865920 3407885 F F&&O [(19,28),(19,25),(20,26),(19,22),(18,24),(1,4)] 357826581 119275527 (B 4094) (B 4094))&&(O [(2,20),(2,0),(20,28),(18,6),(0,25),(8,24),(6,19),(2,1),(1,22),(0,10)] 323747859 5506389 (B 3071) (B 4094)&&O [(19,21),(21,28),(20,26),(19,25),(18,24),(1,4),(1,3)] 385875991 3932175 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((((B 3070)).all (fun a=>((B 4094)).contains a)&&((B 3070)).all (fun a=>((B 3071)).contains a))&&(O [(26,2),(26,20),(2,29),(20,28),(20,17),(2,16),(17,24),(16,0),(14,18),(0,25),(0,1),(2,19),(1,5),(0,4)] 872628276 119275527 (B 3071) (B 4094)&&O [(4,16),(2,14),(1,13),(0,12)] 392000960 391906775 F F))&&((O [(26,29),(20,23),(2,1),(1,0),(0,8),(8,17),(4,16),(2,13),(1,12),(0,11)] 869219520 391906775 F F&&O [(21,29),(20,26),(18,24),(3,5)] 620757029 3407885 F F)&&(O [(22,21),(22,20),(22,25),(21,29),(20,26),(18,24),(10,7),(7,11),(7,9),(4,1),(1,5),(1,3)] 7604061 654313959 (B 3071) (B 3967)&&O [(21,23),(9,11),(3,5)] 14421495 8128479 (B 3071) (B 3071))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((O [(8,28),(20,22),(8,26),(9,27),(8,10),(7,25),(6,24)] 460064448 255591360 F F&&O [(15,21),(9,27),(15,16),(21,10),(15,22),(10,28),(16,26),(15,20),(10,8),(10,12),(9,6),(8,18),(6,24)] 494143296 426088000 (B 4031) (B 4079))&&(((B 4029)).all (fun a=>((B 4031)).contains a)&&O [(6,18),(18,33),(24,32),(6,31),(20,25),(18,3),(3,2),(8,27),(7,21),(6,1),(3,10),(2,28),(1,22)] 15270937486 528222144 (B 3551) (B 4029)))&&((O [(25,21),(15,27),(21,12),(15,19),(19,18),(18,24),(15,14),(14,13),(13,20),(12,26)] 187478016 221564928 (B 3583) (B 4091)&&O [(7,8),(6,0),(0,1),(1,27),(2,18),(1,19),(0,20),(8,26),(7,24),(6,21),(2,15),(1,14),(0,12)] 221564928 1835463 F F)&&(O [(20,21),(3,8),(2,9),(1,7),(9,27),(8,26),(7,25),(3,15),(2,14),(1,13)] 238608384 3670926 F F&&((B 3567)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((O [(12,3),(24,18),(12,25),(18,2),(18,19),(2,27),(2,15),(13,0),(12,21),(3,26),(2,14),(0,20)] 221564941 255651840 (B 3579) (B 3567)&&O [(8,7),(7,6),(6,20),(20,27),(8,25),(7,24),(6,21),(2,15),(1,13),(0,12)] 187478016 1835463 F F)&&(O [(1,2),(2,26),(1,7),(3,9),(7,8),(3,19),(2,21),(1,20),(9,25),(8,24),(7,18),(3,14),(2,13),(1,12)] 119304192 3670926 F F&&O [(1,21),(2,19),(1,18),(0,20),(2,15),(1,14),(0,13)] 3727360 1835015 F F))&&((O [(20,21),(2,15),(1,13),(0,12)] 2928640 1835015 F F&&O [(2,14),(1,13),(0,12)] 1863680 1835015 F F)&&(O [(21,26),(15,24),(14,18),(3,25),(2,19),(0,13)] 221564941 255651840 F F&&O [(9,15),(8,14),(7,13)] 3727374 3670926 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8:(((O [(18,19),(9,15),(8,14),(7,12),(0,1)] 3461133 3670926 F F&&O [(21,20),(20,18),(18,2),(8,19),(8,7),(7,1),(1,15),(8,13),(7,12),(2,3),(3,22),(2,0),(1,10),(0,4)] 2928651 5768598 F F)&&(O [(18,22),(18,19),(22,27),(20,26),(19,25),(18,24),(6,10),(6,7),(10,15),(8,14),(7,13),(6,12),(3,0),(0,4),(0,1)] 251719695 6030807 F F&&O [(2,27),(8,0),(20,25),(18,6),(0,24),(8,21),(6,19),(3,4),(2,1),(1,22),(0,10)] 187432971 5506389 (B 3583) (B 4094)))&&((((B 3582)).all (fun a=>((B 4094)).contains a)&&((B 3583)).all (fun a=>a==63||((B 3582)).contains a))&&(((B 3583)).all (fun a=>a==258048||((B 3579)).contains a)&&O [(19,20),(20,27),(19,2),(1,25),(1,18),(2,21),(1,9),(0,7)] 170394240 1835015 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((O [(27,9),(9,3),(9,21),(9,25),(21,7),(7,1),(1,26),(9,8),(8,2),(7,20),(3,28),(2,22),(1,10)] 511182720 238551950 (B 3583) (B 4093)&&O [(21,23),(18,19),(3,5),(0,1)] 9961510 3407885 F F)&&(O [(22,21),(21,10),(22,9),(22,23),(21,20),(20,7),(10,5),(9,2),(7,1),(5,4),(4,29),(2,26),(2,3),(1,25)] 6817434 647495718 (B 4093) (B 4094)&&((B 3581)).all (fun a=>((B 3583)).contains a)))&&((((B 3581)).all (fun a=>((B 4093)).contains a)&&((B 3581)).all (fun a=>((B 4093)).contains a))&&(O [(24,28),(25,26),(24,27),(18,10),(18,7),(18,8),(18,9),(10,3),(9,2),(8,1),(7,0),(3,22),(2,19),(1,20),(0,21)] 255590415 511182720 (B 3839) (B 3967)&&O [(4,16),(2,14),(1,13),(0,12)] 25088062912 25087968727 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2:(((O [(19,8),(13,12),(19,18),(18,24),(8,6),(13,20),(12,26),(8,15),(7,21),(6,27)] 1864128 221564928 (B 3839) (B 4091)&&O [(14,3),(12,25),(2,19),(15,27),(14,9),(12,21),(9,24),(2,6),(7,0),(6,18),(3,26),(2,8),(0,20)] 3461965 255591360 F F)&&(((B 3837)).all (fun a=>((B 3839)).contains a)&&((B 3837)).all (fun a=>((B 3839)).contains a)))&&((O [(24,18),(18,33),(18,28),(6,22),(6,10),(24,32),(22,31),(10,26),(6,8),(18,27),(10,21),(8,3),(6,2),(6,1),(3,25),(2,19),(1,7)] 15270936590 391906752 (B 3935) (B 4029)&&O [(32,33),(2,3),(20,21),(8,9),(3,27),(2,26),(1,25)] 15270937472 15036056462 (B 3935) (B 3935))&&(O [(27,28),(28,33),(27,15),(15,16),(24,32),(16,31),(12,26),(15,25),(16,8),(15,7),(12,3),(7,2),(8,6),(7,10),(6,1),(3,21),(2,18),(1,22)] 15267267470 426088000 (B 4063) (B 4079)&&((B 3935)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((O [(24,33),(6,32),(18,30),(24,15),(18,25),(6,7),(18,14),(18,19),(15,27),(14,9),(9,21),(9,12),(7,3),(7,2),(6,0),(3,26),(2,8),(0,20)] 13962104845 255591360 (B 4031) (B 4087)&&O [(6,25),(24,35),(25,32),(24,19),(18,30),(6,29),(19,17),(18,14),(17,27),(14,9),(9,21),(9,12),(7,5),(7,2),(6,0),(5,26),(2,8),(0,20)] 40349356069 255591360 (B 4031) (B 4087))&&(O [(13,7),(19,14),(15,18),(14,6),(13,20),(12,21),(9,24),(7,26),(6,27)] 2929344 221564928 (B 4087) (B 4091)&&O [(8,7),(19,6),(19,12),(19,14),(15,2),(14,1),(12,0),(8,24),(7,26),(6,27),(2,18),(1,20),(0,21)] 1835463 221564928 (B 4087) (B 4091)))&&((O [(21,15),(21,1),(15,0),(15,12),(14,2),(15,19),(14,18),(12,20),(1,25),(2,24),(1,3),(0,26)] 3461133 119275527 (B 4087) (B 4094)&&O [(13,7),(13,12),(19,14),(14,15),(15,6),(14,18),(13,20),(12,21),(8,24),(7,26),(6,27)] 1864128 221564928 (B 4087) (B 4091))&&(O [(17,14),(23,26),(14,12),(14,2),(17,24),(14,18),(12,0),(0,25),(2,19),(0,5),(0,1)] 9850917 119275527 (B 4031) (B 4094)&&O [(21,29),(21,26),(20,23),(14,18),(15,24),(14,17)] 698781696 221564928 (B 4031) (B 4091))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((O [(21,26),(15,24),(14,18)] 221564928 221564928 (B 4031) (B 4091)&&O [(26,20),(20,29),(20,2),(20,17),(2,14),(14,12),(17,24),(14,18),(12,0),(0,25),(2,19),(0,5),(0,1)] 620908581 119275527 (B 4031) (B 4094))&&(O [(21,20),(20,15),(15,2),(15,19),(8,1),(8,7),(7,13),(1,18),(8,12),(7,0),(1,9),(2,22),(2,3),(1,4),(0,10)] 2929355 6030807 F F&&O [(2,14),(1,13),(0,12)] 1864128 1835463 F F))&&((O [(20,21),(2,1),(1,0),(0,8),(8,15),(2,13),(1,12),(0,9)] 2929344 1835463 F F&&O [(14,19),(2,18),(1,12)] 1331205 1835015 F F)&&(O [(21,23),(15,17),(9,11),(3,5)] 10385895 3994575 F F&&O [(3,9),(3,21),(9,1),(1,29),(21,7),(7,27),(3,25),(9,8),(8,23),(7,20),(2,4),(4,11),(3,10),(2,5),(1,22)] 715655850 7866270 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((O [(21,18),(18,22),(22,29),(21,27),(20,26),(18,25),(9,11),(9,6),(6,10),(6,7),(3,5),(3,0),(0,4),(0,1)] 771754926 7604061 (B 4094) (B 4094)&&O [(19,27),(19,20),(23,5),(20,1),(20,21),(19,2),(5,29),(2,25),(2,3),(1,26)] 715653162 647495718 (B 4087) (B 4094))&&(O [(25,26),(5,23),(2,19),(1,20)] 647495718 647495718 (B 4087) (B 4094)&&O [(25,26),(5,23),(3,21),(2,19),(1,20)] 783810606 783810606 (B 4094) (B 4087)))&&((O [(7,23),(7,1),(7,21),(8,11),(8,2),(8,9),(7,20),(2,10),(2,5),(2,4),(2,3),(1,22)] 11012778 5768598 F F&&O [(18,20),(21,29),(20,27),(18,26),(9,6),(6,11),(3,0),(0,5)] 738200364 3408717 (B 4094) (B 4094))&&(O [(3,2),(3,1),(2,21),(21,20),(20,29),(1,9),(9,8),(8,27),(3,25),(2,23),(1,11)] 715655808 3670926 F F&&O [(23,29),(21,25),(20,26),(19,27),(1,3)] 783810606 783810606 (B 4079) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((O [(3,0),(2,4),(0,29),(4,27),(3,26),(2,25),(9,11),(9,8),(8,6),(6,10),(6,7),(4,21),(4,5),(3,20),(2,18),(0,22),(0,1)] 771754926 7604061 (B 4079) (B 4094)&&O [(2,1),(1,27),(5,29),(2,26),(1,25),(2,21),(5,23),(1,20),(2,19),(1,3)] 749731884 647495718 (B 4079) (B 4094))&&(O [(21,18),(18,22),(22,29),(21,27),(20,26),(18,25),(9,11),(9,6),(6,10),(6,7),(3,5),(3,0),(0,4),(0,1)] 771754926 7604061 F F&&(F).all (fun a=>a==1056964608||((B 4079)).contains a)))&&(((F).all (fun a=>a==63||((B 4094)).contains a)&&O [(19,20),(21,29),(20,28),(19,26),(18,24),(15,17),(13,16),(9,11),(7,10),(3,5),(1,4)] 889412981 3994575 F F)&&(O [(26,29),(20,23),(14,17)] 732868608 255651840 F F&&O [(10,16),(9,15),(8,14),(7,13)] 511303710 511182750 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((O [(21,20),(20,22),(22,29),(21,26),(20,25),(19,24),(9,8),(8,10),(10,17),(9,14),(8,13),(7,12),(3,5),(3,0),(0,4),(0,1)] 654471207 7866270 F F&&O [(21,3),(9,20),(3,29),(21,25),(20,24),(9,2),(9,8),(8,19),(1,7),(2,23),(9,18),(8,17),(7,13),(3,22),(1,12),(3,5),(2,0),(1,4),(0,10)] 596520995 7866270 F F)&&(O [(4,10),(10,22),(4,1),(22,29),(1,26),(4,7),(7,2),(7,8),(4,20),(10,25),(2,23),(8,17),(7,14),(4,13),(3,5),(2,9),(1,21)] 647651366 7866270 F F&&O [(3,15),(21,26),(2,14),(15,25),(14,19),(1,13),(3,24),(2,18),(1,0),(0,12)] 119304199 3993615 F F))&&((O [(1,13),(1,19),(13,0),(0,29),(19,26),(1,2),(2,24),(13,23),(12,20),(1,3),(3,17),(2,15),(1,5),(0,21)] 630607909 3993615 F F&&O [(3,10),(4,29),(1,26),(3,7),(2,9),(7,8),(10,25),(9,24),(8,23),(7,18),(4,22),(4,5),(3,0),(2,19),(1,21),(0,20)] 664535079 7866270 F F)&&(O [(21,29),(20,26),(19,24),(9,17),(8,14),(7,12),(3,5),(0,1)] 620908581 3670926 F F&&O [(21,23),(18,19),(9,17),(8,14),(7,12),(3,5),(0,1)] 9850917 3670926 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((O [(1,3),(3,2),(2,29),(1,25),(3,9),(7,8),(3,19),(2,21),(1,20),(9,24),(8,23),(7,18),(3,17),(2,13),(1,12)] 596520960 3670926 F F&&O [(21,23),(9,17),(8,14),(7,13),(3,5)] 10117158 3670926 F F)&&(O [(19,28),(23,29),(19,25),(20,26),(19,22),(18,24),(13,16),(1,4)] 903303221 664694823 F F&&((B 2015)).all (fun a=>((B 2047)).contains a)))&&((((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 2031)).all (fun a=>((B 2047)).contains a)&&((B 2039)).all (fun a=>((B 2047)).contains a))&&(((B 2043)).all (fun a=>((B 2047)).contains a)&&((B 3039)).all (fun a=>((B 3071)).contains a)))&&((((B 3039)).all (fun a=>((B 4063)).contains a)&&((B 3055)).all (fun a=>((B 4079)).contains a))&&(((B 3063)).all (fun a=>((B 4087)).contains a)&&((B 3067)).all (fun a=>((B 4091)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((((B 3567)).all (fun a=>((B 4079)).contains a)&&((B 3575)).all (fun a=>((B 3583)).contains a))&&(((B 3579)).all (fun a=>((B 3583)).contains a)&&((B 3807)).all (fun a=>((B 3839)).contains a)))&&((((B 3807)).all (fun a=>((B 4063)).contains a)&&((B 3807)).all (fun a=>((B 4063)).contains a))&&(((B 3807)).all (fun a=>((B 4063)).contains a)&&((B 3807)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((((B 3823)).all (fun a=>((B 3839)).contains a)&&((B 3831)).all (fun a=>((B 3839)).contains a))&&(((B 3835)).all (fun a=>((B 4091)).contains a)&&((B 3838)).all (fun a=>((B 4094)).contains a)))&&((((B 3951)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 4087)).contains a))&&(((B 3963)).all (fun a=>((B 4091)).contains a)&&((B 3965)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((((B 3966)).all (fun a=>((B 4094)).contains a)&&((B 3999)).all (fun a=>((B 4063)).contains a))&&(((B 3999)).all (fun a=>((B 4031)).contains a)&&((B 3999)).all (fun a=>((B 4031)).contains a)))&&((((B 4015)).all (fun a=>((B 4079)).contains a)&&((B 4023)).all (fun a=>((B 4087)).contains a))&&(((B 4023)).all (fun a=>((B 4087)).contains a)&&((B 4023)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v3:((((B 4023)).all (fun a=>((B 4087)).contains a)&&(((B 4027)).all (fun a=>((B 4091)).contains a)&&((B 4030)).all (fun a=>((B 4094)).contains a)))&&(!g9 653341883 D7&&(!g9 653341883 D8&&!g9 653341883 D9)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iJ:c3.all (iE 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iK:g2.all (iF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:iO.all (iG 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iM:iP.all (iH 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iN:iQ.all (iI 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dH:eK.all (cE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:eL.all (cF 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:eM.all (cG 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:eN.all (cH 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:eO.all (cI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:eP.all (cJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:eQ.all (cK 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dO:eR.all (cL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dP:eS.all (cM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:eT.all (cN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:eU.all (cO 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:eV.all (cP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:eW.all (cQ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dU:eX.all (cR 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:Oi.all (Mc 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:Oj.all (Md 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:Ok.all (Me 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:eY.all (cS 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dW:eZ.all (cT 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dX:fA.all (cU 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dY:fB.all (cV 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dZ:fC.all (cW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eA:fD.all (cX 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eB:fE.all (cY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eC:fF.all (cZ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eD:fG.all (dA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:fH.all (dB 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eF:fI.all (dC 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:fJ.all (dD 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eH:fK.all (dE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eI:fL.all (dF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eJ:fM.all (dG 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ug:Vk.all (Tc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uh:Vl.all (Td 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:Vm.all (Te 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:Hd.all (Gk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:He.all (Gl 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uj:Vn.all (Tf 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:Vo.all (Tg 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:Vp.all (Th 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:Vq.all (Ti 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:Vr.all (Tj 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:Vs.all (Tk 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:Vt.all (Tl 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:Vu.all (Tm 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:Vv.all (Tn 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:Vw.all (To 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:Vx.all (Tp 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:Vy.all (Tq 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:Vz.all (Tr 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:Hf.all (Gm 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gy:Hg.all (Gn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:Hh.all (Go 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:Wa.all (Ts 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:Wb.all (Tt 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:Wc.all (Tu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:Wd.all (Tv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:We.all (Tw 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:Wf.all (Tx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:Wg.all (Ty 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:Wh.all (Tz 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:Wi.all (Ua 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:Wj.all (Ub 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:Wk.all (Uc 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:Wl.all (Ud 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:Hi.all (Gp 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hb:Hj.all (Gq 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hc:Hk.all (Gr 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:Wm.all (Ue 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:Wn.all (Uf 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:(let inpw:=Hz;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523236 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 596523236 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:(let inpw:=Ia;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:(let inpw:=Ib;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:(let inpw:=Ic;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:(let inpw:=Id;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:(let inpw:=Ie;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:(let inpw:=If;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:(let inpw:=Ig;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320677 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9320677 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:(let inpw:=Ih;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:(let inpw:=Ii;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:(let inpw:=Ij;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:(let inpw:=Ik;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:(let inpw:=Il;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:(let inpw:=Im;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566886 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 613566886 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:(let inpw:=In;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:(let inpw:=Io;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:(let inpw:=Ip;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:(let inpw:=Iq;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:(let inpw:=Ir;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:(let inpw:=Is;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:(let inpw:=It;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:(let inpw:=Iu;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38177487076 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 13 0 (Nat.sub 38177487076 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:(let inpw:=Iv;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:(let inpw:=Iw;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:(let inpw:=Ix;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:(let inpw:=Iy;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:(let inpw:=Iz;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:(let inpw:=Ja;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:(let inpw:=Jb;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:(let inpw:=Jc;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:(let inpw:=Jd;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:(let inpw:=Je;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:(let inpw:=Jf;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:(let inpw:=Jg;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:(let inpw:=Jh;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:(let inpw:=Ji;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630601955 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 630601955 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:(let inpw:=Jj;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:(let inpw:=Jk;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 10119590 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 10119590 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:(let inpw:=Jl;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:(let inpw:=Jm;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:(let inpw:=Jn;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:(let inpw:=Jo;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268805030 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 13 0 (Nat.sub 39268805030 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fl:(f5.take 2).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fm:((f5.drop 2).take 1).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fn:((f5.drop 3).take 2).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:((f5.drop 5).take 1).all (fun s=>!g9 653341883 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dr:(k3.take 8).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ds:((k3.drop 8).take 8).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dt:((k3.drop 16).take 8).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Du:((k3.drop 24).take 8).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dv:((k3.drop 32).take 8).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dw:(k3.drop 40).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Fo:((f5.drop 5).take 1).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=B9 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 9 ((f5.drop 5).take 1) Eo (x0 k3 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 8 Dr (f9 k3 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 8 8 Ds (f9 k3 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 16 8 Dt (f9 k3 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 24 8 Du (f9 k3 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 32 8 Dv Dw)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fp:((f5.drop 6).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:((f5.drop 9).take 1).all (fun s=>!g9 653341883 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:(e7.take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:((e7.drop 3).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dz:((e7.drop 6).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ea:((e7.drop 9).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:((e7.drop 12).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:((e7.drop 15).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:((e7.drop 18).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:((e7.drop 21).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:((e7.drop 24).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:((e7.drop 27).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Di:((e7.drop 30).take 3).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dj:(e7.drop 33).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Fq:((f5.drop 9).take 1).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=B9 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 9 ((f5.drop 9).take 1) Ep (x0 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 3 Dx (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 3 3 Dy (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 6 3 Dz (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 9 3 Ea (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 12 3 Eb (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 15 3 Ec (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 18 3 Ed (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 21 3 Ee (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 24 3 Ef (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 27 3 Eg (f9 e7 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 11 s.ls s.pz s.ws) 30 3 Di Dj)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fr:(f5.drop 10).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Nx:f5.all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=x0 f5 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws) 2 Fl (f9 f5 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws) 2 1 Fm (f9 f5 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws) 3 2 Fn (f9 f5 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws) 5 1 Fo (f9 f5 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws) 6 3 Fp (f9 f5 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws) 9 1 Fq Fr)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:(let inpw:=Jp;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:(let inpw:=Jq;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:(let inpw:=Jr;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fs:(z4.take 11).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ft:(z4.drop 11).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Ob:z4.all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws)=true:=x0 z4 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws) 11 Fs Ft
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:(let inpw:=Js;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fu:(z5.take 19).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fv:(z5.drop 19).all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Od:z5.all (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 s.ls s.pz s.ws)=true:=x0 z5 (fun s=>!J 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 s.ls s.pz s.ws) 19 Fu Fv
lemma s0:H 1835015 F 3:=b2 hZ a1 iJ
lemma s1:H 119275527 (B 4094) 6:=b2 iA (G (a6 4094 (a5 s0)) a1) iK
lemma f7:H 443025024 (B 3967) 6:=T (M':=119275527) (A':=(B 4094)) [(24,18),(18,28),(24,27),(18,26),(18,20),(20,22),(0,2),(18,21),(2,25),(0,19),(0,1),(2,10),(1,9),(0,7)] (a2 (b8 p9)) s1
lemma iR:H 238551936 (B 3967) 6:=T (M':=119275527) (A':=(B 4094)) [(19,25),(25,1),(1,27),(19,20),(20,26),(19,2),(2,21),(2,18),(1,24),(2,9),(1,8),(0,7)] (a3 (b8 p9)) s1
lemma m5:H 3407885 F 3:=b2 iB a1 iL
lemma Bl:H 3670030 F 3:=T (M':=3407885) (A':=F) [(18,19),(0,1)] (a2 (b5 p9)) m5
lemma u2:H 238551054 F 5:=b2 iC (G Bl a1) iM
lemma B0:H 374867328 F 5:=T (M':=238551054) (A':=F) [(27,28),(21,22),(3,10),(2,8),(1,7)] (a3 (b5 p9)) u2
lemma y1:H 511182720 (B 3967) 8:=b2 iD (G f7 (G iR (G (a6 3967 (a5 B0)) a1))) iN
lemma y2:H 869216256 (B 2047) 8:=T (M':=511182720) (A':=(B 3967)) [(25,29),(25,24),(25,26),(24,27),(7,23),(10,18),(10,8),(18,9),(10,19),(9,22),(8,20),(7,21),(10,17),(9,16),(8,13),(7,12)] (a2 (b6 p9)) y1
lemma F4:H 3670912 F 3:=T (M':=1835015) (A':=F) [(1,21),(2,19),(1,18),(0,20),(2,9),(1,8),(0,7)] (a3 (b6 p9)) s0
lemma f2:H 3670926 F 5:=b2 bB (G F4 a1) dH
lemma Ar:H 1573254 F 3:=T (M':=1835015) (A':=F) [(2,8),(8,19),(2,18),(1,0),(0,7)] (a2 (b7 p9)) s0
lemma F5:H 5768598 F 4:=b2 bC (G Ar a1) dI
lemma l3:H 7866270 F 6:=b2 bD (G f2 (G F5 a1)) dJ
lemma fN:H 766771245 F 6:=T (M':=7866270) (A':=F) [(10,9),(10,7),(9,8),(8,4),(4,29),(7,27),(7,2),(10,26),(9,24),(8,23),(7,18),(4,22),(4,5),(3,21),(2,19),(1,0),(0,20)] (a3 (b7 p9)) l3
lemma v9:H 238551936 F 5:=T (M':=3670926) (A':=F) [(2,3),(20,21),(8,9),(3,27),(2,26),(1,25)] (a2 (b8 q0)) f2
lemma j0:H 3408717 F 4:=b2 bE (G m5 a1) dK
lemma As:H 119275968 F 4:=T (M':=3408717) (A':=F) [(3,9),(21,26),(9,25),(8,18),(3,24),(2,19),(0,7)] (a3 (b8 q0)) j0
lemma j1:H 255591360 F 6:=b2 bF (G v9 (G As a1)) dL
lemma fO:H 221512525 F 6:=T (M':=255591360) (A':=F) [(21,26),(9,24),(8,18),(3,25),(2,19),(0,7)] (a2 (b5 q0)) j1
lemma At:H 738200364 F 4:=T (M':=3408717) (A':=F) [(18,20),(21,29),(20,27),(18,26),(9,6),(6,11),(3,0),(0,5)] (a3 (b5 q0)) j0
lemma fP:H 9701733 F 4:=T (M':=3408717) (A':=F) [(21,23),(9,11),(3,5)] (a2 (b6 q0)) j0
lemma A6:H 766774125 F 7:=b2 bG (G fN (G fO (G At (G fP a1)))) dM
lemma fQ:H 57996217782 F 7:=T (M':=766774125) (A':=F) [(9,35),(11,34),(6,32),(8,31),(5,22),(2,19),(11,27),(9,29),(9,10),(8,24),(6,26),(6,7),(5,21),(3,23),(3,4),(2,18),(0,20),(0,1)] (a3 (b6 q0)) A6
lemma fR:H 58888031670 F 7:=T (M':=766774125) (A':=F) [(9,6),(6,11),(6,3),(3,2),(11,35),(9,0),(2,5),(8,34),(0,32),(5,31),(3,28),(2,25),(11,27),(9,26),(9,10),(8,24),(6,29),(6,7),(5,21),(3,20),(3,4),(2,18),(0,23),(0,1)] (a2 (b7 q0)) A6
lemma fS:H 357827904 F 4:=T (M':=3408717) (A':=F) [(18,0),(0,6),(6,21),(21,28),(0,3),(18,9),(0,20),(9,26),(6,2),(6,8),(3,24),(2,22),(0,10)] (a3 (b7 q0)) j0
lemma F6:H 323749056 F 4:=T (M':=3408717) (A':=F) [(18,0),(18,20),(0,28),(20,25),(0,2),(18,8),(2,21),(6,24),(8,22),(0,3),(6,9),(3,19),(2,10),(0,7)] (a2 (b8 q1)) j0
lemma x6:H 391906752 F 6:=b2 bH (G B0 (G fS (G F6 (G As a1)))) dN
lemma F7:H 23997186070 F 6:=T (M':=391906752) (A':=F) [(6,10),(24,34),(22,26),(6,8),(18,32),(10,31),(8,4),(6,2),(6,1),(4,25),(2,19),(1,7)] (a3 (b8 q1)) x6
lemma A7:H 23997187456 F 6:=T (M':=391906752) (A':=F) [(24,34),(22,26),(18,32),(10,25),(8,19),(6,31)] (a2 (b5 q1)) x6
lemma fT:H 54539062400 F 6:=T (M':=391906752) (A':=F) [(24,18),(18,6),(18,25),(6,19),(19,35),(25,7),(24,34),(19,26),(7,20),(20,31),(19,8),(18,29),(6,28),(7,22),(8,23),(7,10),(6,11)] (a3 (b5 q1)) x6
lemma fU:H 56706993460 F 6:=T (M':=255591360) (A':=F) [(24,6),(18,25),(6,19),(19,35),(6,7),(25,34),(24,32),(18,29),(7,28),(19,11),(18,10),(11,27),(10,21),(6,5),(6,9),(7,4),(6,2),(5,26),(4,20),(2,8)] (a2 (b6 q1)) j1
lemma fV:H 40812153254 F 6:=T (M':=255591360) (A':=F) [(24,6),(24,18),(6,35),(18,32),(24,31),(24,23),(23,25),(6,11),(6,7),(18,5),(11,27),(2,9),(7,21),(6,1),(5,26),(2,8),(1,20)] (a3 (b6 q1)) j1
lemma A8:H 58902187446 (B 4063) 9:=b2 bI (G (a6 4063 (a5 fQ)) (G (a6 4063 (a5 fR)) (G (a6 4063 (a5 F7)) (G (a6 4063 (a5 A7)) (G (a6 4063 (a5 fT)) (G (a6 4063 (a5 fU)) (G (a6 4063 (a5 fV)) a1))))))) dO
lemma fW:H 6656000 F 3:=T (M':=3407885) (A':=F) [(21,20),(20,22),(3,16),(2,15),(0,12)] (a2 (b7 q1)) m5
lemma fX:H 26850201600 (B 4059) 6:=b2 bJ (G (a6 4059 (a5 fW)) a1) dP
lemma fY:H 426086400 F 4:=T (M':=3408717) (A':=F) [(9,8),(8,6),(6,21),(21,20),(20,28),(9,27),(8,24),(6,22),(3,16),(2,15),(0,12)] (a3 (b7 q1)) j0
lemma x7:H 426088000 (B 4079) 6:=b2 bK (G (a6 4079 (a5 fY)) a1) dQ
lemma Au:H 22554084693 (B 4063) 6:=T (M':=426088000) (A':=(B 4079)) [(28,34),(27,32),(24,30),(20,21),(8,4),(8,2),(8,0),(8,9),(4,16),(2,15),(0,12)] (a2 (b8 q2)) x7
lemma Av:H 31146233885 F 7:=T (M':=766774125) (A':=F) [(11,34),(9,33),(6,32),(8,30),(22,5),(11,29),(9,27),(8,24),(6,26),(11,16),(9,15),(8,14),(6,12),(5,4),(4,23),(3,21),(2,18),(0,20)] (a3 (b8 q2)) A6
lemma Aw:H 26850203200 (B 4063) 6:=T (M':=426088000) (A':=(B 4079)) [(28,34),(27,33),(24,30)] (a2 (b5 q2)) x7
lemma fZ:H 30064887580 (B 3039) 5:=b2 bL a1 dR
lemma Ax:H 26843649625 (B 3039) 5:=b2 bM a1 dS
lemma gA:H 22548665685 (B 3039) 5:=b2 bN a1 dT
lemma gB:H 30072225820 (B 3039) 5:=T (M':=26843649625) (A':=(B 3039)) [(30,33),(30,32),(4,0),(0,3),(4,10),(0,6),(6,9),(3,22),(10,21),(9,20),(6,14),(4,16),(3,12),(0,15),(0,2)] (a3 (b5 q2)) Ax
lemma gC:H 13962104845 F 6:=T (M':=255591360) (A':=F) [(24,33),(6,32),(18,30),(24,15),(18,25),(6,7),(18,14),(18,19),(15,27),(14,9),(9,21),(9,12),(7,3),(7,2),(6,0),(3,26),(2,8),(0,20)] (a2 (b6 q2)) j1
lemma gD:H 31138633565 (B 4063) 6:=b2 bO a1 dU
lemma gE:H 22554170688 (B 4063) 6:=T (M':=426088000) (A':=(B 4079)) [(28,34),(27,32),(24,30),(20,21),(14,15),(8,9)] (a3 (b6 q2)) x7
lemma gF:H 13962051597 F 4:=T (M':=3408717) (A':=F) [(9,33),(8,32),(6,30)] (a2 (b7 q2)) j0
lemma gG:H 26850201600 F 4:=T (M':=3408717) (A':=F) [(9,8),(8,6),(6,21),(21,20),(20,34),(9,33),(8,30),(6,22),(3,16),(2,15),(0,12)] (a3 (b7 q2)) j0
lemma gH:H 22554169344 F 4:=T (M':=3408717) (A':=F) [(9,8),(8,6),(6,21),(21,34),(9,32),(8,30),(6,22),(3,16),(2,14),(0,12)] (a2 (b8 q3)) j0
lemma Qj:Z 31146235741 (B 4059) 9 []:=j2 Qp (G fX a1) Oe
lemma Qk:Z 31146235741 (B 3039) 9 [258048]:=j2 Qq (G (b4 (a3 (b8 q3)) Au) (G (a6 3039 (a5 Av)) (G (b4 (a2 (b5 q3)) Aw) (G fZ (G Ax (G gA (G gB a1))))))) Of
lemma Ql:Z 31146235741 (B 4063) 9 [17452565520,258048]:=j2 Qr (G (a6 4063 (a5 gC)) (G Au (G Aw (G gD (G (a6 4063 (a5 Av)) (G gE (G (a6 4063 (a5 gF)) (G (a6 4063 (a5 gG)) (G (a6 4063 (a5 gH)) a1))))))))) Og
lemma Qm:Z 31146235741 (B 4063) 9 [258048]:=r7 17452565520 (a3 (b5 q3)) Qk Ql
lemma Qn:Z 31146235741 (B 4063) 9 []:=r7 258048 (a2 (b6 q3)) Qj Qm
lemma Ay:H 31146235741 (B 4063) 9:=u3 Qn
lemma F8:H 42530404839 (B 4063) 9:=T (M':=31146235741) (A':=(B 4063)) [(33,35),(33,31),(31,34),(21,20),(20,22),(22,29),(21,26),(20,25),(18,24),(15,17),(15,13),(13,16),(9,11),(9,7),(7,10),(3,5),(3,1),(1,4)] (a3 (b6 q3)) Ay
lemma x8:H 56922430837 (B 4063) 9:=T (M':=31146235741) (A':=(B 4063)) [(33,35),(21,23),(15,17),(9,11),(3,5)] (a2 (b7 q3)) Ay
lemma F9:H 58902405174 (B 4063) 9:=T (M':=58902187446) (A':=(B 4063)) [(11,17),(10,16),(8,14),(7,13)] (a3 (b7 q3)) A8
lemma G0:H 3408717 (B 4094) 5:=b2 bP (G (a6 4094 (a5 m5)) a1) dV
lemma gI:H 596379840 (B 2047) 5:=T (M':=3408717) (A':=(B 4094)) [(3,21),(3,0),(21,29),(0,25),(3,18),(18,6),(9,24),(6,23),(0,20),(6,8),(3,19),(2,11),(0,7)] (a2 (b8 q4)) G0
lemma A9:H 9963942 F 5:=T (M':=3670926) (A':=F) [(21,23),(9,11),(3,5)] (a3 (b8 q4)) f2
lemma gJ:H 620759397 F 4:=T (M':=3408717) (A':=F) [(21,29),(20,26),(18,24),(9,11),(3,5)] (a2 (b5 q4)) j0
lemma gK:H 664537575 (B 2045) 8:=b2 bQ (G (b4 (a3 (b5 q4)) gI) (G (a6 2045 (a5 A9)) (G (a6 2045 (a5 gJ)) a1))) dW
lemma G1:H 647498150 F 6:=T (M':=7866270) (A':=F) [(4,10),(10,22),(4,1),(22,29),(1,26),(4,2),(10,25),(2,23),(7,20),(4,11),(3,5),(2,9),(1,21)] (a2 (b6 q4)) l3
lemma G2:H 3461120 F 3:=T (M':=1835015) (A':=F) [(1,21),(1,2),(2,19),(1,18),(0,20),(2,15),(1,14),(0,12)] (a3 (b6 q4)) s0
lemma i2:H 221564928 (B 4091) 6:=b2 bR (G (a6 4091 (a5 G2)) a1) dX
lemma gL:H 9320640 (B 2047) 6:=T (M':=221564928) (A':=(B 4091)) [(23,19),(19,17),(23,12),(13,11),(19,18),(18,24),(17,14),(11,7),(14,6),(13,20),(12,26),(11,15),(7,21),(6,27)] (a2 (b7 q4)) i2
lemma gM:H 5505045 F 3:=T (M':=3407885) (A':=F) [(21,22),(3,4)] (a3 (b7 q4)) m5
lemma x9:H 5506389 (B 4094) 5:=b2 bS (G (a6 4094 (a5 gM)) a1) dY
lemma Az:H 9177315 (B 2047) 5:=T (M':=5506389) (A':=(B 4094)) [(0,23),(19,18),(18,6),(0,2),(0,11),(6,7),(7,20),(6,8),(4,5),(2,1),(1,22),(0,10)] (a2 (b8 q5)) x9
lemma gN:H 596379875 (B 2045) 6:=b2 bT (G (b4 (a3 (b8 q5)) Az) a1) dZ
lemma gO:H 9853285 F 6:=T (M':=255591360) (A':=F) [(23,17),(23,14),(23,25),(12,11),(14,5),(14,19),(17,27),(14,9),(12,21),(11,24),(9,2),(2,6),(7,0),(6,18),(5,26),(2,8),(0,20)] (a2 (b5 q5)) j1
lemma gP:H 620910949 F 6:=T (M':=255591360) (A':=F) [(25,29),(25,17),(7,14),(7,12),(19,11),(14,5),(17,27),(14,9),(12,21),(11,24),(9,2),(2,6),(7,0),(6,18),(5,26),(2,8),(0,20)] (a3 (b5 q5)) j1
lemma gQ:H 664697319 (B 2045) 10:=b2 bU (G gK (G (a6 2045 (a5 G1)) (G (b4 (a2 (b6 q5)) gL) (G gN (G (a6 2045 (a5 gO)) (G (a6 2045 (a5 gP)) a1)))))) eA
lemma gR:H 9699365 F 3:=T (M':=3407885) (A':=F) [(21,23),(3,5)] (a3 (b6 q5)) m5
lemma gS:H 630456357 (B 4094) 5:=b2 bV (G (a6 4094 (a5 gR)) a1) eB
lemma gT:H 9318435 (B 2047) 5:=T (M':=630456357) (A':=(B 4094)) [(19,17),(19,13),(19,24),(17,2),(13,26),(12,20),(2,1),(1,29),(0,23)] (a2 (b7 q5)) gS
lemma gU:H 9320675 (B 2046) 8:=b2 bW (G (b4 (a3 (b7 q5)) Az) (G (b4 (a2 (b8 q6)) gT) a1)) eC
lemma gV:H 238551936 (B 4087) 6:=T (M':=119275527) (A':=(B 4094)) [(25,26),(24,27),(0,1),(1,2),(2,21),(2,18),(1,19),(0,20),(2,9),(1,8),(0,7)] (a3 (b8 q6)) s1
lemma G3:H 255591360 (B 4087) 7:=b2 bX (G gV a1) eD
lemma gW:H 56706993460 (B 3071) 7:=T (M':=255591360) (A':=(B 4087)) [(24,6),(18,25),(6,19),(19,35),(6,7),(25,34),(24,32),(18,29),(7,28),(19,11),(18,10),(11,27),(10,21),(6,5),(6,9),(7,4),(6,2),(5,26),(4,20),(2,8)] (a2 (b5 q6)) G3
lemma j8:H 1835463 F 5:=b2 bY (G s0 a1) eE
lemma r3:H 6030807 F 6:=b2 bZ (G j8 a1) eF
lemma gX:H 477103900 F 6:=T (M':=6030807) (A':=F) [(20,4),(4,10),(20,22),(2,28),(8,27),(10,0),(4,6),(8,18),(0,26),(6,21),(4,1),(0,7),(2,19),(1,9),(0,3)] (a3 (b5 q6)) r3
lemma gY:H 503318430 F 6:=T (M':=6030807) (A':=F) [(19,18),(19,20),(18,22),(22,28),(20,27),(19,26),(18,25),(7,10),(6,9),(1,4),(0,3)] (a2 (b6 q6)) r3
lemma gZ:H 443025050 F 6:=T (M':=7866270) (A':=F) [(2,20),(20,28),(8,27),(7,21),(3,10),(2,25),(1,22)] (a3 (b6 q6)) l3
lemma Ba:H 374865942 F 5:=T (M':=238551054) (A':=F) [(27,28),(21,22),(3,4)] (a2 (b7 q6)) u2
lemma Bb:H 443025024 F 5:=T (M':=3670926) (A':=F) [(9,21),(21,20),(20,28),(7,3),(9,2),(8,27),(7,1),(3,25),(2,22),(1,10)] (a3 (b7 q6)) f2
lemma Bc:H 511182750 F 8:=b2 cA (G gX (G gY (G gZ (G l3 (G Ba (G B0 (G Bb (G u2 (G f2 (G v9 a1)))))))))) eG
lemma hB:H 32220120990 F 7:=T (M':=766774125) (A':=F) [(11,34),(9,33),(6,32),(8,31),(22,5),(2,19),(11,10),(10,29),(9,27),(8,24),(6,26),(6,7),(5,4),(4,23),(3,21),(2,18),(0,20),(0,1)] (a2 (b8 q7)) A6
lemma hC:H 23628088704 F 4:=T (M':=3408717) (A':=F) [(9,6),(6,21),(21,34),(8,18),(18,32),(8,3),(9,31),(8,2),(6,22),(3,19),(2,10),(0,7)] (a3 (b8 q7)) j0
lemma hE:H 352408896 F 5:=T (M':=1835463) (A':=F) [(19,20),(20,28),(19,26),(18,24),(1,0),(0,7),(7,16),(2,14),(1,12),(0,10)] (a2 (b5 q7)) j8
lemma hG:H 486659904 F 5:=b2 cB (G hE a1) eH
lemma hH:H 7518028231 F 5:=T (M':=486659904) (A':=F) [(27,15),(15,9),(9,32),(27,31),(15,30),(15,20),(20,26),(9,14),(15,8),(9,19),(15,18),(14,7),(7,2),(9,1),(9,0),(8,24),(7,12),(2,28),(1,16),(0,10)] (a3 (b5 q7)) hG
lemma hI:H 22554083349 F 4:=T (M':=3408717) (A':=F) [(9,8),(8,6),(6,21),(21,34),(9,32),(8,30),(6,22),(3,4)] (a2 (b6 q7)) j0
lemma G4:H 24702092759 F 7:=b2 cC (G r3 (G hC (G hH (G hI a1)))) eI
lemma hJ:H 32715573150 F 7:=T (M':=24702092759) (A':=F) [(31,34),(30,33),(19,18),(19,20),(18,22),(22,28),(20,27),(19,26),(18,25),(7,10),(6,9),(1,4),(0,3)] (a3 (b6 q7)) G4
lemma Bd:H 15270936590 F 6:=T (M':=391906752) (A':=F) [(24,18),(18,33),(18,28),(6,22),(6,10),(24,32),(22,31),(10,26),(6,8),(18,27),(10,21),(8,3),(6,2),(6,1),(3,25),(2,19),(1,7)] (a2 (b7 q7)) x6
lemma hO:H 28360312448 F 6:=T (M':=255591360) (A':=F) [(24,6),(18,27),(27,9),(6,34),(9,21),(24,33),(9,25),(21,7),(7,31),(18,28),(6,26),(9,8),(8,22),(7,20),(6,10)] (a3 (b7 q7)) j1
lemma hQ:H 15036056462 F 6:=T (M':=255591360) (A':=F) [(24,6),(6,18),(18,33),(24,32),(6,31),(24,3),(6,25),(6,7),(18,2),(2,27),(2,9),(7,21),(6,1),(3,26),(2,8),(1,20)] (a2 (b8 q8)) j1
lemma Be:H 469763868 F 5:=T (M':=1835463) (A':=F) [(19,18),(18,20),(20,28),(19,27),(18,26),(7,10),(6,9),(1,4),(0,3)] (a3 (b8 q8)) j8
lemma Bf:H 32723437470 F 9:=b2 cD (G Bc (G hB (G hJ (G A7 (G F7 (G Bd (G hO (G hQ (G Be a1))))))))) eJ
lemma V8:H 32723558430 F 9:=T (M':=32723437470) (A':=F) [(10,16),(9,15),(8,14),(7,13)] (a2 (b5 q8)) Bf
lemma Wo:H 385877463 F 6:=T (M':=6030807) (A':=F) [(19,22),(22,28),(20,26),(19,25),(18,24),(7,10),(1,4)] (a3 (b5 q8)) r3
lemma E1:H 352322901 F 5:=T (M':=1835463) (A':=F) [(19,20),(20,28),(19,26),(18,24),(7,10),(1,4)] (a2 (b6 q8)) j8
lemma V9:H 119275527 F 5:=T (M':=3670926) (A':=F) [(3,2),(1,26),(3,7),(2,9),(7,8),(9,25),(8,24),(7,18),(3,0),(2,19),(1,21),(0,20)] (a3 (b6 q8)) f2
lemma Wp:H 357826581 F 5:=T (M':=3670926) (A':=F) [(9,8),(8,3),(3,28),(7,26),(7,2),(9,24),(8,22),(7,18),(3,21),(3,4),(2,19),(1,0),(0,20)] (a2 (b7 q8)) f2
lemma t9:H 391906775 F 8:=b2 Rx (G x6 (G r3 (G Wo (G B0 (G Ba (G E1 (G V9 (G j8 (G Wp (G F6 a1)))))))))) Ug
lemma E2:H 7635468295 F 6:=T (M':=255591360) (A':=F) [(18,24),(18,6),(24,32),(6,20),(6,26),(24,8),(20,31),(20,21),(8,27),(18,9),(9,30),(8,2),(6,1),(6,0),(2,19),(1,25),(0,7)] (a3 (b7 q8)) j1
lemma Wq:H 7635468743 F 7:=b2 Ry (G E2 (G j8 a1)) Uh
lemma Wr:H 22906406229 F 7:=T (M':=7635468743) (A':=F) [(31,34),(19,28),(19,25),(20,26),(19,22),(18,24),(7,10),(1,4)] (a2 (b8 n3)) Wq
lemma Ws:H 16361717775 F 7:=b2 Rz (G Bd (G E2 a1)) Ui
lemma Wt:H 25087967255 F 7:=T (M':=16361717775) (A':=F) [(33,34),(27,28),(21,22),(3,4)] (a3 (b8 n3)) Ws
lemma W0:H 25081939415 F 7:=T (M':=24702092759) (A':=F) [(31,34),(19,22),(22,28),(20,26),(19,25),(18,24),(7,10),(1,4)] (a2 (b5 n3)) G4
lemma W1:H 1835463 (B 3839) 6:=T (M':=221564928) (A':=(B 4091)) [(19,7),(7,6),(8,12),(19,18),(18,24),(8,2),(2,1),(12,0),(8,15),(7,21),(6,27),(2,14),(1,20),(0,26)] (a3 (b5 n3)) i2
lemma Wu:H 22906404885 F 6:=T (M':=255591360) (A':=F) [(24,6),(6,27),(27,34),(24,21),(18,32),(24,9),(9,26),(21,30),(6,28),(18,8),(9,22),(8,4),(6,2),(6,0),(4,25),(2,19),(0,7)] (a2 (b6 n3)) j1
lemma Hl:Z 25087968727 (B 3839) 9 []:=j2 Lu (G (a6 3839 (a5 t9)) (G (a6 3839 (a5 Wr)) (G (a6 3839 (a5 Wt)) (G (a6 3839 (a5 A7)) (G (a6 3839 (a5 W0)) (G W1 a1)))))) Gv
lemma Hm:Z 25087968727 F 9 [4363141380]:=j2 Lv (G t9 (G G4 (G W0 (G F7 (G E2 (G A7 (G Wu (G E1 (G j8 (G F6 a1)))))))))) Gw
lemma Hn:Z 25087968727 F 9 []:=r7 4363141380 (a3 (b6 n3)) Hl Hm
lemma E3:H 25087968727 F 9:=u3 Hn
lemma E4:H 55630052544 F 9:=T (M':=25087968727) (A':=F) [(32,35),(26,29),(20,23),(2,1),(1,0),(0,8),(8,17),(4,16),(2,13),(1,12),(0,11)] (a2 (b7 n3)) E3
lemma Wv:H 352408896 (B 4079) 6:=T (M':=221564928) (A':=(B 4091)) [(14,28),(14,15),(12,16),(16,10),(14,8),(16,20),(15,6),(14,18),(12,21),(10,26),(8,24),(6,27)] (a3 (b7 n3)) i2
lemma Ww:H 218157069 (B 4079) 6:=T (M':=221564928) (A':=(B 4091)) [(2,0),(15,27),(14,24),(12,26),(3,21),(2,18),(0,20)] (a2 (b8 n4)) i2
lemma Wx:H 469763868 (B 4079) 6:=T (M':=221564928) (A':=(B 4091)) [(14,12),(12,28),(14,10),(15,9),(12,8),(15,4),(14,3),(12,2),(10,26),(9,27),(8,24),(4,20),(3,21),(2,18)] (a3 (b8 n4)) i2
lemma Wy:H 352322901 (B 4079) 6:=T (M':=221564928) (A':=(B 4091)) [(14,28),(12,10),(15,8),(14,6),(15,4),(14,2),(12,0),(10,26),(8,24),(6,27),(4,20),(2,18),(0,21)] (a2 (b5 n4)) i2
lemma Wz:H 469876764 (B 4079) 6:=T (M':=221564928) (A':=(B 4091)) [(14,28),(12,16),(12,3),(16,26),(15,27),(14,24),(12,2),(4,20),(3,21),(2,18)] (a3 (b5 n4)) i2
lemma z9:H 486659933 (B 4079) 9:=b2 Sa (G Wv (G Ww (G Wx (G Wy (G Wz a1))))) Uj
lemma Xa:H 221511693 (B 4094) 6:=T (M':=119275527) (A':=(B 4094)) [(19,27),(19,25),(20,26),(19,21),(18,24),(1,3)] (a2 (b6 n4)) s1
lemma E5:H 3932175 F 4:=b2 Sb (G s0 a1) Uk
lemma Xb:H 251658255 F 4:=T (M':=3932175) (A':=F) [(19,21),(21,27),(20,26),(19,25),(18,24),(1,3)] (a3 (b6 n4)) E5
lemma q9:H 255590415 (B 4094) 8:=b2 Sc (G Xa (G s1 (G (a6 4094 (a5 u2)) (G (a6 4094 (a5 E5)) (G (a6 4094 (a5 Xb)) a1))))) Ul
lemma E6:H 511182720 (B 4087) 8:=T (M':=255590415) (A':=(B 4094)) [(27,24),(25,26),(24,28),(3,0),(0,1),(1,2),(2,22),(3,21),(2,18),(1,19),(0,20),(3,10),(2,9),(1,8),(0,7)] (a2 (b7 n4)) q9
lemma x5:H 391999488 (B 4091) 8:=T (M':=255590415) (A':=(B 4094)) [(27,28),(21,22),(3,16),(2,14),(1,13),(0,12)] (a3 (b7 n4)) q9
lemma W2:H 872418612 (B 3071) 6:=T (M':=119275527) (A':=(B 4094)) [(26,2),(26,20),(2,29),(20,28),(20,11),(2,10),(11,24),(10,0),(8,18),(0,25),(0,1),(2,19),(1,5),(0,4)] (a2 (b8 n5)) s1
lemma Xc:H 822086769 (B 3071) 5:=T (M':=5506389) (A':=(B 4094)) [(20,2),(2,29),(20,28),(8,24),(8,18),(8,11),(2,22),(2,5),(0,10)] (a3 (b8 n5)) x9
lemma Xd:H 889195893 (B 3069) 8:=b2 Sd (G (b4 (a2 (b5 n5)) W2) (G (b4 (a3 (b5 n5)) Xc) (G (a6 3069 (a5 E1)) a1))) Um
lemma W3:H 374865920 F 3:=T (M':=3407885) (A':=F) [(18,21),(21,28),(20,3),(0,2),(18,26),(3,25),(2,22),(0,19)] (a2 (b6 n5)) m5
lemma Xe:H 374865942 (B 3070) 6:=b2 Se (G (a6 3070 (a5 W3)) a1) Un
lemma Xf:H 357826581 (B 4094) 6:=T (M':=119275527) (A':=(B 4094)) [(19,28),(19,25),(20,26),(19,22),(18,24),(1,4)] (a3 (b6 n5)) s1
lemma Xg:H 323747859 (B 3071) 5:=T (M':=5506389) (A':=(B 4094)) [(2,20),(2,0),(20,28),(18,6),(0,25),(8,24),(6,19),(2,1),(1,22),(0,10)] (a2 (b7 n5)) x9
lemma Xh:H 385875991 F 4:=T (M':=3932175) (A':=F) [(19,21),(21,28),(20,26),(19,25),(18,24),(1,4),(1,3)] (a3 (b7 n5)) E5
lemma Xi:H 391905303 (B 3070) 8:=b2 Sf (G Xe (G (b4 (a2 (b8 n6)) Xf) (G (b4 (a3 (b8 n6)) Xg) (G (a6 3070 (a5 Xh)) a1)))) Uo
lemma Xj:H 872628276 (B 3071) 6:=T (M':=119275527) (A':=(B 4094)) [(26,2),(26,20),(2,29),(20,28),(20,17),(2,16),(17,24),(16,0),(14,18),(0,25),(0,1),(2,19),(1,5),(0,4)] (a2 (b5 n6)) s1
lemma W4:H 392000960 F 8:=T (M':=391906775) (A':=F) [(4,16),(2,14),(1,13),(0,12)] (a3 (b5 n6)) t9
lemma E7:H 869219520 F 8:=T (M':=391906775) (A':=F) [(26,29),(20,23),(2,1),(1,0),(0,8),(8,17),(4,16),(2,13),(1,12),(0,11)] (a2 (b6 n6)) t9
lemma Xk:H 620757029 F 3:=T (M':=3407885) (A':=F) [(21,29),(20,26),(18,24),(3,5)] (a3 (b6 n6)) m5
lemma Xl:H 654313959 (B 3967) 6:=b2 Sg (G (a6 3967 (a5 Xk)) a1) Up
lemma Xm:H 7604061 (B 3071) 6:=T (M':=654313959) (A':=(B 3967)) [(22,21),(22,20),(22,25),(21,29),(20,26),(18,24),(10,7),(7,11),(7,9),(4,1),(1,5),(1,3)] (a2 (b7 n6)) Xl
lemma Xn:H 8128479 (B 3071) 8:=b2 Sh (G (a6 3071 (a5 l3)) (G (a6 3071 (a5 r3)) (G Xm a1))) Uq
lemma Xo:H 14421495 (B 3071) 8:=T (M':=8128479) (A':=(B 3071)) [(21,23),(9,11),(3,5)] (a3 (b7 n6)) Xn
lemma W5:H 391906752 (B 4029) 7:=b2 Si (G (a6 4029 (a5 W3)) a1) Ur
lemma Xp:H 460064448 F 6:=T (M':=255591360) (A':=F) [(8,28),(20,22),(8,26),(9,27),(8,10),(7,25),(6,24)] (a2 (b8 n7)) j1
lemma Xq:H 494143296 (B 4031) 6:=T (M':=426088000) (A':=(B 4079)) [(15,21),(9,27),(15,16),(21,10),(15,22),(10,28),(16,26),(15,20),(10,8),(10,12),(9,6),(8,18),(6,24)] (a3 (b8 n7)) x7
lemma W6:H 528222144 (B 4029) 9:=b2 Sj (G W5 (G (a6 4029 (a5 Xp)) (G (a6 4029 (a5 j1)) (G (b4 (a2 (b5 n7)) Xq) a1)))) Us
lemma Xr:H 15270937486 (B 3551) 9:=T (M':=528222144) (A':=(B 4029)) [(6,18),(18,33),(24,32),(6,31),(20,25),(18,3),(3,2),(8,27),(7,21),(6,1),(3,10),(2,28),(1,22)] (a3 (b5 n7)) W6
lemma W7:H 187478016 (B 3583) 6:=T (M':=221564928) (A':=(B 4091)) [(25,21),(15,27),(21,12),(15,19),(19,18),(18,24),(15,14),(14,13),(13,20),(12,26)] (a2 (b6 n7)) i2
lemma E8:H 221564928 F 5:=T (M':=1835463) (A':=F) [(7,8),(6,0),(0,1),(1,27),(2,18),(1,19),(0,20),(8,26),(7,24),(6,21),(2,15),(1,14),(0,12)] (a3 (b6 n7)) j8
lemma E9:H 238608384 F 5:=T (M':=3670926) (A':=F) [(20,21),(3,8),(2,9),(1,7),(9,27),(8,26),(7,25),(3,15),(2,14),(1,13)] (a2 (b7 n7)) f2
lemma Xs:H 255651840 (B 3567) 8:=b2 Sk (G (b4 (a3 (b7 n7)) W7) (G (a6 3567 (a5 E8)) (G (a6 3567 (a5 E9)) a1))) Ut
lemma Xt:H 221564941 (B 3579) 8:=T (M':=255651840) (A':=(B 3567)) [(12,3),(24,18),(12,25),(18,2),(18,19),(2,27),(2,15),(13,0),(12,21),(3,26),(2,14),(0,20)] (a2 (b8 n8)) Xs
lemma Xu:H 187478016 F 5:=T (M':=1835463) (A':=F) [(8,7),(7,6),(6,20),(20,27),(8,25),(7,24),(6,21),(2,15),(1,13),(0,12)] (a3 (b8 n8)) j8
lemma W8:H 119304192 F 5:=T (M':=3670926) (A':=F) [(1,2),(2,26),(1,7),(3,9),(7,8),(3,19),(2,21),(1,20),(9,25),(8,24),(7,18),(3,14),(2,13),(1,12)] (a2 (b5 n8)) f2
lemma W9:H 3727360 F 3:=T (M':=1835015) (A':=F) [(1,21),(2,19),(1,18),(0,20),(2,15),(1,14),(0,13)] (a3 (b5 n8)) s0
lemma Xv:H 2928640 F 3:=T (M':=1835015) (A':=F) [(20,21),(2,15),(1,13),(0,12)] (a2 (b6 n8)) s0
lemma X0:H 1863680 F 3:=T (M':=1835015) (A':=F) [(2,14),(1,13),(0,12)] (a3 (b6 n8)) s0
lemma X1:H 255651840 F 7:=b2 Sl (G E8 (G Xu (G W8 (G E9 (G W9 (G G2 (G Xv (G X0 a1)))))))) Uu
lemma X2:H 221564941 F 7:=T (M':=255651840) (A':=F) [(21,26),(15,24),(14,18),(3,25),(2,19),(0,13)] (a2 (b7 n8)) X1
lemma X3:H 3727374 F 5:=T (M':=3670926) (A':=F) [(9,15),(8,14),(7,13)] (a3 (b7 n8)) f2
lemma Xw:H 3461133 F 5:=T (M':=3670926) (A':=F) [(18,19),(9,15),(8,14),(7,12),(0,1)] (a2 (b8 l8)) f2
lemma X4:H 2928651 F 4:=T (M':=5768598) (A':=F) [(21,20),(20,18),(18,2),(8,19),(8,7),(7,1),(1,15),(8,13),(7,12),(2,3),(3,22),(2,0),(1,10),(0,4)] (a3 (b8 l8)) F5
lemma A0:H 3993615 F 6:=b2 Sm (G X3 (G Xw (G X4 (G X0 (G s0 a1))))) Uv
lemma Xx:H 251719695 F 6:=T (M':=6030807) (A':=F) [(18,22),(18,19),(22,27),(20,26),(19,25),(18,24),(6,10),(6,7),(10,15),(8,14),(7,13),(6,12),(3,0),(0,4),(0,1)] (a2 (b5 l8)) r3
lemma Xy:H 187432971 (B 3583) 5:=T (M':=5506389) (A':=(B 4094)) [(2,27),(8,0),(20,25),(18,6),(0,24),(8,21),(6,19),(3,4),(2,1),(1,22),(0,10)] (a3 (b5 l8)) x9
lemma Ho:Z 255651855 (B 3579) 9 []:=j2 Lw (G Xt a1) Gx
lemma Hp:Z 255651855 (B 3582) 9 [258048]:=j2 Lx (G (b4 (a2 (b6 l8)) q9) a1) Gy
lemma Hq:Z 255651855 (B 3583) 9 [63,258048]:=j2 Ly (G W7 (G (a6 3583 (a5 X2)) (G (a6 3583 (a5 E9)) (G (a6 3583 (a5 A0)) (G (a6 3583 (a5 Xx)) (G Xy (G (a6 3583 (a5 E8)) (G (a6 3583 (a5 u2)) a1)))))))) Gz
lemma Hr:Z 255651855 (B 3583) 9 [258048]:=r7 63 (a3 (b6 l8)) Hp Hq
lemma Hs:Z 255651855 (B 3583) 9 []:=r7 258048 (a2 (b7 l8)) Ho Hr
lemma F0:H 255651855 (B 3583) 9:=u3 Hs
lemma Xz:H 170394240 F 3:=T (M':=1835015) (A':=F) [(19,20),(20,27),(19,2),(1,25),(1,18),(2,21),(1,9),(0,7)] (a3 (b7 l8)) s0
lemma X5:H 238551950 (B 4093) 7:=b2 Sn (G (a6 4093 (a5 v9)) (G (a6 4093 (a5 f2)) (G (a6 4093 (a5 Xz)) (G (a6 4093 (a5 Ar)) a1)))) Uw
lemma Ya:H 511182720 (B 3583) 7:=T (M':=238551950) (A':=(B 4093)) [(27,9),(9,3),(9,21),(9,25),(21,7),(7,1),(1,26),(9,8),(8,2),(7,20),(3,28),(2,22),(1,10)] (a2 (b8 n9)) X5
lemma Yb:H 9961510 F 3:=T (M':=3407885) (A':=F) [(21,23),(18,19),(3,5),(0,1)] (a3 (b8 n9)) m5
lemma A3:H 647495718 (B 4094) 5:=b2 So (G (a6 4094 (a5 Yb)) a1) Ux
lemma Yc:H 6817434 (B 4093) 5:=T (M':=647495718) (A':=(B 4094)) [(22,21),(21,10),(22,9),(22,23),(21,20),(20,7),(10,5),(9,2),(7,1),(5,4),(4,29),(2,26),(2,3),(1,25)] (a2 (b5 n9)) A3
lemma Yd:H 511182750 (B 3581) 9:=b2 Sp (G (b4 (a3 (b5 n9)) Ya) (G (b4 (a2 (b6 n9)) X5) (G (b4 (a3 (b6 n9)) Yc) (G (a6 3581 (a5 v9)) (G (a6 3581 (a5 Bb)) (G (a6 3581 (a5 f2)) (G (a6 3581 (a5 Be)) a1))))))) Uy
lemma A4:H 255590415 (B 3839) 8:=T (M':=511182720) (A':=(B 3967)) [(24,28),(25,26),(24,27),(18,10),(18,7),(18,8),(18,9),(10,3),(9,2),(8,1),(7,0),(3,22),(2,19),(1,20),(0,21)] (a2 (b7 n9)) y1
lemma Ye:H 25088062912 F 9:=T (M':=25087968727) (A':=F) [(4,16),(2,14),(1,13),(0,12)] (a3 (b7 n9)) E3
lemma Yf:H 1864128 (B 3839) 6:=T (M':=221564928) (A':=(B 4091)) [(19,8),(13,12),(19,18),(18,24),(8,6),(13,20),(12,26),(8,15),(7,21),(6,27)] (a2 (b8 o2)) i2
lemma X6:H 3461965 F 6:=T (M':=255591360) (A':=F) [(14,3),(12,25),(2,19),(15,27),(14,9),(12,21),(9,24),(2,6),(7,0),(6,18),(3,26),(2,8),(0,20)] (a3 (b8 o2)) j1
lemma Yg:H 3994575 (B 3837) 9:=b2 Sq (G (b4 (a2 (b5 o2)) Yf) (G (a6 3837 (a5 X6)) (G (a6 3837 (a5 f2)) (G (b4 (a3 (b5 o2)) W1) a1)))) Uz
lemma Yh:H 15270936590 (B 3935) 7:=T (M':=391906752) (A':=(B 4029)) [(24,18),(18,33),(18,28),(6,22),(6,10),(24,32),(22,31),(10,26),(6,8),(18,27),(10,21),(8,3),(6,2),(6,1),(3,25),(2,19),(1,7)] (a2 (b6 o2)) W5
lemma X7:H 15036056462 (B 3935) 7:=b2 Sr (G (a6 3935 (a5 Bl)) a1) Va
lemma Yi:H 15270937472 (B 3935) 7:=T (M':=15036056462) (A':=(B 3935)) [(32,33),(2,3),(20,21),(8,9),(3,27),(2,26),(1,25)] (a3 (b6 o2)) X7
lemma Yj:H 15267267470 (B 4063) 6:=T (M':=426088000) (A':=(B 4079)) [(27,28),(28,33),(27,15),(15,16),(24,32),(16,31),(12,26),(15,25),(16,8),(15,7),(12,3),(7,2),(8,6),(7,10),(6,1),(3,21),(2,18),(1,22)] (a2 (b7 o2)) x7
lemma Yk:H 15270937486 (B 3935) 9:=b2 Ss (G Yh (G Yi (G X7 (G (b4 (a3 (b7 o2)) Yj) a1)))) Vb
lemma Yl:H 13962104845 (B 4031) 7:=T (M':=255591360) (A':=(B 4087)) [(24,33),(6,32),(18,30),(24,15),(18,25),(6,7),(18,14),(18,19),(15,27),(14,9),(9,21),(9,12),(7,3),(7,2),(6,0),(3,26),(2,8),(0,20)] (a2 (b8 o3)) G3
lemma Ym:H 40349356069 (B 4031) 7:=T (M':=255591360) (A':=(B 4087)) [(6,25),(24,35),(25,32),(24,19),(18,30),(6,29),(19,17),(18,14),(17,27),(14,9),(9,21),(9,12),(7,5),(7,2),(6,0),(5,26),(2,8),(0,20)] (a3 (b8 o3)) G3
lemma Yn:H 2929344 (B 4087) 6:=T (M':=221564928) (A':=(B 4091)) [(13,7),(19,14),(15,18),(14,6),(13,20),(12,21),(9,24),(7,26),(6,27)] (a2 (b5 o3)) i2
lemma Yo:H 1835463 (B 4087) 6:=T (M':=221564928) (A':=(B 4091)) [(8,7),(19,6),(19,12),(19,14),(15,2),(14,1),(12,0),(8,24),(7,26),(6,27),(2,18),(1,20),(0,21)] (a3 (b5 o3)) i2
lemma Yp:H 3461133 (B 4087) 6:=T (M':=119275527) (A':=(B 4094)) [(21,15),(21,1),(15,0),(15,12),(14,2),(15,19),(14,18),(12,20),(1,25),(2,24),(1,3),(0,26)] (a2 (b6 o3)) s1
lemma Yq:H 1864128 (B 4087) 6:=T (M':=221564928) (A':=(B 4091)) [(13,7),(13,12),(19,14),(14,15),(15,6),(14,18),(13,20),(12,21),(8,24),(7,26),(6,27)] (a3 (b6 o3)) i2
lemma Yr:H 9850917 (B 4031) 6:=T (M':=119275527) (A':=(B 4094)) [(17,14),(23,26),(14,12),(14,2),(17,24),(14,18),(12,0),(0,25),(2,19),(0,5),(0,1)] (a2 (b7 o3)) s1
lemma Ys:H 698781696 (B 4031) 6:=T (M':=221564928) (A':=(B 4091)) [(21,29),(21,26),(20,23),(14,18),(15,24),(14,17)] (a3 (b7 o3)) i2
lemma Yt:H 221564928 (B 4031) 6:=T (M':=221564928) (A':=(B 4091)) [(21,26),(15,24),(14,18)] (a2 (b8 o5)) i2
lemma Yu:H 620908581 (B 4031) 6:=T (M':=119275527) (A':=(B 4094)) [(26,20),(20,29),(20,2),(20,17),(2,14),(14,12),(17,24),(14,18),(12,0),(0,25),(2,19),(0,5),(0,1)] (a3 (b8 o5)) s1
lemma Yv:H 2929355 F 6:=T (M':=6030807) (A':=F) [(21,20),(20,15),(15,2),(15,19),(8,1),(8,7),(7,13),(1,18),(8,12),(7,0),(1,9),(2,22),(2,3),(1,4),(0,10)] (a2 (b5 o5)) r3
lemma X8:H 1864128 F 5:=T (M':=1835463) (A':=F) [(2,14),(1,13),(0,12)] (a3 (b5 o5)) j8
lemma X9:H 2929344 F 5:=T (M':=1835463) (A':=F) [(20,21),(2,1),(1,0),(0,8),(8,15),(2,13),(1,12),(0,9)] (a2 (b6 o5)) j8
lemma Yw:H 3994560 F 6:=b2 Su (G X8 (G X9 (G F4 (G G2 (G W9 a1))))) Vc
lemma Yx:H 1331205 F 3:=T (M':=1835015) (A':=F) [(14,19),(2,18),(1,12)] (a3 (b6 o5)) s0
lemma F1:H 3994575 F 8:=b2 Sv (G A0 (G Yv (G Yw (G X6 (G f2 (G j8 (G X3 (G X8 (G X9 (G X4 (G Yx (G F4 a1)))))))))))) Vd
lemma Y0:H 10385895 F 8:=T (M':=3994575) (A':=F) [(21,23),(15,17),(9,11),(3,5)] (a2 (b7 o5)) F1
lemma Y1:H 715655850 F 6:=T (M':=7866270) (A':=F) [(3,9),(3,21),(9,1),(1,29),(21,7),(7,27),(3,25),(9,8),(8,23),(7,20),(2,4),(4,11),(3,10),(2,5),(1,22)] (a3 (b7 o5)) l3
lemma Y2:H 7604061 (B 4094) 6:=b2 Sw (G x9 (G G0 a1)) Ve
lemma Yy:H 771754926 (B 4094) 6:=T (M':=7604061) (A':=(B 4094)) [(21,18),(18,22),(22,29),(21,27),(20,26),(18,25),(9,11),(9,6),(6,10),(6,7),(3,5),(3,0),(0,4),(0,1)] (a2 (b8 o7)) Y2
lemma Yz:H 715653162 (B 4087) 5:=T (M':=647495718) (A':=(B 4094)) [(19,27),(19,20),(23,5),(20,1),(20,21),(19,2),(5,29),(2,25),(2,3),(1,26)] (a3 (b8 o7)) A3
lemma Za:H 647495718 (B 4087) 5:=T (M':=647495718) (A':=(B 4094)) [(25,26),(5,23),(2,19),(1,20)] (a2 (b5 o7)) A3
lemma Y3:H 783810606 (B 4087) 6:=b2 Sx (G Yz (G Za a1)) Vf
lemma Zb:H 783810606 (B 4094) 6:=T (M':=783810606) (A':=(B 4087)) [(25,26),(5,23),(3,21),(2,19),(1,20)] (a3 (b5 o7)) Y3
lemma Zc:H 11012778 F 4:=T (M':=5768598) (A':=F) [(7,23),(7,1),(7,21),(8,11),(8,2),(8,9),(7,20),(2,10),(2,5),(2,4),(2,3),(1,22)] (a2 (b6 o7)) F5
lemma Zd:H 12061614 (B 4094) 6:=b2 Sy (G (a6 4094 (a5 A9)) (G (a6 4094 (a5 f2)) (G (a6 4094 (a5 Zc)) a1))) Vg
lemma Ze:H 738200364 (B 4094) 5:=T (M':=3408717) (A':=(B 4094)) [(18,20),(21,29),(20,27),(18,26),(9,6),(6,11),(3,0),(0,5)] (a3 (b6 o7)) G0
lemma Y4:H 715655808 F 5:=T (M':=3670926) (A':=F) [(3,2),(3,1),(2,21),(21,20),(20,29),(1,9),(9,8),(8,27),(3,25),(2,23),(1,11)] (a2 (b7 o7)) f2
lemma Zf:H 783810606 (B 4079) 6:=T (M':=783810606) (A':=(B 4087)) [(23,29),(21,25),(20,26),(19,27),(1,3)] (a3 (b7 o7)) Y3
lemma Zg:H 771754926 (B 4079) 6:=T (M':=7604061) (A':=(B 4094)) [(3,0),(2,4),(0,29),(4,27),(3,26),(2,25),(9,11),(9,8),(8,6),(6,10),(6,7),(4,21),(4,5),(3,20),(2,18),(0,22),(0,1)] (a2 (b8 o9)) Y2
lemma Zh:H 749731884 (B 4079) 5:=T (M':=647495718) (A':=(B 4094)) [(2,1),(1,27),(5,29),(2,26),(1,25),(2,21),(5,23),(1,20),(2,19),(1,3)] (a3 (b8 o9)) A3
lemma Zi:H 7604061 F 5:=b2 Sz (G j0 a1) Vh
lemma Zj:H 771754926 F 5:=T (M':=7604061) (A':=F) [(21,18),(18,22),(22,29),(21,27),(20,26),(18,25),(9,11),(9,6),(6,10),(6,7),(3,5),(3,0),(0,4),(0,1)] (a2 (b5 o9)) Zi
lemma Ht:Z 783813550 (B 4094) 8 []:=j2 Lz (G (a6 4094 (a5 Y1)) (G Yy (G Zb (G Zd (G (a6 4094 (a5 A9)) (G (a6 4094 (a5 u2)) (G Ze a1))))))) Ha
lemma Hu:Z 783813550 (B 4079) 8 [63]:=j2 Ma (G (a6 4079 (a5 Y4)) (G (a6 4079 (a5 v9)) (G (a6 4079 (a5 G1)) (G Zf (G Zg (G Zh a1)))))) Hb
lemma Hv:Z 783813550 F 8 [1056964608,63]:=j2 Mb (G f2 (G A9 (G Y4 (G u2 (G Zj (G At (G v9 (G G1 (G Y1 a1))))))))) Hc
lemma Hw:Z 783813550 F 8 [63]:=r7 1056964608 (a3 (b5 o9)) Hu Hv
lemma Hx:Z 783813550 F 8 []:=r7 63 (a2 (b6 o9)) Ht Hw
lemma Y5:H 783813550 F 8:=u3 Hx
lemma Y6:H 889412981 F 8:=T (M':=3994575) (A':=F) [(19,20),(21,29),(20,28),(19,26),(18,24),(15,17),(13,16),(9,11),(7,10),(3,5),(1,4)] (a3 (b6 o9)) F1
lemma Zk:H 732868608 F 7:=T (M':=255651840) (A':=F) [(26,29),(20,23),(14,17)] (a2 (b7 o9)) X1
lemma Zl:H 511303710 F 8:=T (M':=511182750) (A':=F) [(10,16),(9,15),(8,14),(7,13)] (a3 (b7 o9)) Bc
lemma Zm:H 654471207 F 6:=T (M':=7866270) (A':=F) [(21,20),(20,22),(22,29),(21,26),(20,25),(19,24),(9,8),(8,10),(10,17),(9,14),(8,13),(7,12),(3,5),(3,0),(0,4),(0,1)] (a2 (b8 p0)) l3
lemma Zn:H 596520995 F 6:=T (M':=7866270) (A':=F) [(21,3),(9,20),(3,29),(21,25),(20,24),(9,2),(9,8),(8,19),(1,7),(2,23),(9,18),(8,17),(7,13),(3,22),(1,12),(3,5),(2,0),(1,4),(0,10)] (a3 (b8 p0)) l3
lemma Zo:H 647651366 F 6:=T (M':=7866270) (A':=F) [(4,10),(10,22),(4,1),(22,29),(1,26),(4,7),(7,2),(7,8),(4,20),(10,25),(2,23),(8,17),(7,14),(4,13),(3,5),(2,9),(1,21)] (a2 (b5 p0)) l3
lemma Zp:H 119304199 F 6:=T (M':=3993615) (A':=F) [(3,15),(21,26),(2,14),(15,25),(14,19),(1,13),(3,24),(2,18),(1,0),(0,12)] (a3 (b5 p0)) A0
lemma Zq:H 630607909 F 6:=T (M':=3993615) (A':=F) [(1,13),(1,19),(13,0),(0,29),(19,26),(1,2),(2,24),(13,23),(12,20),(1,3),(3,17),(2,15),(1,5),(0,21)] (a2 (b6 p0)) A0
lemma Zr:H 664535079 F 6:=T (M':=7866270) (A':=F) [(3,10),(4,29),(1,26),(3,7),(2,9),(7,8),(10,25),(9,24),(8,23),(7,18),(4,22),(4,5),(3,0),(2,19),(1,21),(0,20)] (a3 (b6 p0)) l3
lemma Zs:H 620908581 F 5:=T (M':=3670926) (A':=F) [(21,29),(20,26),(19,24),(9,17),(8,14),(7,12),(3,5),(0,1)] (a2 (b7 p0)) f2
lemma Zt:H 9850917 F 5:=T (M':=3670926) (A':=F) [(21,23),(18,19),(9,17),(8,14),(7,12),(3,5),(0,1)] (a3 (b7 p0)) f2
lemma Zu:H 596520960 F 5:=T (M':=3670926) (A':=F) [(1,3),(3,2),(2,29),(1,25),(3,9),(7,8),(3,19),(2,21),(1,20),(9,24),(8,23),(7,18),(3,17),(2,13),(1,12)] (a2 (b8 p3)) f2
lemma Zv:H 10117158 F 5:=T (M':=3670926) (A':=F) [(21,23),(9,17),(8,14),(7,13),(3,5)] (a3 (b8 p3)) f2
lemma Y7:H 664694823 F 8:=b2 Ta (G Zm (G Zn (G Zo (G Zp (G Zq (G Zr (G Zs (G Zt (G Zu (G W8 (G Zv (G V9 a1)))))))))))) Vi
lemma Zw:H 903303221 F 8:=T (M':=664694823) (A':=F) [(19,28),(23,29),(19,25),(20,26),(19,22),(18,24),(13,16),(1,4)] (a2 (b5 p3)) Y7
lemma Zx:H 937390135 F 9:=b2 Tb (G Zw (G Y7 a1)) Vj
lemma Ol:Z 68719476735 (B 2015) 13 (B 2015):=c7 Jx (G (b4 (a3 (b5 p3)) y2) (G (b4 (a2 (b6 p3)) A8) (G (b4 (a3 (b6 p3)) F8) (G (b4 (a2 (b7 p3)) x8) (G (b4 (a3 (b7 p3)) F9) a1))))) Mg
lemma Om:Z 68719476735 (B 2031) 13 (B 2031):=c7 Jy (G (b4 (a2 (b8 p4)) y2) a1) Mh
lemma On:Z 68719476735 (B 2039) 13 (B 2039):=c7 Jz (G (b4 (a3 (b8 p4)) y2) a1) Mi
lemma Oo:Z 68719476735 (B 2043) 13 (B 2043):=c7 Ka (G (b4 (a2 (b5 p4)) y2) a1) Mj
lemma Op:Z 68719476735 (B 2045) 13 (B 2045):=c7 Kb (G gQ a1) Mk
lemma Oq:Z 68719476735 (B 2046) 13 (B 2046):=c7 Kc (G gU a1) Ml
lemma Os:Z 68719476735 (B 2047) 13 (B 2047):=c7 Kd (G y2 a1) Mm
lemma Ot:Z 68719476735 (B 3039) 13 (B 3039):=c7 Ke (G (b4 (a3 (b5 p4)) gW) (G (a6 3039 (a5 V8)) (G (b4 (a2 (b6 p4)) x8) (G (a6 3039 (a5 E4)) a1)))) Mn
lemma Ou:Z 68719476735 (B 3055) 13 (B 3055):=c7 Kf (G (b4 (a3 (b6 p4)) z9) a1) Mo
lemma Ov:Z 68719476735 (B 3063) 13 (B 3063):=c7 Kg (G (b4 (a2 (b7 p4)) E6) a1) Mp
lemma Ow:Z 68719476735 (B 3067) 13 (B 3067):=c7 Kh (G (b4 (a3 (b7 p4)) x5) a1) Mq
lemma Ox:Z 68719476735 (B 3069) 13 (B 3069):=c7 Ki (G Xd a1) Mr
lemma Oy:Z 68719476735 (B 3070) 13 (B 3070):=c7 Kj (G Xi a1) Ms
lemma Oz:Z 68719476735 (B 3071) 13 (B 3071):=c7 Kk (G W2 (G Xj (G (a6 3071 (a5 W4)) (G (a6 3071 (a5 E7)) (G Xo a1))))) Mt
lemma Pa:Z 68719476735 (B 3551) 13 (B 3551):=c7 Kl (G Xr a1) Mu
lemma Pb:Z 68719476735 (B 3567) 13 (B 3567):=c7 Km (G (b4 (a2 (b8 p5)) z9) a1) Mv
lemma Pc:Z 68719476735 (B 3575) 13 (B 3575):=c7 Kn (G (b4 (a3 (b8 p5)) F0) a1) Mw
lemma Pd:Z 68719476735 (B 3579) 13 (B 3579):=c7 Ko (G (b4 (a2 (b5 p5)) F0) a1) Mx
lemma Pe:Z 68719476735 (B 3581) 13 (B 3581):=c7 Kp (G Yd a1) My
lemma Pf:Z 68719476735 (B 3582) 13 (B 3582):=c7 Kq (G (b4 (a2 (b6 l8)) q9) a1) Mz
lemma Pg:Z 68719476735 (B 3583) 13 (B 3583):=c7 Kr (G F0 a1) Na
lemma Ph:Z 68719476735 (B 3807) 13 (B 3807):=c7 Ks (G (b4 (a3 (b5 p5)) A4) (G (b4 (a2 (b6 p5)) x8) (G (b4 (a3 (b6 p5)) F8) (G (a6 3807 (a5 Ye)) (G (b4 (a2 (b7 p5)) A8) (G (b4 (a3 (b7 p5)) F9) a1)))))) Nb
lemma Pi:Z 68719476735 (B 3823) 13 (B 3823):=c7 Kt (G (b4 (a2 (b8 p6)) A4) a1) Nc
lemma Pj:Z 68719476735 (B 3831) 13 (B 3831):=c7 Ku (G (b4 (a3 (b8 p6)) A4) a1) Nd
lemma Pk:Z 68719476735 (B 3835) 13 (B 3835):=c7 Kv (G (b4 (a2 (b5 p6)) x5) a1) Nf
lemma Pl:Z 68719476735 (B 3837) 13 (B 3837):=c7 Kw (G Yg a1) Ng
lemma Pm:Z 68719476735 (B 3838) 13 (B 3838):=c7 Kx (G (b4 (a3 (b5 p6)) q9) a1) Nh
lemma Pn:Z 68719476735 (B 3839) 13 (B 3839):=c7 Ky (G A4 a1) Ni
lemma Po:Z 68719476735 (B 3935) 13 (B 3935):=c7 Kz (G Yk a1) Nj
lemma Pp:Z 68719476735 (B 3951) 13 (B 3951):=c7 La (G (b4 (a2 (b6 p6)) y1) a1) Nk
lemma Pq:Z 68719476735 (B 3959) 13 (B 3959):=c7 Lb (G (b4 (a3 (b6 p6)) E6) a1) Nl
lemma Pr:Z 68719476735 (B 3963) 13 (B 3963):=c7 Lc (G (b4 (a2 (b7 p6)) x5) a1) Nm
lemma Ps:Z 68719476735 (B 3965) 13 (B 3965):=c7 Ld (G (b4 (a3 (b7 p6)) y1) a1) Nn
lemma Pt:Z 68719476735 (B 3966) 13 (B 3966):=c7 Le (G (b4 (a2 (b8 p7)) q9) a1) No
lemma Pu:Z 68719476735 (B 3967) 13 (B 3967):=c7 Lf (G y1 a1) Np
lemma Pv:Z 68719476735 (B 3999) 13 (B 3999):=c7 Lg (G (a6 3999 (a5 E4)) (G (a6 3999 (a5 E3)) (G (b4 (a3 (b8 p7)) x8) (G (b4 (a2 (b5 p7)) Yl) (G (b4 (a3 (b5 p7)) Ym) a1))))) Nq
lemma Pw:Z 68719476735 (B 4015) 13 (B 4015):=c7 Lh (G (b4 (a2 (b6 p7)) z9) a1) Nr
lemma Px:Z 68719476735 (B 4023) 13 (B 4023):=c7 Li (G (b4 (a3 (b6 p7)) Yn) (G (b4 (a2 (b7 p7)) Yo) (G (b4 (a3 (b7 p7)) Yp) (G (b4 (b8 v3) Yq) a1)))) Ns
lemma Py:Z 68719476735 (B 4027) 13 (B 4027):=c7 Lj (G (b4 (a2 (b5 v3)) x5) a1) Nt
lemma Pz:Z 68719476735 (B 4029) 13 (B 4029):=c7 Lk (G W6 a1) Nu
lemma Qa:Z 68719476735 (B 4030) 13 (B 4030):=c7 Ll (G (b4 (a3 (b5 v3)) q9) a1) Nv
lemma Qb:Z 68719476735 (B 4031) 13 (B 4031):=c7 Lm (G Yr (G Ys (G Yt (G Yu (G (a6 4031 (a5 t9)) (G (a6 4031 (a5 E7)) a1)))))) Nw
lemma Qc:Z 68719476735 (B 4063) 13 (B 4063):=B1 (k:=10) Ln (G A8 (G F9 (G (a6 4063 (a5 V8)) (G (a6 4063 (a5 E4)) (G F8 (G (a6 4063 (a5 Bf)) (G x8 a1))))))) (b6 v3) Nx
lemma Qd:Z 68719476735 (B 4079) 13 (B 4079):=c7 Lo (G z9 a1) Ny
lemma Qe:Z 68719476735 (B 4087) 13 (B 4087):=c7 Lp (G E6 a1) Nz
lemma Qf:Z 68719476735 (B 4091) 13 (B 4091):=c7 Lq (G x5 a1) Oa
lemma Qg:Z 68719476735 (B 4093) 13 (B 4093):=B1 (k:=10) Lr (G (a6 4093 (a5 Y0)) (G (a6 4093 (a5 E7)) (G (a6 4093 (a5 Y5)) (G (a6 4093 (a5 Y6)) (G (a6 4093 (a5 t9)) a1))))) (a2 (b7 v3)) Ob
lemma Qh:Z 68719476735 (B 4094) 13 (B 4094):=c7 Ls (G q9 a1) Oc
lemma Qi:Z 68719476735 (B 4095) 13 (B 4095):=B1 (k:=10) Lt (G Zk (G X2 (G Y0 (G Y6 (G Zl (G t9 (G W4 (G F1 (G Y5 (G Zx a1)))))))))) (a3 (b7 v3)) Od
abbrev L5:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Fe:List E:=V 68719476735 653341883 [] F
abbrev Ev:List (List E):=Fe.sublists.filter (fun l=>e6 68719476735 [] l&&X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:Ev.all (fun l=>L5.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cx:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Ca {m:ℕ} (h:Z 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬i7 (b9 68719476735) (d5 68719476735) 653341883 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cx x (J3 F m x hx)
  simpa [Bool.and_eq_true,e3,and_assoc] using hp
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem En
  (every:∀ m ∈ L5,Z 68719476735 (B m) 13 (B m)):y9 68719476735 13:=by
 apply a5
 apply u3
 have chk:Y 68719476735 653341883 68066134852 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Dn (B8 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Eh l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ca (every m hm) zs hz hp
lemma Ej:y9 68719476735 13:=En (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ol (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Om (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) On (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Oo (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Op (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Oq (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Os (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ot (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ou (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ov (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ow (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ox (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Oy (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Oz (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pa (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pb (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pc (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pd (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pe (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pf (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pg (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ph (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pi (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pj (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pk (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pl (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pm (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pn (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Po (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pp (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pq (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pr (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ps (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pt (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pu (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pv (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pw (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Px (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Py (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Pz (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qa (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qb (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qc (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qd (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qe (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qf (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qg (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qh (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Qi a1)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,D5 g) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(653341883:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e0 d3 (F3 d3) (d1 m1 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Fi i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d1 m1 i=0
      . exact Or.inl hx0
      . by_cases hx1:d1 m1 i=d3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (El M9 (Nat.le_of_not_lt h))
 have hfin:d1 (x4 C.gates m1) C.output=e1:=by
  rw [← Fh,d1,Es,List.map_map]
  congr 1;unfold m1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J9 (Fd C.gates hF B7.1 B7.2.1 12 m1 (F3 d3) M9 Mf hinv C.output hfin) hs
 rw [← B7.2.2] at hb
 exact Ej hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Qs (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (653341883:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125248__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def D6:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,10]⟩,⟨.or,[9,12]⟩,⟨.not,[8]⟩,⟨.or,[4,7]⟩,⟨.and,[13,15]⟩,⟨.or,[6,16]⟩,⟨.or,[12,15]⟩,⟨.or,[5,17]⟩,⟨.and,[2,6]⟩,⟨.not,[19]⟩,⟨.and,[0,14]⟩,⟨.and,[18,21]⟩,⟨.or,[20,23]⟩,⟨.or,[22,24]⟩],25⟩
theorem Qo:PEqualNP.MetaComplexity.FanInTwo D6:=by
 intro g hg
 simp only [D6,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125248__k14_aux
open PEqualNP.Outside.V_meta_125248__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125248__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨D6, Qo, ?_, ?_, ?_⟩, fun C hb hrb hr => Qs C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
