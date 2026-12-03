import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125370__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e8:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>e8 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e8 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,e8 k (insert z av))
def f2:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>f2 u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,f2 u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,f2 u (insert z av0) av)
def Y2 (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def j5 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Y2 bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e6:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',j5 bop uop s z s'/\e6 zs s'
variable {bop uop goal}
theorem N3 {k n:ℕ} {av:Finset α} (h:e8 bop uop goal k av) (hle:k<=n) :
  e8 bop uop goal n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem C2 {k:ℕ} {av1 av2:Finset α} (h:e8 bop uop goal k av1) (hsub:av1 ⊆ av2) :
  e8 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem E7 {u:ℕ} {av0 av1 av2:Finset α}
  (h:f2 bop uop u av0 av1) (hsub:av2 ⊆ av1):f2 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem M3 {u m:ℕ} {av0 av:Finset α}
  (hr:f2 bop uop u av0 av) (hb:e8 bop uop goal m av) :
  e8 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using C2 hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem K3 {u:ℕ} {av0 av:Finset α} (h:f2 bop uop u av0 av) :
  f2 bop uop (u+1) av0 av:=Or.inl h
theorem K7 {u:ℕ} {av0 av:Finset α} (h:f2 bop uop u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  f2 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem K8 {u:ℕ} {av0 av:Finset α} (h:f2 bop uop u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  f2 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem Fq {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:f2 bop uop u av0 s) (hs:j5 bop uop s z s') :
  f2 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact E7 (K7 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact E7 (K8 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem L5 {k:ℕ} {av:Finset α} (h:e8 bop uop goal k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e6 bop uop goal zs s:=by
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
theorem Fe {zs:List α} {s:Finset α} (h:e6 bop uop goal zs s) :
  e8 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
  have hb:=ih htl
  have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,C2 hb hsub⟩)
  . exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,C2 hb hsub⟩)
theorem n5 {zs:List α} {s:Finset α} (h:e6 bop uop goal zs s) :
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
theorem Ez (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:e6 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem F0 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e6 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=n5 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def F7 (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Y2 bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i9:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',F7 bop uop ls s z s'/\i9 z zs s'
variable {bop uop goal}
theorem w2 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i9 bop uop goal ls zs s) :
  e6 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Gb {s0 s1 f5:Finset ℕ} {z1 z2:ℕ}
  (h1:j5 bop uop s0 z1 s1) (h2:j5 bop uop s1 z2 f5)
  (hnot:¬ F7 bop uop z1 s1 z2 f5) :
  (∃ s' ⊆ s0,j5 bop uop s' z1 f5) \/
  (z2 < z1/\∃ sm,j5 bop uop s0 z2 sm/\j5 bop uop sm z1 f5):=by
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
def x3:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\x3 xs ys)
 | _,_=>False
lemma Ey (pfx:List ℕ) {xs ys:List ℕ} (h:x3 xs ys) :
  x3 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Gf:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ x3 ys xs:=by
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
lemma Fo {p q:List ℕ} {s0 s1 f5:Finset ℕ}
  (h1:g7 bop uop p s0 s1) (h2:g7 bop uop q s1 f5) :
  g7 bop uop (p++q) s0 f5:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Gc {p:List ℕ} {s0 s1 f5:Finset ℕ} {z:ℕ}
  (h1:g7 bop uop p s0 s1) (h2:j5 bop uop s1 z f5) :
  g7 bop uop (p++[z]) s0 f5 :=
 Fo h1 ⟨f5,h2,rfl⟩
lemma Ep {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:g7 bop uop p s0 s1) (h2:e6 bop uop goal q s1) :
  e6 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Fj {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:g7 bop uop p s0 s) :
  f2 bop uop p.length av0 s:=by
 have h0:f2 bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 f5:Finset ℕ),
   f2 bop uop u av0 s1->g7 bop uop p s1 f5->f2 bop uop (u+p.length) av0 f5:=by
  intro p;induction p with
  | nil=>intro u s1 f5 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 f5 hr ⟨sm,hst,htr⟩
   have hr':=Fq hr hst
   have res:=ih (u+1) sm f5 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Fn {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e6 bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e6 bop uop goal ys s')->¬ x3 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   g7 bop uop pfx s0 s ->
   e6 bop uop goal sfx s ->
   i9 bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next,hst2,htr_tl⟩
  have hpor2:F7 bop uop (pfx.getLastD 0) s z2 s_next:=by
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
    rcases Gb hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:f2 bop uop prev_rev.reverse.length av0 s' :=
       E7 (Fj hs0 hr_prev) hs'sub
      have htr_short:e6 bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:e8 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Fe htr_short
      have hb_all:e8 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       M3 hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=L5 hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:e6 bop uop goal ys s0 :=
       Ep hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:x3 ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact Ey prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':g7 bop uop (pfx++[z2]) s0 s_next:=Gc hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem Gg {k:ℕ} {av0:Finset ℕ} (h:e8 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,i9 bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=L5 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e6 bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e6 bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e6 bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Gf t (fun xs=>∃ s ⊆ av0,e6 bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Fn hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem k6 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem k7 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Hq {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem B9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma O3 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e7 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e1 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma v5 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d8 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma C3 (x l:ℕ):a5 x l=(x/64^l) % 64:=by
 unfold a5
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma i1 (x:ℕ):a5 x 0=x % 64:=by rw [C3];simp
lemma i0 (x l:ℕ):a5 x (l+1)=a5 (x/64) l:=by
 rw [C3,C3,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma n7 (x y l:ℕ):a5 (x&&&y) l=a5 x l&&&a5 y l:=by
 unfold a5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma y8 (x y l:ℕ):a5 (x|||y) l=a5 x l|||a5 y l:=by
 unfold a5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma J9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 x l+a5 y l < 64) ->
  x+y < 64^L/\∀ l < L,a5 (x+y) l=a5 x l+a5 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [i1] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a5 (x/64) l+a5 (y/64) l < 64:=fun l hl=>by
   simpa [i0] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [i1,i1,i1,hmod]
    | succ l=>rw [i0,i0,i0,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 y l<=a5 x l) ->
  x - y < 64^L/\∀ l < L,a5 (x - y) l=a5 x l - a5 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [i1] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a5 (y/64) l<=a5 (x/64) l:=fun l hl=>by
   simpa [i0] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a5 b l<=a5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [i1] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [i0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [i1,i1,i1,hmod]
  | succ l=>rw [i0,i0,i0,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g6 L
def k4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k4 K rest
lemma w1:∀ (L x:ℕ),x < 64^L ->
  (x&&&g6 L=g6 L<->∀ l < L,32<=a5 x l):=by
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
    | zero=>rw [i1];exact h0
    | succ l=>rw [i0];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [i1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [i0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma K2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  k4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a5 (k4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold k4
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [i1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [i0]
     have hdiv:((32+K - p.2)+64*k4 K rest)/64=k4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma y3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma G7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma G2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Gi {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Fp {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Fy {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Gj {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Gm {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma u8 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d7 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e4 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma O0 (M a b:ℕ):b9 M a b=b9 M b a:=by
 simp [b9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma i2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma i7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma y7 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma n8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma K4 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e4 M' av (a&&&M')) (hb:e4 M' av (b&&&M'))
  (hz:z ∈ b9 M a b) :
  e4 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b9 M' a' b'):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [i2] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,i2];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [i7] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,n8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,n8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma K5 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e4 M' av (a&&&M')) (hz:z ∈ d7 M a) :
  e4 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d7 M' a'):=by
 simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [y7 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d4 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma j3 (M' w:ℕ):d4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d4;simp
theorem Er {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e6 (b9 M) (d7 M) target zs s ->
   (∀ w ∈ s,e4 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d4 M' w=true)).card<=zs.length /\
    e8 (b9 M') (d7 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d4 M' target=false:=by
   cases h:d4 M' target
   . rfl
   . rcases (j3 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d4 M' w=true)=∅:=by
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
  have hinv_rest:∀ w ∈ rest,e4 M' av (w&&&M'):=fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d4 M' w=true)).card <=
      (rest.filter (fun w=>d4 M' w=true)).card +
      (if d4 M' a=true then 1 else 0)+(if d4 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d4 M' w=true))
      (rest.filter (fun w=>d4 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d4 M' w=true)).card <=
       (if d4 M' a=true then 1 else 0)+(if d4 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d4 M' w=true)).card =
      (rest.filter (fun w=>d4 M' w=true)).card+(if d4 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d4 M' a=true->d4 M' b=true->d4 M' z=true:=by
     intro hfa hfb
     rw [j3] at hfa hfb ⊢
     simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [i2]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [i7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d4 M' a=true\/d4 M' b=true\/d4 M' z=true
    . have hz_in:e4 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (j3 M' a).mp hfa with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i2,h0];left;simp
           . rw [i7,h0,Nat.zero_or];exact hb_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [i7,h1,Nat.or_comm,n8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j3 M' b).mp hfb with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i2,h0];left;simp
           . rw [i7,h0,Nat.or_zero];exact ha_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i2,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [i7,h1,n8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j3 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e4 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d4 M' a <;> cases hfb:d4 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d4 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d4 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d4 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases K4 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e4 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e4 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hflat_eq:d4 M' z=d4 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,j3,j3,y7 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d4 M' w=true)).card <=
      (rest.filter (fun w=>d4 M' w=true)).card+(if d4 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d4 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d4 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d4 M' w=true)).card =
      (rest.filter (fun w=>d4 M' w=true)).card+(if d4 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d4 M' a=true
    . have hz_in:e4 M' av (z&&&M'):=by
       rcases (j3 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e4 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases K5 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e4 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
      . have hinv':∀ w ∈ insert z rest,e4 M' (insert (z&&&M') av) (w&&&M'):=by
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
def n4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*n4 l
theorem F8 (l:List Bool) (i:ℕ):(n4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [n4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [n4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [n4];cases b
   . simp
   . simp;omega
def j2 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=n4 (pairs.map fun pq=>w.testBit pq.1)
def j1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=n4 (pairs.map fun pq=>w.testBit pq.2)
lemma M1 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (j2 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [j2,F8,M1]
lemma i5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (j1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [j1,F8,M1]
lemma Iw (pairs:List (ℕ×ℕ)) (a b:ℕ):j2 pairs (a&&&b)=j2 pairs a&&&j2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i6,i6,i6]
 split_ifs <;> simp
lemma Mx (pairs:List (ℕ×ℕ)) (a b:ℕ):j2 pairs (a|||b)=j2 pairs a|||j2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i6,i6,i6]
 split_ifs <;> simp
lemma Iu (pairs:List (ℕ×ℕ)) (a b:ℕ):j1 pairs (a&&&b)=j1 pairs a&&&j1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i5,i5,i5]
 split_ifs <;> simp
lemma Mw (pairs:List (ℕ×ℕ)) (a b:ℕ):j1 pairs (a|||b)=j1 pairs a|||j1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i5,i5,i5]
 split_ifs <;> simp
lemma Ix {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  j2 pairs (M^^^a)=(2^pairs.length - 1)^^^j2 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i6,i6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Iv {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  j1 pairs (M^^^a)=(2^pairs.length - 1)^^^j1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i5,i5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def y9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def G3 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def l9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>G3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!G3 (p,q)).map fun q=>(p,q))
lemma F1 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ l9 M target cells<->pq ∈ y9 M target cells:=by
 simp only [l9,y9,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:G3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma M5 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ l9 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [F1] at hpq
 simp only [y9,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def b2:ℕ:=9223372036854775807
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
 w.lo0=w.lo&&&b2/\w.hi0=w.hi&&&b2/\w.s00=w.s0&&&b2
lemma k8 (x y:ℕ):(x&&&b2)&&&(y&&&b2)=(x&&&y)&&&b2:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases b2.testBit r <;> rfl
lemma j8 (x y:ℕ):(x&&&b2)|||(y&&&b2)=(x|||y)&&&b2:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases b2.testBit r <;> rfl
lemma m8 (x y:ℕ):(x&&&b2)^^^(y&&&b2)=(x^^^y)&&&b2:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases b2.testBit r <;> rfl
structure J where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def b8 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def y1 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem l3 (n:ℕ) (f:ℕ->Bool):b8 n f=f n:=by cases n <;> rfl
theorem v4 {α:Type} (n:ℕ) (f:ℕ->α):y1 n f=f n:=by cases n <;> rfl
def e2 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h7 (x y:Bool):e2 x y=(x||y):=by cases x <;> rfl
def i3 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def v3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Jf (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i3 ls a b s=true:=by
 unfold i3;simp only [d8]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ie (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):v3 ls a s=true:=by
 unfold v3;simp only [d8]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d1 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d1 d w) ih) ws
theorem u9 (d:Bool):a9 d []=0:=rfl
theorem k5 (d:Bool) (w:E) (ws:List E):a9 d (w::ws)=(d1 d w)|||a9 d ws:=rfl
theorem M8 (d:Bool) (l1 l2:List E):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp [u9]
 | cons x xs ih=>simp [k5,ih,Nat.or_assoc]
theorem F5 (d:Bool) (ws:List E) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(d1 d w).testBit r):=by
 induction ws with
 | nil=>simp [u9]
 | cons w ws ih=>simp [k5,ih]
def w7 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun c4 sA=>Nat.beq (Nat.lor c4 sA) m60)
  (fun w tl ih =>
   y1 (Nat.land w.hi w.s1) (fun wA =>
   y1 (a9 true tl) (fun suf =>
   fun c4 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b8 (Nat.lor c4 w.s0) (fun g2 =>
      b8 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e2
          (Bool.rec (motive:=fun _=>Bool) false (ih g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih c4 s1) (Nat.beq (Nat.lor (Nat.lor c4 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih c4 s1) (Nat.beq (Nat.lor (Nat.lor c4 s1) suf) m60))
        (Nat.beq g2 c4))))
     true (Nat.beq (Nat.lor c4 sA) m60))))
  ws
def w9 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (w7 m60 ws 0 0) true (Nat.beq (a9 false ws) m60)
def H1 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem My (z:ℕ) (ws:List E):H1 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (H1 z xs) true (Nat.beq z x.tt)=_
  rw [d8,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g0 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (H1 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem M2 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  g0 cell z ws=true:=by
 unfold g0;simp only [d8,My]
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
def n3 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem A0 (xs:List E):∀ acc k,n3 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change n3 xs (x::acc) k=_;rw [ih];simp
def g8 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem N6 (target:ℕ) (ws:List E):g8 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g8];rfl
  | cons _ _=>simp [g8]
def k9 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e2 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e2 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v2 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e2 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b8 (Nat.land a.tt b.tt) fun ab =>
     b8 (Nat.lor a.tt b.tt) fun aob =>
      e2 (Nat.beq a.tt target)
      (e2 (Nat.beq b.tt target)
      (e2 (Nat.beq ab target)
      (e2 (Nat.beq aob target)
      (e2 (Nat.beq ab ngoal)
      (e2 (Nat.beq aob ngoal)
       (b8 (Nat.xor cell a.tt) fun na =>
       b8 (Nat.xor cell b.tt) fun nb =>
        e2 (Nat.beq (Nat.land na b.tt) target)
        (e2 (Nat.beq (Nat.lor na b.tt) target)
        (e2 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b8 (Nat.land a.tt b.tt) fun ab =>
      b8 (Nat.lor a.tt b.tt) fun aob =>
       e2 (Nat.beq a.tt target)
       (e2 (Nat.beq b.tt target)
       (e2 (Nat.beq c.tt target)
       (e2 (Nat.beq (Nat.land ab c.tt) target)
       (e2 (Nat.beq (Nat.lor aob c.tt) target)
       (e2 (Nat.beq (Nat.lor ab c.tt) target)
       (e2 (Nat.beq (Nat.land aob c.tt) target)
       (e2 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (e2 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (e2 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def x6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem S9 (ws:List E):x6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change x6 _+1=_+1;rw [ih]
def t1 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (w9 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a9 false c) m60))
  chkT
def c2 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def D1 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def d0 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem o5 (ws:List E):c2 ws=a9 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (c2 ws)=Nat.lor w.s0 (a9 false ws);rw [ih]
theorem O2 (ws:List E):D1 ws=a9 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (D1 ws)=Nat.lor w.s1 (a9 true ws);rw [ih]
theorem G1 {ws:List E} (h:∀ w ∈ ws,g4 w) :
  d0 ws=c2 ws&&&b2:=by
 induction ws with
 | nil=>simp [d0,c2]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||d0 ws)=(w.s0|||c2 ws)&&&b2
  rw [hw.2.2,htl,j8]
def F9 (m60 m63:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 b8 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    b8 (Nat.xor zlo zhi) fun zs1 =>
    b8 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (n3 mid post fun m=>n3 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (c2 pre) (c2 mid)) (c2 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (d0 post)) zs00) m63)
def G0 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b8 (Nat.lor x y) fun zc =>
 b8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (F9 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def l6 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (G0 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i3 ls a.tt b.tt tt)
def o4 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (l6 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (l6 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def w6 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (o4 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def K9 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b8 (Nat.xor zlo zhi) fun zs1 =>
 b8 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    b8 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     n3 mid post fun m=>n3 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (c2 post)) zs0) m60)
def L4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b8 (Nat.lor x y) fun zc =>
 b8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (K9 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def w4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (L4 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i3 ls a.tt b.tt tt)
def C0 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (w4 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (w4 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def E8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (C0 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def S6 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b8 (Nat.xor zlo zhi) fun zs1 =>
 b8 (Nat.lor (Nat.lor pmCut (D1 post)) zs1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b8 (Nat.land zlo zs1) fun zs0 =>
   b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b8 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    n3 mid post fun m=>n3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>t1 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e2
   (Bool.rec (motive:=fun _=>Bool) false
    (b8 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>t1 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e2
   (Bool.rec (motive:=fun _=>Bool) false
    (b8 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>t1 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b8 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>t1 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def S7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b8 (Nat.lor x y) fun zc =>
 b8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (S6 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def x4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (S7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i3 ls a.tt b.tt tt)
def C7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def G6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (C7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Y3 (m60 m63 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a:E) (preCut:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 b8 (Nat.lor (Nat.lor preCut (D1 post)) a.s1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b8 (Nat.xor m60 a.lo) fun zlo =>
   b8 (Nat.xor m60 a.hi) fun zhi =>
   b8 (Nat.land a.hi a.s1) fun zs0 =>
   b8 (Nat.xor m63 a.lo0) fun zlo0 =>
   b8 (Nat.xor m63 a.hi0) fun zhi0 =>
   b8 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    n3 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>t1 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b8 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>t1 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pza (nw::a::r))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))
def Y4 (cell m60 m63 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 b8 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Y3 m60 m63 guard maxNext sz next a preCut pre post tt pz0)
    (g0 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def D7 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E):Bool :=
 b8 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Y4 cell m60 m63 guard maxNext sz pz next ws a preCut pre post tt)
   (v3 ls a.tt tt)
def I4 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (D7 cell m60 m63 guard maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def z3:ℕ:=1267650600228229401496703205375
def Ef {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma D2 {α:Type} (b:Bool) (f:Bool->α):Ef b f=f b:=by
 cases b <;> rfl
def v6 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b8 (x6 ws) fun sz =>
  b8 (Nat.succ nk) fun maxNext =>
   e2 (g8 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (e2 (G6 cell m60 guard maxNext sz ls pz next ws ws [] 0)
        (I4 cell m60 m63 guard maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (w6 cell m60 m63 guard ls pz next ws ws [] 0)
       (E8 cell m60 guard ls pz next ws ws [] 0)
       isSmall)
      (Nat.beq (c2 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def O (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 y1 (Nat.land m60 b2) fun m63 =>
  Ef (Nat.ble m60 z3) fun isSmall =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
    (fun _ _ ws=>g8 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
      (fun _ _ ws=>k9 target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
        (fun _ _ ws=>v2 cell target ngoal ws)
        (fun k2 _=>v6 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih)
        k1)
      k)
def g1 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def i8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List J :=
 if chkT then (if Nat.beq (a9 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if w9 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem N4 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  t1 m60 chkT chkS next ls pz c=(i8 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold t1 i8;simp only [d8]
 cases chkT <;> cases chkS <;> cases Nat.beq (a9 false c) m60 <;> cases w9 m60 c <;> simp
def f6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List J :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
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
 let baseZ:=Nat.lor (Nat.lor pmCut (a9 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then i8 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then i8 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then i8 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then i8 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def h6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List J
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d1 d b
  let r:=g1 pre mid post
  f6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  f6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  h6 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d1 d a
  h6 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g3 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def v0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r post:List E):List J :=
 let tt:=Nat.xor cell a.tt
 if !v3 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g0 cell tt ws then [] else
 let m63:=Nat.land m60 b2
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let zlo0:=Nat.xor m63 a.lo0
 let zhi0:=Nat.xor m63 a.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩
 let baseZ:=Nat.lor (Nat.lor preCut (a9 d post)) (if d then a.s1 else zs0)
 (if Nat.ble sz maxNext&&Nat.beq baseZ m60
  then i8 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then i8 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def n0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::post,pre,preCut =>
  v0 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  n0 cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (d1 d a))
def g9 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=x6 st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a9 false st0.ws) m60 then g3 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  g3 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  n0 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma F6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem N9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold x4 S7 S6 f6 g1
 simp only [l3,d8,A0,h7,N4,O2,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i3 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          F6,hd,Bool.and_assoc]
 . cases i3 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          F6,hd,Bool.and_assoc]
theorem Gs (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   C7 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (h6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (C7 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d8,d8,ih,N9,N9]
  simp only [h6,d1,d8,List.any_append]
  cases (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem M9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   G6 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g3 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (G6 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (C7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d8,ih,Gs]
  simp only [g3,d1,d8,List.any_append]
  cases (h6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Qh (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut:ℕ) (pre post:List E) :
  D7 cell m60 (Nat.land m60 b2) guard maxNext sz ls pz next ws a preCut pre post =
   (v0 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold D7 Y4 Y3 v0
 simp only [l3,d8,A0,h7,N4,O2,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases v3 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g0 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,F6,hd,Bool.and_assoc]
theorem T1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   I4 cell m60 (Nat.land m60 b2) guard maxNext sz ls pz next ws rem pre preCut =
    (n0 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (I4 cell m60 (Nat.land m60 b2) guard maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut a.s1)) true
   (D7 cell m60 (Nat.land m60 b2) guard maxNext sz ls pz next ws a preCut pre post)=_
  rw [d8,ih,Qh]
  simp only [n0,d1,d8,List.any_append]
  cases (v0 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem M0 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) :
  l6 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (c2 pre) (c2 mid)) (g1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold l6 G0 F9 f6 g1
 simp only [l3,d8,A0,o5,i8,Bool.false_and]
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
theorem Fw (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut0,
   o4 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (h6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (c2 pre) (c2 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [o4] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (o4 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (l6 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (l6 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [d8,d8] at h
  simp only [h6,d1,d8,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact M0 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact M0 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (c2 pre) (c2 mid)) b.s0=Nat.lor (c2 pre) (c2 (b::mid)):=by
     change ((c2 pre|||c2 mid)|||b.s0)=(c2 pre|||(b.s0|||c2 mid))
     rw [Nat.or_assoc,Nat.or_comm (c2 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Fx (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   w6 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c2 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [w6] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (w6 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (o4 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [d8] at h
  simp only [g3,d1,d8,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (c2 pre) (c2 [])=c2 pre:=by
     change c2 pre|||0=c2 pre;simp
    rw [← h0]
    exact Fw cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (c2 pre) a.s0=c2 (a::pre):=by
     change c2 pre|||a.s0=a.s0|||c2 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem K1 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pre mid post:List E) (isOr:Bool)
  (ha:g4 a) (hb:g4 b) (hpre:∀ w ∈ pre,g4 w) (hmid:∀ w ∈ mid,g4 w)
  (hpost:∀ w ∈ post,g4 w) :
  (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (c2 pre) (c2 mid)) (g1 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  l6 cell m60 (Nat.land m60 b2) guard ls pz next ws a b
   (Nat.lor (d0 pre) (d0 mid)) pre mid post isOr=true:=by
 unfold l6 G0 F9 f6 g1
 simp only [l3,d8,A0,o5,i8,Bool.false_and]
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
 have hpm0:Nat.lor (d0 pre) (d0 mid)=(Nat.lor (a9 false pre) (a9 false mid))&&&b2:=by
  change d0 pre|||d0 mid=(a9 false pre|||a9 false mid)&&&b2
  rw [G1 hpre,G1 hmid,o5,o5,j8]
 have hpost0:d0 post=a9 false post&&&b2:=by
  rw [G1 hpost,o5]
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil] at h ⊢
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0)) =
       (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))&&&b2:=by
      change (a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)) =
       ((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&b2
      rw [ha.1,hb.1,ha.2.1,hb.2.1,k8,k8,m8,k8]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d0 pre) (d0 mid)) (d0 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 b2)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a9 false pre|||a9 false mid)&&&b2)|||(a9 false post&&&b2)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&b2)=m60&&&b2
      rw [j8,j8];exact congrArg (·&&&b2) hm60'
     have hp':i3 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by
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
       (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))&&&b2:=by
      change (a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)) =
       ((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&b2
      rw [ha.1,hb.1,ha.2.1,hb.2.1,j8,j8,m8,k8]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d0 pre) (d0 mid)) (d0 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 b2)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a9 false pre|||a9 false mid)&&&b2)|||(a9 false post&&&b2)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&b2)=m60&&&b2
      rw [j8,j8];exact congrArg (·&&&b2) hm60'
     have hp':i3 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':g0 cell (Nat.lor a.tt b.tt) ws=true:=by
      simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Eu (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) (ha:g4 a) (hpre:∀ w ∈ pre,g4 w) :
  ∀ rem mid,(∀ w ∈ rem,g4 w)->(∀ w ∈ mid,g4 w) ->
   (h6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (c2 pre) (c2 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   o4 cell m60 (Nat.land m60 b2) guard ls pz next ws a pre rem mid
    (Nat.lor (d0 pre) (d0 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [h6] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:g4 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,g4 w:=fun w hw=>hrem w (by simp [hw])
  simp only [h6,d1,d8,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (o4 cell m60 (Nat.land m60 b2) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (d0 pre) (d0 mid)) b.s00)) true
    (l6 cell m60 (Nat.land m60 b2) guard ls pz next ws a b (Nat.lor (d0 pre) (d0 mid)) pre mid post true))
   true
   (l6 cell m60 (Nat.land m60 b2) guard ls pz next ws a b (Nat.lor (d0 pre) (d0 mid)) pre mid post false)=true
  rw [d8,d8]
  rcases h with (hf | ht) | hr
  . rw [K1 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [K1 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (c2 pre) (c2 mid)) b.s0=Nat.lor (c2 pre) (c2 (b::mid)):=by
     change ((c2 pre|||c2 mid)|||b.s0)=(c2 pre|||(b.s0|||c2 mid))
     rw [Nat.or_assoc,Nat.or_comm (c2 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (d0 pre) (d0 mid)) b.s00=Nat.lor (d0 pre) (d0 (b::mid)):=by
     change ((d0 pre|||d0 mid)|||b.s00)=(d0 pre|||(b.s00|||d0 mid))
     rw [Nat.or_assoc,Nat.or_comm (d0 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Ev (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre,(∀ w ∈ rem,g4 w)->(∀ w ∈ pre,g4 w) ->
   (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c2 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   w6 cell m60 (Nat.land m60 b2) guard ls pz next ws rem pre (d0 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g3] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:g4 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,g4 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g3,d1,d8,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (w6 cell m60 (Nat.land m60 b2) guard ls pz next ws rest (a::pre) (Nat.lor (d0 pre) a.s00)) true
   (o4 cell m60 (Nat.land m60 b2) guard ls pz next ws a pre rest [] (d0 pre))=true
  rw [d8]
  rcases h with hi | hr
  . have h0:Nat.lor (c2 pre) (c2 [])=c2 pre:=by change c2 pre|||0=c2 pre;simp
    have h00:Nat.lor (d0 pre) (d0 [])=d0 pre:=by change d0 pre|||0=d0 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Eu cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (c2 pre) a.s0=c2 (a::pre):=by
     change c2 pre|||a.s0=a.s0|||c2 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (d0 pre) a.s00=d0 (a::pre):=by
     change d0 pre|||a.s00=a.s00|||d0 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem K0 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  w4 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold w4 L4 K9 f6 g1
 simp only [l3,d8,A0,o5,i8,Bool.false_and]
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
 . cases i3 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a9 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i3 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g0 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a9 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Et (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   C0 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (h6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (C0 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (w4 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (w4 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [d8,d8,ih,K0 cell m60 guard maxNext,K0 cell m60 guard maxNext]
  simp only [h6,d1,d8,List.any_append]
  cases (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem J7 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   E8 cell m60 guard ls pz next ws rem pre preCut =
    (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (E8 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (C0 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [d8,ih,Et cell m60 guard maxNext]
  simp only [g3,d1,d8,List.any_append]
  cases (h6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem If (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J) :
  v6 cell target m60 (Nat.land m60 b2) isSmall guard nk next st0.ls st0.pz st0.ws=true ->
   (g8 target st0.ws||(g9 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true:=by
 unfold v6 g9
 simp only [l3,h7,d8,M9,T1,o5,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (x6 st0.ws) (Nat.succ (Nat.succ nk))
   . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,Bool.or_eq_true] at hrest ⊢
     exact hrest
   . simp only [hsz,↓reduceIte] at hrest ⊢
     cases hc:Nat.beq (a9 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte] at hrest ⊢
       have hlen:=Nat.beq_eq.mp hsz
       rw [hlen]
       cases isSmall
       . simp only [↓reduceIte,Bool.false_eq_true] at hrest
         exact Fx cell m60 (Nat.land m60 b2) guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] 0 hrest
       . simp only [↓reduceIte] at hrest
         rw [J7 cell m60 guard (Nat.succ nk)] at hrest
         exact hrest
theorem Gl (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J)
  (hlow:∀ w ∈ st0.ws,g4 w) :
  (g8 target st0.ws||(g9 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true ->
   v6 cell target m60 (Nat.land m60 b2) isSmall guard nk next st0.ls st0.pz st0.ws=true:=by
 unfold v6 g9
 simp only [l3,h7,d8,M9,T1,o5,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (x6 st0.ws) (Nat.succ (Nat.succ nk))
   . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,Bool.or_eq_true] at hrest ⊢
     exact hrest
   . simp only [hsz,↓reduceIte] at hrest ⊢
     cases hc:Nat.beq (a9 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte] at hrest ⊢
       have hlen:=Nat.beq_eq.mp hsz
       rw [hlen] at hrest
       cases isSmall
       . simp only [↓reduceIte,Bool.false_eq_true]
         exact Ev cell m60 guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
       . simp only [↓reduceIte]
         rw [J7 cell m60 guard (Nat.succ nk)]
         exact hrest
theorem N2 (cell target ngoal m60 guard k:ℕ) (ls pz:ℕ) (ws:List E) :
  O cell target ngoal m60 guard (k+3) ls pz ws =
   v6 cell target m60 (Nat.land m60 b2) (Nat.ble m60 z3) guard (k+2)
    (O cell target ngoal m60 guard (k+2)) ls pz ws:=by
 unfold O;rw [v4,D2]
theorem n6 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g8 target s.ws)=true)
  (h2:(L.flatMap (g9 cell m60 guard (k+2))).all
   (fun s=>!O cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!O cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [N2]
 have hng:g8 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [Bool.not_eq_true']
 cases h:v6 cell target m60 (Nat.land m60 b2) (Nat.ble m60 z3) guard (k+2)
   (O cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws
 . rfl
 . exfalso
   have himp:=If cell target m60 (Nat.ble m60 z3) guard (k+2)
    (O cell target ngoal m60 guard (k+2)) s h
   rw [hng,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨c,hc,hnc⟩:=himp
   have hm:c ∈ L.flatMap (g9 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def N (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def U (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (N l)) guard) guard &&
 Nat.beq (a9 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then w9 m60 l else true)
end FastEval
section Soundness
def z8 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a5 x l<=1/\(a5 x l=1->P l)
structure c6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=j2 pairs w.tt
 hhi:w.hi=j1 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&b2
 hhi0:w.hi0=w.hi&&&b2
 hs00:w.s00=w.s0&&&b2
 ha:z8 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:z8 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Ho {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c6 M pairs lanes w):g4 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma m1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c6 M pairs lanes w) :
  z8 w.c lanes.length (fun l=>d4 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ u8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,y8]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=G7 ha1 hb1
 refine ⟨h1,fun he=>(j3 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma w3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i6,i5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma C1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i6,i5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i6,i5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Lo {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c6 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0&&&b.lo0,a.hi0&&&b.hi0,(a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [i2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Iw]
 . rw [ha.hhi,hb.hhi,Iu]
 . dsimp only;rw [ha.hlo0,hb.hlo0,k8]
 . dsimp only;rw [ha.hhi0,hb.hhi0,k8]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,k8,k8,m8,k8]
 . refine ⟨u8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [y8]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=G7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i2]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨y3 ha.hb.1,fun l hl=>?_⟩
   rw [n7]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=G2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i2,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Sf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c6 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0|||b.lo0,a.hi0|||b.hi0,(a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [i7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Mx]
 . rw [ha.hhi,hb.hhi,Mw]
 . dsimp only;rw [ha.hlo0,hb.hlo0,j8]
 . dsimp only;rw [ha.hhi0,hb.hhi0,j8]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,j8,j8,m8,k8]
 . refine ⟨y3 ha.ha.1,fun l hl=>?_⟩
   rw [n7]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=G2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [y8]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=G7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,n8 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,n8 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Lp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c6 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&b2
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  let lo0:=m63^^^a.lo0
  let hi0:=m63^^^a.hi0
  c6 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,lo0,hi0,lo0&&&(lo0^^^hi0),a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Ix (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Iv (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i6,i5]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . dsimp only;rw [ha.hlo0,m8]
 . dsimp only;rw [ha.hhi0,m8]
 . dsimp only;rw [ha.hlo0,ha.hhi0,m8,m8,m8,k8]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i6,i5]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases b2.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [y7 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [y7 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Fb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a5 (a.c&&&b.c) l<=a5 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,n7,y8]
 . exact Fp h1 h2 h3 h4
 . exact Fy h1 h2 h3 h4
lemma Il (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Kn (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d7 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma z4 (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Hr (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma u7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (h:e6 (b9 M) (d7 M) target zs (ws.map E.tt).toFinset) :
  a9 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [F5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ez (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Il M pairs[r].1 pairs[r].2) (Kn M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [y5 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [y5 (hwf w hw)] at hwr;simp [hr] at hwr
lemma w5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (h:e6 (b9 M) (d7 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a9 false ws=2^pairs.length - 1:=by
 have hcard_le:=n5 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [F5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=F0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (z4 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [w3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [w3 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Eq {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),e6 (b9 M) (d7 M) target zs s->s.card=zs.length ->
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
  have htcard:=n5 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=F0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (z4 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases z4 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases z4 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Hr M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=F0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (z4 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma C4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c6 M pairs lanes w)
  (R S:Finset ℕ) (c4 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),c4.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->c4.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor c4 sA) (a9 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e1,e1]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,F5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [y5 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [y5 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d1 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d1 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [y5 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Ew {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c6 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (c4 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),c4.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->c4.testBit r=false/\sA.testBit r=false) ->
   w7 (2^pairs.length - 1) ws c4 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S c4 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor c4 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e1];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S c4 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (y1 (Nat.land w.hi w.s1) (fun wA=>y1 (a9 true rest) (fun suf =>
   fun c4 sA=>Bool.rec (b8 (Nat.lor c4 w.s0) (fun g2=>b8 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e2
     (Bool.rec false (w7 (2^pairs.length - 1) rest g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (w7 (2^pairs.length - 1) rest c4 s1) (Nat.beq (Nat.lor (Nat.lor c4 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (w7 (2^pairs.length - 1) rest g2 sA) (Nat.beq (Nat.lor (Nat.lor g2 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (w7 (2^pairs.length - 1) rest c4 s1) (Nat.beq (Nat.lor (Nat.lor c4 s1) suf) (2^pairs.length - 1)))
     (Nat.beq g2 c4))))
    true (Nat.beq (Nat.lor c4 sA) (2^pairs.length - 1))))) c4 sA=true
  simp only [v4,l3,d8]
  by_cases hdone:Nat.beq (Nat.lor c4 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor c4 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e1,Nat.testBit_lor,w3 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->c4.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e1,Nat.testBit_lor,e7,C1 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor c4 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e1,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e1,Nat.testBit_lor,w3 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),c4.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e1,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e1,Nat.testBit_lor,e7,C1 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor c4 w.s0) c4=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor c4 w.s0=c4:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),c4.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [e1,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e1,Nat.testBit_lor,w3 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e1,Nat.testBit_lor,e7,C1 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=C4 rest hwf_r (R.erase w.tt) (S.erase w.tt) c4 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) c4 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor c4 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [e1,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e1,Nat.testBit_lor,w3 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e1,Nat.testBit_lor,e7,C1 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=C4 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c4 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c4 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h7,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=C4 rest hwf_r R (S.erase w.tt) c4 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) c4 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=C4 rest hwf_r (R.erase w.tt) S (Nat.lor c4 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor c4 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma E9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (h:e6 (b9 M) (d7 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  w9 (2^pairs.length - 1) ws=true:=by
 unfold w9;rw [d8]
 by_cases h0:Nat.beq (a9 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=n5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=w5 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Eq hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Ew ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma K6 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e6 (b9 M) (d7 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k9 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=B9 hnd h
  simp [k9,h7,ha]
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
     . rcases hz.1 with he | he <;> simp [k9,h7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k9,h7,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k9,h7,Bool.or_eq_true,Nat.beq_eq,e1];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=B9 hnd hs'
    simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k9,h7,hx,hae]
lemma Fu {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e6 (b9 M) (d7 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  v2 M target (M^^^target) ws=true:=by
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
 . have hr1:=K6 hnd h h1
   cases ws with
   | nil=>simp [k9] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v2,k9] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k9,h7,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [v2,l3,h7,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k9] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=n5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨f5,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp [v2,h7,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [v2,l3,h7,Bool.or_eq_true,Nat.beq_eq,e7,e1,v5]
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
         simp only [v2,l3,h7,Bool.or_eq_true,Nat.beq_eq,e7,e1]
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
def d6 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a5 w.c l).sum
lemma Fi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d6 ws l<=((ws.map E.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d6]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(m1 hwf_w).2 l hl
  simp only [d6,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d4 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d6 at iht;omega
  . have hc0:a5 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j7 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a5 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   f2 (b9 M_l) (d7 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,e4 M_l av (w.tt&&&M_l)) /\
   a5 pz l+lb_l+d6 ws l=32+u+k
lemma y6 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e8 (b9 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (hinv:j7 avM_fn lanes k pz ws)
  (htr:e6 (b9 M) (d7 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g6 lanes.length=g6 lanes.length:=by
 rw [w1 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e4 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Er hsub_l ht0_l ht1_l zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=M3 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (N3 hb_all (by omega))
 have hfc:=Fi hnd hwf hl
 omega
lemma Ff {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   (c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (a9 d l1)) (g1 pre (l1.reverse++acc) post) post false \/
    c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (a9 d l1)) (g1 pre (l1.reverse++acc) post) post true) ->
   c ∈ h6 cell m60 guard d maxNext sz ls pz ws a (d1 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,h6,List.mem_append,List.reverse_nil,u9,e1,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,h6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k5,e1,Nat.or_assoc] using hc
lemma Fg {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:J),
   (c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (g1 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (g1 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g3 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g3,List.mem_append,List.reverse_nil,u9,e1,Nat.or_zero] at hc ⊢
  left;exact Ff l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g3,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,k5,e1,Nat.or_assoc] using hc
lemma Gk {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   c ∈ v0 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (a9 d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ n0 cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,n0,List.mem_append,List.reverse_nil,u9,e1,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,n0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k5,e1,Nat.or_assoc] using hc
lemma M4 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d6 l1 l=d6 l2 l :=
 (hp.map _).sum_eq
lemma Ex {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c6 M pairs lanes a) (hwf_b:c6 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b9 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j7 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a5 pz l)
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
  j7 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l<=62 /\
   a5 pz0 l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l):=by
 have hac_bl:=m1 hwf_a
 have hbc_bl:=m1 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=y3 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact u8 (u8 hwf_a.ha.1 hwf_b.ha.1) (y3 hwf_a.hb.1)
  . exact u8 (y3 hwf_a.ha.1) (u8 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a5 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,n7,y8]
  . exact Gj h1 h2 h3 h4
  . exact Gm h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [n7]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (G2 h1 h2).1
 have hadd:=J9 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h9 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Fb hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a5 ((pz+(a.c&&&b.c)) - nw.c) l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:a5 (a.c&&&b.c) l<=a5 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    f2 (b9 M_l) (d7 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e4 M_l av' (w.tt&&&M_l)) /\
    a5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d6 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d6 ws l=a5 a.c l+a5 b.c l+d6 r l:=by
   rw [M4 hperm l];simp only [d6,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d6 (nw::r) l=a5 nw.c l+d6 r l:=by
   simp only [d6,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a5 a.c l=0/\a5 b.c l=0
  . rcases K4 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,K3 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a5 (a.c&&&b.c) l=0:=by rw [n7,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,K7 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a5 (a.c&&&b.c) l=0:=by rw [n7,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a5 a.c l=1\/a5 b.c l=1:=by omega
    have hz_in:e4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (j3 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i2,h0];left;simp
         . rw [i7,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [i7,h1,Nat.or_comm,n8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (j3 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i2,h0];left;simp
         . rw [i7,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i2,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [i7,h1,n8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Gi hca1 hcb1).2 hone
      rw [n7] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d6 (nw::b::r) l=a5 b.c l+d6 (nw::r) l:=by
    simp only [d6,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d6 (nw::a::r) l=a5 a.c l+d6 (nw::r) l:=by
    simp only [d6,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d6 (nw::a::b::r) l=a5 a.c l+a5 b.c l+d6 (nw::r) l:=by
    simp only [d6,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Fd {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c6 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d7 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j7 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a5 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j7 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l<=62/\a5 pz0 l=a5 pz l - a5 a.c l):=by
 have hac_bl:=m1 hwf_a
 have hsub0:=h9 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    f2 (b9 M_l) (d7 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e4 M_l av' (w.tt&&&M_l)) /\
    a5 (pz - a.c) l+lb_l+d6 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d6 ws l=a5 a.c l+d6 r l:=by
   rw [M4 hperm l];simp only [d6,List.map_cons,List.sum_cons]
  have hsum_nwr:d6 (nw::r) l=a5 a.c l+d6 r l:=by
   simp only [d6,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a5 a.c l=0
  . rcases K5 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,K3 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,K8 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a5 a.c l=1:=by omega
    have hz_in:e4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,y7 (hL_sub _ hmem)]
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
 . have hsa:=h9 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d6 (nw::a::r) l=a5 a.c l+d6 (nw::r) l:=by
    simp only [d6,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Hl {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e8 (b9 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (hinv:j7 avM_fn lanes (k+3) pz ws)
  (hpor:i9 (b9 M) (d7 M) target ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g9 M (2^pairs.length - 1) (g6 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c6 M pairs lanes w) /\
    j7 avM_fn lanes (k+2) c.pz c.ws /\
    i9 (b9 M) (d7 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=w2 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=B9 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=w2 htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=n5 htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32<=a5 pz l :=
   (w1 lanes.length pz hinv.1).mp (y6 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g6 lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ i8 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold i8;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=E9 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=w5 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a9 d cws=m60) ->
      ∃ c ∈ g3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c6 M pairs lanes w) /\
        j7 avM_fn lanes (k+2) c.pz c.ws /\
        i9 (b9 M) (d7 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:c6 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c6 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g0 M z ws=true :=
      M2 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i3 ls a.tt b.tt z=true:=Jf ls a.tt b.tt z hpor_ab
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
     have hwf_nw:c6 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 zlo0 zhi0 zs00 za zb zc nw ⊢
      . subst hz_eq;exact Lo hwf_a hwf_b
      . subst hz_eq;exact Sf hwf_a hwf_b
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
     have hli:=Ex (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c6 M pairs lanes w) /\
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
     have hstep_inv':j7 avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=y6 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [w1 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(w1 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a5 cpz l<=a5 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=m1 hwf_a;have hbc_bl:=m1 hwf_b
       have h31:∀ j < lanes.length,31<=a5 pz0 j:=by
        intro j hj
        have hq:a5 pz0 j+a5 nw.c j=a5 pz j+a5 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(m1 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(h9 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(h9 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=h9 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=h9 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:a9 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post)=a9 d r:=by
      simp [r,M8,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ f6 M m60 gd d (k+3) ws.length ls pz ws a b (d1 d a) (d1 d b)
       (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) r post isOr:=by
      unfold f6
      have hpor':i3 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e7,e1,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,e7,e1,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':g0 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e7,e1,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post)) (if d then zs1 else zs0) =
        d1 d nw|||a9 d r:=by
       rw [hbase_cut,e1,Nat.or_comm];cases d <;> rfl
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
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d1 d nw|||a9 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e7,e1,v5] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d1 d nw|||a9 d r) m60=true:=by simpa [Nat.beq_eq,k5] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||a9 d r) (d1 d b)) m60=true:=by
         rw [Nat.beq_eq,e1,← hcut,k5,k5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (a9 d r).testBit i <;> cases (d1 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||a9 d r) (d1 d a)) m60=true:=by
         rw [Nat.beq_eq,e1,← hcut,k5,k5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (a9 d r).testBit i <;> cases (d1 d a).testBit i <;> rfl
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
       apply Fg l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g1 (l0.reverse++[]) l1.reverse post=r:=by simp [g1,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold g9;simp only [S9]
    split_ifs with htight hcut0
    . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60:=by
       intro cws hnc hwfc hfc
       have hwr:ws.length<=rest.card+2:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
        have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
        have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
       have hclen:cws.length=k+3:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
       exact w5 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
      have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=O3 hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (O0 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
    . exfalso
      have h0:=w5 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      simp [h0] at hcut0
    . have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=O3 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>u7 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (O0 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>u7 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:g0 M z ws=true :=
     M2 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:v3 ls a.tt z=true:=Ie ls a.tt z (by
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
    have hwf_a:c6 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let m63:=m60&&&b2
    let zlo0:=m63^^^a.lo0
    let zhi0:=m63^^^a.hi0
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
    have hwf_nw:c6 M pairs lanes nw:=by
     subst hzeq
     exact Lp (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Fd (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,c6 M pairs lanes w:=by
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
    have hcpz_gd:cpz&&&gd=gd:=y6 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [w1 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(w1 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=m1 hwf_a
       have hsa:=h9 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:a9 true cws=m60:=u7 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (a9 true l0)) (a9 true post)=a9 true r:=by
     simp [r,M8]
    have hun:⟨z,cpz,cws⟩ ∈ v0 M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (a9 true l0)) r post:=by
     unfold v0
     have hpor':v3 ls a.tt (Nat.xor M a.tt)=true:=by simpa [v5,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':g0 M (Nat.xor M a.tt) ws=true:=by simpa [v5,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
       Nat.xor (Nat.land m60 b2) a.lo0,Nat.xor (Nat.land m60 b2) a.hi0,
       Nat.land (Nat.xor (Nat.land m60 b2) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 b2) a.lo0) (Nat.xor (Nat.land m60 b2) a.hi0)),
       a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq,m63,zlo0,zhi0]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a9 true l0)) (a9 true post)) a.s1=d1 true nw|||a9 true r:=by
      rw [hbase_cut,e1,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d1 true nw|||a9 true r) m60=true:=by simpa [Nat.beq_eq,k5] using hcut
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
    have hmem_un:⟨z,cpz,cws⟩ ∈ n0 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ n0 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Gk l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g9;simp only [S9]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Gh {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e8 (b9 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c6 M pairs lanes w) ->
   j7 avM_fn lanes k pz ws ->
   i9 (b9 M) (d7 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   O M target (M^^^target) (2^pairs.length - 1) (g6 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=B9 hnd hpor
  simp [O,v4,D2,N6,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   unfold O;rw [v4,D2]
   exact K6 hnd (w2 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    unfold O;rw [v4,D2]
    exact Fu hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (w2 hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    rw [N2]
    apply Gl M target (2^pairs.length - 1) (Nat.ble (2^pairs.length - 1) z3) (g6 lanes.length) (k+2)
     (O M target (M^^^target) (2^pairs.length - 1) (g6 lanes.length) (k+2)) ⟨ls,pz,ws⟩
     (fun w hw=>Ho (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [N6,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Hl hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def m3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*m3 tt rest
def m4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*m4 tt rest
lemma Fk (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  z8 (m3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [m3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold m3
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [i1];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*m3 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [i0]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*m3 tt rest)/64 =
       m3 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Fl (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  z8 (m4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [m4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold m4
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [i1];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*m4 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [i0]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*m4 tt rest)/64 =
       m4 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma N8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c6 M pairs lanes w) (hlen:ws.length<=63) :
  N ws < 64^lanes.length /\
  ∀ l < lanes.length,a5 (N ws) l=d6 ws l/\d6 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [N,d6,C3],by simp [d6]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=m1 hwf_w
  have hadd:=J9 lanes.length w.c (N rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a5 (w.c+N rest) l=a5 w.c l+d6 rest l /\
   a5 w.c l+d6 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def d9:ℕ:=36
def d5:ℕ:=68719476735
def e5:ℕ:=8647333406
lemma Hv:d5=2^d9 - 1:=by decide +kernel
lemma o2 (r:ℕ):d5.testBit r=decide (r < d9):=by
 rw [Hv,Nat.testBit_two_pow_sub_one]
def P2:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Xy (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def m9:List (List Bool):=P2.map Xy
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def I5 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def C5 (M k:ℕ):Prop:=¬ e8 (b9 M) (d7 M) (e5&&&M) k (I5 M)
def x5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (j2 pairs w.tt)&&Nat.beq w.hi (j1 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo b2)&&Nat.beq w.hi0 (Nat.land w.hi b2) &&
 Nat.beq w.s00 (Nat.land w.s0 b2) &&
 Nat.beq w.a (m3 w.tt lanes)&&Nat.beq w.b (m4 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v8 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=j2 pairs w
 let hi:=j1 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo b2
 let hi0:=Nat.land hi b2
 let s00:=Nat.land s0 b2
 let a:=m3 w lanes
 let b:=m4 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def j4:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j4 xs acc else j4 xs (x::acc)
lemma N5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:x5 M pairs lanes w=true):c6 M pairs lanes w:=by
 unfold x5 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e7,e1,v5] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Fk w.tt lanes
 . rw [hb];exact Fl w.tt lanes
def g5 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d2 (E:List (List Bool)) (i:ℕ):ℕ:=n4 (E.map fun w=>w.getD i false)
theorem Go (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem k3 (E:List (List Bool)) (i r:ℕ) :
  (d2 E i).testBit r=(E.getD r []).getD i false:=by
 rw [d2,F8,Go]
theorem G5 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem G4 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Gq {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g5 w g).getD i false=w.getD i false:=by
 simp only [g5,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Gp {w:List Bool} {g:Gate} :
  (g5 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g5,List.getD_eq_getElem?_getD]
theorem N0 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g5 w g)).getD r []=if r < E.length then g5 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem G8 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d2 (E.map (fun w=>g5 w g)) i=d2 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k3,k3,N0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Gq (by rw [hl _ (G5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [G4 (Nat.le_of_not_lt h)]
theorem Hd {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):d2 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k3,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (G5 h)];exact hi)
 . rw [G4 (Nat.le_of_not_lt h)];rfl
theorem Ik {E:List (List Bool)} (hN:E.length=d9) (i r:ℕ) (hr:d9<=r) :
  (d2 E i).testBit r=false:=by
 rw [k3,G4 (by omega)];rfl
lemma O1 {x:ℕ} (hx:∀ r,d9<=r->x.testBit r=false):x&&&d5=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,o2]
 by_cases h:r < d9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma P4 {x:ℕ} (hx:∀ r,d9<=r->x.testBit r=false):x|||d5=d5:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,o2]
 by_cases h:r < d9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def G9 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem m6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d9<=r->z.testBit r=false)) :
  d2 (E.map (fun w=>g5 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k3,N0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Gp (w:=E.getD r []) (g:=g)
   rw [hl _ (G5 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Hg {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d9) (av:Finset ℕ) (hinv:∀ i,e4 d5 av (d2 E i))
  (g:Gate) (hg:G9 g) :
  ∃ z,(e4 d5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b9 d5 a b) \/
    (∃ a ∈ av,z ∈ d7 d5 a)) /\
   d2 (E.map (fun w=>g5 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ik hN
 have hmk:∀ r,d9<=r->d5.testBit r=false:=fun r hr=>by rw [o2];simp;omega
 have hmk':∀ r,r < d9->d5.testBit r=true:=fun r hr=>by rw [o2];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d5,Or.inl (Or.inr (Or.inl rfl)),m6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),m6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d5,Or.inl (Or.inr (Or.inl rfl)),m6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d2 E i,Or.inl (hinv i),m6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],hi i r⟩
  . refine ⟨d2 E i,Or.inl (hinv i),m6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],hi i r⟩
  . refine ⟨d5^^^d2 E i,?_,m6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d5^^^d2 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d5^^^d2 E i=d5
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d2 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,k3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d2 E i&&&d2 E j,?_,m6 hl hN _ _ ?_⟩
    . by_cases hz0:d2 E i&&&d2 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d2 E i&&&d2 E j=d5
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,O1 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,O1 (hi i)];exact hinv i
            . by_cases he:d2 E i=d2 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d2 E i|||d2 E j,?_,m6 hl hN _ _ ?_⟩
    . by_cases hz0:d2 E i|||d2 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d2 E i|||d2 E j=d5
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,P4 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,P4 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d2 E i=d2 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d5^^^d2 E i,?_,m6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d5^^^d2 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d5^^^d2 E i=d5
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d2 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,k3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def A3 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g5 w g)) E
theorem Hk (gs:List Gate) :
  ∀ E,A3 gs E=E.map (fun w=>gs.foldl g5 w):=by
 induction gs with
 | nil=>intro E;simp [A3]
 | cons g gs ih=>intro E;show A3 gs (E.map (fun w=>g5 w g))=_;rw [ih,List.map_map];rfl
theorem Ig (gs:List Gate) (hg:∀ g ∈ gs,G9 g)
  (ht0:e5≠0) (ht1:e5≠d5) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=d9 ->
   (∀ i,e4 d5 av (d2 E i))->∀ o,d2 (A3 gs E) o=e5 ->
   e8 (b9 d5) (d7 d5) e5 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Hg hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g5 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g5,hl w0 hw0]
  have hN':(E.map (fun w=>g5 w g)).length=d9:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,e4 d5 av (d2 (E.map (fun w=>g5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [G8 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,e4 d5 (insert z av) (d2 (E.map (fun w=>g5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [G8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,e4 d5 (insert z av) (d2 (E.map (fun w=>g5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [G8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Vg:m9.length=d9:=by decide +kernel
lemma S8:∀ w ∈ m9,w.length=12:=by decide +kernel
lemma F2:e5≠0/\e5≠d5/\e5&&&d5=e5:=by decide +kernel
lemma It:(List.range 12).all (fun i =>
  let x:=d2 m9 i
  Nat.beq x 0||Nat.beq x d5||(F.map (fun u=>Nat.land u d5)).contains x)=true:=by decide +kernel
lemma Is:n4 (P2.map (fun p=>(8647333406:ℕ).testBit (6*p.1.val+p.2.val)))=e5:=by decide +kernel
def n9 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Fv (i j w k:Nat) :
  (n9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [n9]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [n9,if_pos h] using h
   . simp only [n9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [n9,if_pos h] using h.symm
   . simp only [n9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold n9
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e9:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>n9 i j (e9 xs w)
def F4:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (F4 xs)
theorem y4 (xs:List (Nat×Nat)) (w k:Nat) :
  (e9 xs w).testBit k=w.testBit (F4 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Fv i j _ k).trans (ih _)
theorem Fs (xs:List (Nat×Nat)):Function.Injective (e9 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(F4 xs).surjective k
 simpa only [y4] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Fr (xs:List (Nat×Nat)) (a b:Nat) :
  e9 xs (a&&&b)=e9 xs a&&&e9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [y4,Nat.testBit_land]
theorem Ga (xs:List (Nat×Nat)) (a b:Nat) :
  e9 xs (a|||b)=e9 xs a|||e9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [y4,Nat.testBit_lor]
theorem Ft (xs:List (Nat×Nat)) (a b:Nat) :
  e9 xs (a^^^b)=e9 xs a^^^e9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [y4,Nat.testBit_xor]
theorem Fm (xs:List (Nat×Nat)):e9 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [y4]
theorem Fh (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  e8 (b9 m) (d7 m) g k s ->
  e8 (b9 (e9 xs m)) (d7 (e9 xs m))
   (e9 xs g) k (s.image (e9 xs)):=by
 let f:=e9 xs
 have fi:Function.Injective f:=Fs xs
 have z0:f 0=0:=Fm xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Fr xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Ga xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ft xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def f4 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e8 (b9 M) (d7 M) (e5&&&M) k (f4 M A)
def x1:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::x1 xs (am/2) else x1 xs (am/2)
def B (am:ℕ):List ℕ:=x1 F am
theorem a6 {M k:ℕ} (h:H M F k):C5 M k:=h
theorem Hp {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):f4 M A ⊆ f4 M A':=by
 intro x hx
 simp only [f4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem J8 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (C2 hb (Hp h))
theorem b7 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 J8 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem M7 (L:List ℕ):∀ (am a:ℕ),a ∈ x1 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [x1] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [x1] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem a7 (am:ℕ) {M k:ℕ} (h:C5 M k):H M (B am) k :=
 J8 (fun a ha=>M7 F am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ f4 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i9 (b9 M) (d7 M) (e5&&&M) 0 zs S
theorem y2 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Gg hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem e3 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=by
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
   simp only [f4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def d3 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def T (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=l9 M target (List.range d9)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j4 raw []).map (v8 pairs lanes)
def m2 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=l9 M target (List.range d9)
 Nat.beq (Nat.land M d5) M &&
 Nat.beq target (Nat.land e5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g6 lanes.length) &&
 Nat.beq binit (k4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e5 p.1) 0&&!Nat.beq (Nat.land e5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (x5 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem L6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:m2 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!O M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 unfold m2 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,v5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l9 M target (List.range d9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=M5 M target (List.range d9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e8 (b9 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) (f4 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e5&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c6 M pairs lanes w:=fun w hw =>
  N5 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i9 (b9 M) (d7 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=w2 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n5 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=K2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=N8 hwf_l (by omega)
 have hsub_bi:=h9 lanes.length (k4 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j7 (fun M'=>f4 M' A) lanes K (binit - N l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,f4 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - N l)&&&guard=guard:=by
  rw [hguard]
  exact y6 (avM_fn:=fun M'=>f4 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u7 hpairs hwf_l htr'
    rw [hl,u9] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d9,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d9
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,o2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d9,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d9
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
         rw [Nat.testBit_land,o2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,F1,y9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:U m60 guard binit K l=true:=by
  unfold U
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u7 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact w5 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact E9 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d3 M req l=true:=by
  simp only [d3,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Gh (avM_fn:=fun M'=>f4 M' A) ht0 ht1 hpairs hL_props K 0
  (binit - N l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (N l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !O M target ngoal m60 guard K 0 (binit - N l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Hm (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e9 xs M=M')
  (hT:e9 xs (e5&&&M)=e5&&&M')
  (hA:(f4 M A).image (e9 xs)=f4 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Fh xs M (e5&&&M) k (f4 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
def X (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=l9 M target (List.range d9)
 Nat.beq (Nat.land M d5) M &&
 Nat.beq target (Nat.land e5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g6 lanes.length) &&
 Nat.beq binit (k4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e5 p.1) 0&&!Nat.beq (Nat.land e5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Gd (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  m2 M target ngoal m60 guard binit K lanes inpw A =
   (X M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (x5 M (l9 M target (List.range d9)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem M6:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j4 xs acc<->y ∈ xs\/y ∈ acc:=by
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
theorem Ge:∀ (xs acc:List ℕ),acc.Nodup->(j4 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j4];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j4,if_pos hc];exact ih acc h
  . rw [j4,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Y1 (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v8 pairs lanes w).tt=w:=by simp [v8,v4]
theorem Hj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v8 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Y1]
theorem N7 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (T M target lanes A).map E.tt =
   j4 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Hj _ _ _
theorem He {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  x5 M pairs lanes (v8 pairs lanes y)=true:=by
 unfold x5 v8
 simp only [v4,hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem N1 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ T M target lanes A) :
  ∃ x ∈ A,w=v8 (l9 M target (List.range d9)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [T,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(M6 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem F3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:X M target ngoal m60 guard binit K lanes=true) :
  m2 M target ngoal m60 guard binit K lanes (T M target lanes A) A=true:=by
 rw [Gd,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [N7];exact Ge _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=N1 hw
   exact He (by rw [e7,e7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((T M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [N7]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (M6 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=N1 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,(Y1 _ _ _).symm⟩)
def j6:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::j6 ws (m/2) else j6 ws (m/2)
theorem l5 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a4 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Fa {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a4 M req I:=by
 induction hsub with
 | slnil=>simp [a4]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a4,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a4 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a4]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem e0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M req (T M target lanes A)).filter
   (fun l=>d3 M req l&&U m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!O M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchkA:=F3 (A:=A) hchk
 apply L6 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold m2 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (T M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d3,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a4 M req (T M target lanes A):=Fa hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] (T M target lanes A)).filter
   (U m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!O M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine y2 (e0 (req:=[]) hchk hL ?_)
 simpa [d3] using hRoots
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Hq ha hl
theorem Gn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:m2 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ i9 (b9 M) (d7 M) target 0 zs (l.map E.tt).toFinset) :
  Y M A K req:=by
 unfold m2 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,v5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l9 M target (List.range d9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=M5 M target (List.range d9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e8 (b9 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) (f4 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e5&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c6 M pairs lanes w:=fun w hw =>
  N5 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i9 (b9 M) (d7 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=w2 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n5 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=K2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=N8 hwf_l (by omega)
 have hsub_bi:=h9 lanes.length (k4 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j7 (fun M'=>f4 M' A) lanes K (binit - N l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,f4 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - N l)&&&guard=guard:=by
  rw [hguard]
  exact y6 (avM_fn:=fun M'=>f4 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u7 hpairs hwf_l htr'
    rw [hl,u9] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d9,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d9
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,o2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d9,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d9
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
         rw [Nat.testBit_land,o2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,F1,y9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:U m60 guard binit K l=true:=by
  unfold U
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u7 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact w5 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact E9 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d3 M req l=true:=by
  simp only [d3,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d3 M req l&&U m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem a2 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a3 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a2 (a2 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a3 (a2 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a2 (a3 h)
theorem b3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a3 (a3 h)
def D0 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def V (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e9 xs M) M' &&
 Nat.beq (e9 xs (Nat.land e5 M)) (Nat.land e5 M') &&
 let B8:=(D0 M A).map (e9 xs)
 let L2:=D0 M' A'
 B8.all (fun x=>L2.contains x)&&L2.all (fun x=>B8.contains x)
theorem Eo {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ D0 M A<->x ∈ f4 M A:=by
 simp only [D0,f4,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e7]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Z (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:V xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold V at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e7,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Hm xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Eo]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Es {l inpw:List E}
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
theorem c5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=T M target lanes A
       if U m60 guard binit K inpw then
        !O M target ngoal m60 guard K 0 (Nat.sub binit (N inpw)) inpw
       else true)=true) :
  Y M A K A:=by
 have hchkA:=F3 (A:=A) hchk
 apply L6 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold m2 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ T M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold m2 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d3,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ T M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=T M target lanes A:=Es hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
abbrev Eg:List (ℕ×ℕ):=[]
abbrev vM:List E:=T 28679 20486 Eg F
abbrev vZ (k:ℕ) (s:J):Bool:=!O 28679 20486 8193 0xff 0 k s.ls s.pz s.ws
abbrev c4:List J:=((a4 28679 [] vM).filter (U 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev B8:List (ℕ×ℕ):=[(28679,4)]
abbrev vN:List E:=T 29127 20486 B8 F
abbrev wB (k:ℕ) (s:J):Bool:=!O 29127 20486 8641 0xfffff 32 k s.ls s.pz s.ws
abbrev g2:List J:=((a4 29127 [] vN).filter (U 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Eh:List (ℕ×ℕ):=[(117440967,5)]
abbrev vO:List E:=T 119275975 50855942 Eh (B 4093)
abbrev wC (k:ℕ) (s:J):Bool:=!O 119275975 50855942 68420033 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev wM:List J:=((a4 119275975 [] vO).filter (U 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Ei:List (ℕ×ℕ):=[(63250104378,7),(63265308672,7),(50163875886,7)]
abbrev vQ:List E:=T 67628433470 8630304798 Ei (B 2015)
abbrev wD (k:ℕ) (s:J):Bool:=!O 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev wN:List J:=((a4 67628433470 [] vQ).filter (U 0x7ffffffffffffffffffffffff 133152 141474 9)).map (fun l=>⟨0,Nat.sub 141474 (N l),l⟩)
abbrev Ej:List (ℕ×ℕ):=[(67628433470,10)]
abbrev vR:List E:=T 67628437438 8630306334 Ej (B 2015)
abbrev wE (k:ℕ) (s:J):Bool:=!O 67628437438 8630306334 58998131104 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev wO:List J:=((a4 67628437438 [] vR).filter (U 0x3ffffffffffffffffffffffffffffffffffffff 32 32 10)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Ek:List (ℕ×ℕ):=[]
abbrev vS:List E:=T 143395 135170 Ek F
abbrev wF (k:ℕ) (s:J):Bool:=!O 143395 135170 8225 0x1ff 0 k s.ls s.pz s.ws
abbrev wP:List J:=((a4 143395 [] vS).filter (U 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev Ck:List (ℕ×ℕ):=[(1863680,4)]
abbrev nF:List E:=T 1863687 544774 Ck F
abbrev pQ (k:ℕ) (s:J):Bool:=!O 1863687 544774 1318913 0xfffff 32 k s.ls s.pz s.ws
abbrev sF:List J:=((a4 1863687 [] nF).filter (U 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Cl:List (ℕ×ℕ):=[(184550091,6),(704645802,5)]
abbrev nG:List E:=T 721423083 50332170 Cl F
abbrev pR (k:ℕ) (s:J):Bool:=!O 721423083 50332170 671090913 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev sG:List J:=((a4 721423083 [] nG).filter (U 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (N l),l⟩)
abbrev Cm:List (ℕ×ℕ):=[(40812306470,7),(53687299250,7),(53700406400,7)]
abbrev nH:List E:=T 57996438966 4932630 Cm (B 2015)
abbrev pS (k:ℕ) (s:J):Bool:=!O 57996438966 4932630 57991506336 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev sH:List J:=((a4 57996438966 [] nH).filter (U 0x7ffffffffffffffffffffffff 133152 141474 9)).map (fun l=>⟨0,Nat.sub 141474 (N l),l⟩)
abbrev Cn:List (ℕ×ℕ):=[(218103821,4)]
abbrev nI:List E:=T 218104653 16777740 Cn F
abbrev pT (k:ℕ) (s:J):Bool:=!O 218104653 16777740 201326913 0xfffff 32 k s.ls s.pz s.ws
abbrev sI:List J:=((a4 218104653 [] nI).filter (U 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Co:List (ℕ×ℕ):=[(119275975,7),(391906752,7),(352322901,6),(318768339,6),(117440967,5)]
abbrev nJ:List E:=T 391906775 55051286 Co (B 4093)
abbrev pU (k:ℕ) (s:J):Bool:=!O 391906775 55051286 336855489 0xffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev sJ:List J:=((a4 391906775 [] nJ).filter (U 0xffffffffffffffff 545392672 596256865 8)).map (fun l=>⟨0,Nat.sub 596256865 (N l),l⟩)
abbrev Cp:List (ℕ×ℕ):=[(67628437438,11),(57996438966,10),(63265546240,9),(63250341946,9),(50164064302,9)]
abbrev Ch:List E:=T 67628691390 8630552094 Cp (B 2015)
abbrev x9 (k:ℕ) (s:J):Bool:=!O 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Dr:List J:=((a4 67628691390 [] Ch).filter (U 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523169 12)).map (fun l=>⟨0,Nat.sub 596523169 (N l),l⟩)
abbrev B1:List J:=[511].map (fun m=>let l:=j6 Ch m;⟨0,Nat.sub 596523169 (N l),l⟩)
abbrev D8:List J:=B1.flatMap (g9 67628691390 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 11)
abbrev Cq:List (ℕ×ℕ):=[(10905191040,4)]
abbrev nK:List E:=T 28353496704 8623490560 Cq (B 3967)
abbrev pV (k:ℕ) (s:J):Bool:=!O 28353496704 8623490560 19730006144 0xfffff 32 k s.ls s.pz s.ws
abbrev sK:List J:=((a4 28353496704 [] nK).filter (U 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Cr:List (ℕ×ℕ):=[(117440519,4)]
abbrev nL:List E:=T 7635468295 50855942 Cr (B 3807)
abbrev pW (k:ℕ) (s:J):Bool:=!O 7635468295 50855942 7584612353 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev sL:List J:=((a4 7635468295 [] nL).filter (U 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Cs:List (ℕ×ℕ):=[(704817792,7),(771754926,7),(704815146,6),(637689894,6)]
abbrev nM:List E:=T 771943342 33735182 Cs (B 2031)
abbrev pX (k:ℕ) (s:J):Bool:=!O 771943342 33735182 738208160 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev sM:List J:=((a4 771943342 [] nM).filter (U 0xffffffffffffffff 8521760 9320610 9)).map (fun l=>⟨0,Nat.sub 9320610 (N l),l⟩)
abbrev Ct:List (ℕ×ℕ):=[(20406153216,5)]
abbrev nN:List E:=T 20406154432 4789248 Ct (B 3039)
abbrev pY (k:ℕ) (s:J):Bool:=!O 20406154432 4789248 20401365184 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev sN:List J:=((a4 20406154432 [] nN).filter (U 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Cu:List (ℕ×ℕ):=[(318844928,4)]
abbrev nO:List E:=T 20719939584 50401280 Cu (B 4091)
abbrev pZ (k:ℕ) (s:J):Bool:=!O 20719939584 50401280 20669538304 0xfffff 32 k s.ls s.pz s.ws
abbrev sO:List J:=((a4 20719939584 [] nO).filter (U 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Cv:List (ℕ×ℕ):=[(10907811840,4)]
abbrev nP:List E:=T 28360310784 8630304768 Cv (B 3583)
abbrev qA (k:ℕ) (s:J):Bool:=!O 28360310784 8630304768 19730006016 0xfffff 32 k s.ls s.pz s.ws
abbrev sP:List J:=((a4 28360310784 [] nP).filter (U 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Cw:List (ℕ×ℕ):=[(50163875886,7),(40802344998,6),(704815146,6),(45097328682,6),(637689894,6)]
abbrev Ci:List E:=T 50164064302 8623669262 Cw (B 2046)
abbrev y0 (k:ℕ) (s:J):Bool:=!O 50164064302 8623669262 41540395040 0xffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Ds:List J:=((a4 50164064302 [] Ci).filter (U 0xffffffffffffffff 545392672 596523234 9)).map (fun l=>⟨0,Nat.sub 596523234 (N l),l⟩)
abbrev B2:List J:=[63].map (fun m=>let l:=j6 Ci m;⟨0,Nat.sub 596523234 (N l),l⟩)
abbrev D9:List J:=B2.flatMap (g9 50164064302 0xffffffffffffffff 545392672 8)
abbrev Cx:List (ℕ×ℕ):=[(289670208,4)]
abbrev nQ:List E:=T 323749056 55051264 Cx (B 3071)
abbrev qB (k:ℕ) (s:J):Bool:=!O 323749056 55051264 268697792 0xfffff 32 k s.ls s.pz s.ws
abbrev sQ:List J:=((a4 323749056 [] nQ).filter (U 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Cy:List (ℕ×ℕ):=[(28679,4)]
abbrev nR:List E:=T 117469191 50352134 Cy F
abbrev qC (k:ℕ) (s:J):Bool:=!O 117469191 50352134 67117057 0x3ffff 32 k s.ls s.pz s.ws
abbrev sR:List J:=((a4 117469191 [] nR).filter (U 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Cz:List (ℕ×ℕ):=[(143395,4)]
abbrev nS:List E:=T 159783 151558 Cz F
abbrev qD (k:ℕ) (s:J):Bool:=!O 159783 151558 8225 0x7fff 32 k s.ls s.pz s.ws
abbrev sS:List J:=((a4 159783 [] nS).filter (U 0x7fff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Da:List (ℕ×ℕ):=[(318846144,7),(323749056,7),(323825664,6),(289739840,5),(306783360,5)]
abbrev nT:List E:=T 323826880 55120896 Da (B 3071)
abbrev qE (k:ℕ) (s:J):Bool:=!O 323826880 55120896 268705984 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev sT:List J:=((a4 323826880 [] nT).filter (U 0x7ffffffff 545392672 596519009 8)).map (fun l=>⟨0,Nat.sub 596519009 (N l),l⟩)
abbrev Db:List (ℕ×ℕ):=[(352322901,6)]
abbrev nU:List E:=T 22900901205 16778260 Db (B 3071)
abbrev qF (k:ℕ) (s:J):Bool:=!O 22900901205 16778260 22884122945 0xffffffff 32 k s.ls s.pz s.ws
abbrev sU:List J:=((a4 22900901205 [] nU).filter (U 0xffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Dc:List (ℕ×ℕ):=[(63250108032,7),(771754926,7),(905973174,7)]
abbrev nV:List E:=T 67612184510 8623490590 Dc (B 2045)
abbrev qG (k:ℕ) (s:J):Bool:=!O 67612184510 8623490590 58988693920 0xffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev sV:List J:=((a4 67612184510 [] nV).filter (U 0xffffffffffffffffffffffff 133152 141474 9)).map (fun l=>⟨0,Nat.sub 141474 (N l),l⟩)
abbrev Dd:List (ℕ×ℕ):=[(32715573120,7),(234939264,6),(369190272,6)]
abbrev nW:List E:=T 32715696000 8623605248 Dd (B 3837)
abbrev qH (k:ℕ) (s:J):Bool:=!O 32715696000 8623605248 24092090752 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev sW:List J:=((a4 32715696000 [] nW).filter (U 0x7fffffffffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (N l),l⟩)
abbrev De:List (ℕ×ℕ):=[(67612184510,10),(63250345600,9),(906194358,9),(771943342,9)]
abbrev Cj:List E:=T 67612438462 8623736350 De (B 2045)
abbrev i4 (k:ℕ) (s:J):Bool:=!O 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Dt:List J:=((a4 67612438462 [] Cj).filter (U 0xfffffffffffffffffffffffffffffffffffffff 8521760 9054369 11)).map (fun l=>⟨0,Nat.sub 9054369 (N l),l⟩)
abbrev B3:List J:=[255].map (fun m=>let l:=j6 Cj m;⟨0,Nat.sub 9054369 (N l),l⟩)
abbrev k0:List J:=B3.flatMap (g9 67612438462 0xfffffffffffffffffffffffffffffffffffffff 8521760 10)
abbrev Df:List (ℕ×ℕ):=[(67612438462,12)]
abbrev nX:List E:=T 67628691390 8630552094 Df (B 2045)
abbrev qI (k:ℕ) (s:J):Bool:=!O 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev sX:List J:=((a4 67628691390 [] nX).filter (U 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Dg:List (ℕ×ℕ):=[(184550091,7),(218104653,6),(234881934,6)]
abbrev nY:List E:=T 251659215 50332174 Dg (B 3581)
abbrev qJ (k:ℕ) (s:J):Bool:=!O 251659215 50332174 201327041 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev sY:List J:=((a4 251659215 [] nY).filter (U 0xfffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (N l),l⟩)
abbrev Dh:List (ℕ×ℕ):=[(10905190410,4)]
abbrev nZ:List E:=T 50163875886 8623489038 Dh (B 1791)
abbrev qK (k:ℕ) (s:J):Bool:=!O 50163875886 8623489038 41540386848 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev sZ:List J:=((a4 50163875886 [] nZ).filter (U 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev Di:List (ℕ×ℕ):=[(54526156850,7),(54539264000,7),(40812306470,7)]
abbrev oA:List E:=T 58902405174 38486038 Di (B 2015)
abbrev qL (k:ℕ) (s:J):Bool:=!O 58902405174 38486038 58863919136 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev tA:List J:=((a4 58902405174 [] oA).filter (U 0x7ffffffffffffffffffffffff 133152 141474 9)).map (fun l=>⟨0,Nat.sub 141474 (N l),l⟩)
abbrev Dj:List (ℕ×ℕ):=[(798723,4)]
abbrev oB:List E:=T 2928651 2658314 Dj F
abbrev qM (k:ℕ) (s:J):Bool:=!O 2928651 2658314 270337 0x3ffff 32 k s.ls s.pz s.ws
abbrev tB:List J:=((a4 2928651 [] oB).filter (U 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Dk:List (ℕ×ℕ):=[(1863687,6),(2928651,5)]
abbrev oC:List E:=T 3993615 2674702 Dk F
abbrev qN (k:ℕ) (s:J):Bool:=!O 3993615 2674702 1318913 0xffffffff 2080 k s.ls s.pz s.ws
abbrev tC:List J:=((a4 3993615 [] oC).filter (U 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (N l),l⟩)
abbrev Dl:List (ℕ×ℕ):=[(6123543,7),(7518056455,7),(23628177408,5),(20401172499,5)]
abbrev oD:List E:=T 24702185495 4804630 Dl F
abbrev qO (k:ℕ) (s:J):Bool:=!O 24702185495 4804630 24697380865 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev tD:List J:=((a4 24702185495 [] oD).filter (U 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨0,Nat.sub 9054240 (N l),l⟩)
abbrev Dm:List (ℕ×ℕ):=[(29127,5)]
abbrev oE:List E:=T 62415 53774 Dm F
abbrev qP (k:ℕ) (s:J):Bool:=!O 62415 53774 8641 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev tE:List J:=((a4 62415 [] oE).filter (U 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Dn:List (ℕ×ℕ):=[(3993615,7),(1864135,7),(62415,6)]
abbrev oF:List E:=T 3994575 2675214 Dn F
abbrev qQ (k:ℕ) (s:J):Bool:=!O 3994575 2675214 1319361 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev tF:List J:=((a4 3994575 [] oF).filter (U 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨0,Nat.sub 137248 (N l),l⟩)
abbrev Do:List (ℕ×ℕ):=[(57996435510,8),(49404370990,8)]
abbrev oG:List E:=T 66588500030 8596996126 Do F
abbrev qR (k:ℕ) (s:J):Bool:=!O 66588500030 8596996126 57991503904 0xffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev tG:List J:=((a4 66588500030 [] oG).filter (U 0xffffffffffffffffffffffff 2080 2080 8)).map (fun l=>⟨0,Nat.sub 2080 (N l),l⟩)
abbrev Dp:List (ℕ×ℕ):=[]
abbrev oH:List E:=T 47256354816 8592211968 Dp (B 1535)
abbrev qS (k:ℕ) (s:J):Bool:=!O 47256354816 8592211968 38664142848 0xfffff 0 k s.ls s.pz s.ws
abbrev tH:List J:=((a4 47256354816 [] oH).filter (U 0xfffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev Dq:List (ℕ×ℕ):=[]
abbrev oI:List E:=T 7518027783 524294 Dq (B 4039)
abbrev qT (k:ℕ) (s:J):Bool:=!O 7518027783 524294 7517503489 0x3ffff 0 k s.ls s.pz s.ws
abbrev tI:List J:=((a4 7518027783 [] oI).filter (U 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(715825152,6),(704815146,6),(637689894,6),(238608384,6)]
abbrev aE:List E:=T 783999022 36356110 Y8 F
abbrev dO (k:ℕ) (s:J):Bool:=!O 783999022 36356110 747642912 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev hC:List J:=((a4 783999022 [] aE).filter (U 0x7fffffffffffffff 8521760 8788065 7)).map (fun l=>⟨0,Nat.sub 8788065 (N l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(920346678,8),(54539264000,7),(40812306470,7)]
abbrev aF:List E:=T 58902405174 38486038 Y9 F
abbrev dP (k:ℕ) (s:J):Bool:=!O 58902405174 38486038 58863919136 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev hE:List J:=((a4 58902405174 [] aF).filter (U 0x7ffffffffffffffffffffffff 133152 137312 8)).map (fun l=>⟨0,Nat.sub 137312 (N l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(63265308672,7),(63250104378,7)]
abbrev aG:List E:=T 67628433470 8630304798 Z0 (B 2047)
abbrev dQ (k:ℕ) (s:J):Bool:=!O 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev hG:List J:=((a4 67628433470 [] aG).filter (U 0x7ffffffffffffffffffffffff 2080 2145 8)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev P9:List (ℕ×ℕ):=[(50164064302,10)]
abbrev Ko:List E:=T 67628687422 8630550558 P9 (B 2046)
abbrev Lv (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oc:List J:=((a4 67628687422 [] Ko).filter (fun l=>d3 67628687422 [] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Q0:List (ℕ×ℕ):=[(63265546240,10)]
abbrev Kp:List E:=T 67628687422 8630550558 Q0 (B 2039)
abbrev Lw (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Od:List J:=((a4 67628687422 [63] Kp).filter (fun l=>d3 67628687422 [63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Q1:List (ℕ×ℕ):=[(50164064302,9)]
abbrev Kq:List E:=T 67628687422 8630550558 Q1 (B 1919)
abbrev Lx (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oe:List J:=((a4 67628687422 [16515072,63] Kq).filter (fun l=>d3 67628687422 [16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Q2:List (ℕ×ℕ):=[(45812981760,9)]
abbrev Kr:List E:=T 67628687422 8630550558 Q2 (B 2043)
abbrev Ly (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Of:List J:=((a4 67628687422 [2181570690,16515072,63] Kr).filter (fun l=>d3 67628687422 [2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Q3:List (ℕ×ℕ):=[(50163875886,8)]
abbrev Ks:List E:=T 67628687422 8630550558 Q3 (B 1759)
abbrev Lz (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Og:List J:=((a4 67628687422 [258048,2181570690,16515072,63] Ks).filter (fun l=>d3 67628687422 [258048,2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev Q4:List (ℕ×ℕ):=[(63250341946,9),(63265546240,9),(67628433470,10),(50164064302,9),(58902405174,10),(66588500030,9)]
abbrev P8:List E:=T 67628687422 8630550558 Q4 (B 2015)
abbrev x2 (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev T0:List J:=((a4 67628687422 [4363141380,258048,2181570690,16515072,63] P8).filter (fun l=>d3 67628687422 [4363141380,258048,2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 34905131040 37069920418 11 l)).map (fun l=>⟨0,Nat.sub 37069920418 (N l),l⟩)
abbrev z9:List J:=[255].map (fun m=>let l:=j6 P8 m;⟨0,Nat.sub 37069920418 (N l),l⟩)
abbrev C8:List J:=z9.flatMap (g9 67628687422 0xfffffffffffffffffffffffffffffffffffffff 34905131040 10)
abbrev Q5:List (ℕ×ℕ):=[(63265546240,10)]
abbrev Kt:List E:=T 67628687422 8630550558 Q5 (B 2031)
abbrev Ma (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oh:List J:=((a4 67628687422 [67645734912,258048,2181570690,16515072,63] Kt).filter (fun l=>d3 67628687422 [67645734912,258048,2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Q6:List (ℕ×ℕ):=[(47256354816,8)]
abbrev Ku:List E:=T 67628687422 8630550558 Q6 (B 1535)
abbrev Mb (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oi:List J:=((a4 67628687422 [1056964608,67645734912,258048,2181570690,16515072,63] Ku).filter (fun l=>d3 67628687422 [1056964608,67645734912,258048,2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev Q7:List (ℕ×ℕ):=[(50163875886,8)]
abbrev Kv:List E:=T 67628687422 8630550558 Q7 (B 1791)
abbrev Mc (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oj:List J:=((a4 67628687422 [8726282760,1056964608,67645734912,258048,2181570690,16515072,63] Kv).filter (fun l=>d3 67628687422 [8726282760,1056964608,67645734912,258048,2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev O7:List (ℕ×ℕ):=[(54525952050,8)]
abbrev Ih:List E:=T 67628687422 8630550558 O7 (B 1023)
abbrev In (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jg:List J:=((a4 67628687422 [4363141380,8726282760,1056964608,67645734912,258048,2181570690,16515072,63] Ih).filter (fun l=>d3 67628687422 [4363141380,8726282760,1056964608,67645734912,258048,2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev O8:List (ℕ×ℕ):=[(50164064302,9),(63250341946,9),(63265546240,9),(58902405174,9),(67628433470,9)]
abbrev O4:List E:=T 67628687422 8630550558 O8 (B 2047)
abbrev l7 (k:ℕ) (s:J):Bool:=!O 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev P5:List J:=((a4 67628687422 [17452565520,4363141380,8726282760,1056964608,67645734912,258048,2181570690,16515072,63] O4).filter (fun l=>d3 67628687422 [17452565520,4363141380,8726282760,1056964608,67645734912,258048,2181570690,16515072,63] l&&U 0xfffffffffffffffffffffffffffffffffffffff 545392672 579479714 11 l)).map (fun l=>⟨0,Nat.sub 579479714 (N l),l⟩)
abbrev z5:List J:=[511].map (fun m=>let l:=j6 O4 m;⟨0,Nat.sub 579479714 (N l),l⟩)
abbrev o6:List J:=z5.flatMap (g9 67628687422 0xfffffffffffffffffffffffffffffffffffffff 545392672 10)
abbrev Z1:List (ℕ×ℕ):=[(11998593024,6),(11995754496,6),(10905231360,4),(9817030656,4)]
abbrev aH:List E:=T 11998638080 8642924544 Z1 (B 3039)
abbrev dR (k:ℕ) (s:J):Bool:=!O 11998638080 8642924544 3355713536 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev hH:List J:=((a4 11998638080 [] aH).filter (U 0x7ffffffff 8521760 9320545 7)).map (fun l=>⟨0,Nat.sub 9320545 (N l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(117469191,6),(117469632,5),(117440967,5),(29127,5)]
abbrev aI:List E:=T 117469639 50352134 Z2 F
abbrev dS (k:ℕ) (s:J):Bool:=!O 117469639 50352134 67117505 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev hI:List J:=((a4 117469639 [] aI).filter (U 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨0,Nat.sub 8788064 (N l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(184595147,8),(117469639,7),(62415,6),(234939264,6),(184550091,6),(184595136,6),(218104653,6)]
abbrev Y5:List E:=T 251720655 50385422 Z3 (B 4093)
abbrev j0 (k:ℕ) (s:J):Bool:=!O 251720655 50385422 201335233 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Bg:List J:=((a4 251720655 [] Y5).filter (U 0x7fffffffffffffff 2233928386592 2443359172769 9)).map (fun l=>⟨0,Nat.sub 2443359172769 (N l),l⟩)
abbrev j9:List J:=[119,111,95,63,127].map (fun m=>let l:=j6 Y5 m;⟨0,Nat.sub 2443359172769 (N l),l⟩)
abbrev C9:List J:=(j9.drop 4).flatMap (g9 251720655 0x7fffffffffffffff 2233928386592 8)
abbrev Z4:List (ℕ×ℕ):=[(251720655,10)]
abbrev aJ:List E:=T 255652815 53006862 Z4 (B 4093)
abbrev dT (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev hJ:List J:=((a4 255652815 [] aJ).filter (U 0x7ffffffffffffffffffffffff 32 32 10)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(392000983,11)]
abbrev aK:List E:=T 25088062935 55137302 Z5 (B 4093)
abbrev dU (k:ℕ) (s:J):Bool:=!O 25088062935 55137302 25032925633 0x7fffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev hO:List J:=((a4 25088062935 [] aK).filter (U 0x7fffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(221511693,6)]
abbrev aL:List E:=T 255590415 52953102 Z6 F
abbrev dV (k:ℕ) (s:J):Bool:=!O 255590415 52953102 202637313 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev hQ:List J:=((a4 255590415 [] aL).filter (U 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(187478016,6),(323825664,6),(426086400,5),(436314112,4)]
abbrev aM:List E:=T 460173312 57249792 Z7 (B 4091)
abbrev dW (k:ℕ) (s:J):Bool:=!O 460173312 57249792 402923520 0xffffffff 8521760 k s.ls s.pz s.ws
abbrev hU:List J:=((a4 460173312 [] aM).filter (U 0xffffffff 8521760 9050144 6)).map (fun l=>⟨0,Nat.sub 9050144 (N l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(234939278,7),(251719695,7),(184594443,6),(45771,6),(117469191,6),(218104653,6),(117440967,6),(184550091,6),(29127,6)]
abbrev Y6:List E:=T 251720655 50385422 Z8 (B 4094)
abbrev n1 (k:ℕ) (s:J):Bool:=!O 251720655 50385422 201335233 0x7fffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev Bh:List J:=((a4 251720655 [] Y6).filter (U 0x7fffffffffffffff 9150170671482912 10007999171934370 9)).map (fun l=>⟨0,Nat.sub 10007999171934370 (N l),l⟩)
abbrev n2:List J:=[119,111,95,63,127].map (fun m=>let l:=j6 Y6 m;⟨0,Nat.sub 10007999171934370 (N l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(385971671,10),(251720655,10)]
abbrev aN:List E:=T 33806219231 8640386590 Z9 (B 4094)
abbrev dX (k:ℕ) (s:J):Bool:=!O 33806219231 8640386590 25165832641 0xfffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev hV:List J:=((a4 33806219231 [] aN).filter (U 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 11)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(33806219231,12)]
abbrev aO:List E:=T 33814345695 8647202334 Aa (B 4094)
abbrev dY (k:ℕ) (s:J):Bool:=!O 33814345695 8647202334 25167143361 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev hW:List J:=((a4 33814345695 [] aO).filter (U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(234939264,6),(704815146,6),(637689894,6),(704817792,6)]
abbrev aP:List E:=T 771943342 33735182 Ab F
abbrev dZ (k:ℕ) (s:J):Bool:=!O 771943342 33735182 738208160 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev hX:List J:=((a4 771943342 [] aP).filter (U 0xffffffffffffffff 8521760 8788065 7)).map (fun l=>⟨0,Nat.sub 8788065 (N l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(5857280,4)]
abbrev aQ:List E:=T 23628177408 4800512 Ac (B 3711)
abbrev eA (k:ℕ) (s:J):Bool:=!O 23628177408 4800512 23623376896 0xfffff 32 k s.ls s.pz s.ws
abbrev hY:List J:=((a4 23628177408 [] aQ).filter (U 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(184595136,6),(187433664,6)]
abbrev aR:List E:=T 187478720 52990464 Ad (B 3965)
abbrev eB (k:ℕ) (s:J):Bool:=!O 187478720 52990464 134488256 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev hZ:List J:=((a4 187478720 [] aR).filter (U 0x7ffffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(3727360,4)]
abbrev aS:List E:=T 3727374 2670606 Ae (B 3839)
abbrev eC (k:ℕ) (s:J):Bool:=!O 3727374 2670606 1056768 0x3fff 32 k s.ls s.pz s.ws
abbrev iA:List J:=((a4 3727374 [] aS).filter (U 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(119304199,8),(255651840,8),(238608384,6),(119304192,6),(221511693,6),(3727374,6),(1863687,6)]
abbrev aT:List E:=T 255651855 53006350 Af (B 3831)
abbrev eD (k:ℕ) (s:J):Bool:=!O 255651855 53006350 202645505 0xfffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev iB:List J:=((a4 255651855 [] aT).filter (U 0xfffffffffffffff 2233928386592 2443359172705 9)).map (fun l=>⟨0,Nat.sub 2443359172705 (N l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(28679,4)]
abbrev aU:List E:=T 1864135 544774 Ag (B 3965)
abbrev eE (k:ℕ) (s:J):Bool:=!O 1864135 544774 1319361 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev iC:List J:=((a4 1864135 [] aU).filter (U 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(302064768,4)]
abbrev aV:List E:=T 369190272 33637376 Ah (B 3965)
abbrev eF (k:ℕ) (s:J):Bool:=!O 369190272 33637376 335552896 0xfffff 32 k s.ls s.pz s.ws
abbrev iD:List J:=((a4 369190272 [] aV).filter (U 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(369190272,7)]
abbrev aW:List E:=T 374957440 38355968 Ai (B 3965)
abbrev eG (k:ℕ) (s:J):Bool:=!O 374957440 38355968 336601472 0xfffffffff 32 k s.ls s.pz s.ws
abbrev iE:List J:=((a4 374957440 [] aW).filter (U 0xfffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(117440519,4)]
abbrev aX:List E:=T 117440967 50331654 Aj (B 4030)
abbrev eH (k:ℕ) (s:J):Bool:=!O 117440967 50331654 67109313 0xfffff 32 k s.ls s.pz s.ws
abbrev iF:List J:=((a4 117440967 [] aX).filter (U 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(117440967,6)]
abbrev aY:List E:=T 119275975 50855942 Ak (B 4030)
abbrev eI (k:ℕ) (s:J):Bool:=!O 119275975 50855942 68420033 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev iG:List J:=((a4 119275975 [] aY).filter (U 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(255591360,8),(251659215,8),(119275975,7),(221511693,7)]
abbrev aZ:List E:=T 255591375 52953614 Al (B 3823)
abbrev eJ (k:ℕ) (s:J):Bool:=!O 255591375 52953614 202637761 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev iH:List J:=((a4 255591375 [] aZ).filter (U 0xffffffffffffffff 8521760 9054305 9)).map (fun l=>⟨0,Nat.sub 9054305 (N l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(9814671369,4)]
abbrev bA:List E:=T 27262976025 8606711832 Am (B 2559)
abbrev eK (k:ℕ) (s:J):Bool:=!O 27262976025 8606711832 18656264193 0xfffff 32 k s.ls s.pz s.ws
abbrev iI:List J:=((a4 27262976025 [] bA).filter (U 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev An:List (ℕ×ℕ):=[(218157901,7),(117469639,7),(234939278,7),(184594443,6),(62415,6),(117469191,6),(218104653,6),(184595136,6),(184550091,6),(234939264,6),(218157069,5)]
abbrev bB:List E:=T 251720655 50385422 An F
abbrev eL (k:ℕ) (s:J):Bool:=!O 251720655 50385422 201335233 0x7fffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev iJ:List J:=((a4 251720655 [] bB).filter (U 0x7fffffffffffffff 37479099070394009632 40974464266900478049 8)).map (fun l=>⟨0,Nat.sub 40974464266900478049 (N l),l⟩)
abbrev Q8:List (ℕ×ℕ):=[(255591375,8)]
abbrev Kw:List E:=T 255652815 53006862 Q8 (B 3711)
abbrev Md (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ok:List J:=((a4 255652815 [] Kw).filter (fun l=>d3 255652815 [] l&&U 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Q9:List (ℕ×ℕ):=[(255651840,9)]
abbrev Kx:List E:=T 255652815 53006862 Q9 (B 3835)
abbrev Me (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ol:List J:=((a4 255652815 [2181570690] Kx).filter (fun l=>d3 255652815 [2181570690] l&&U 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev R0:List (ℕ×ℕ):=[(251720655,10)]
abbrev Ky:List E:=T 255652815 53006862 R0 (B 3837)
abbrev Mf (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Om:List J:=((a4 255652815 [258048,2181570690] Ky).filter (fun l=>d3 255652815 [258048,2181570690] l&&U 0x7ffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(251720655,10)]
abbrev Kz:List E:=T 255652815 53006862 R1 (B 3838)
abbrev Mg (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev On:List J:=((a4 255652815 [4032,258048,2181570690] Kz).filter (fun l=>d3 255652815 [4032,258048,2181570690] l&&U 0x7ffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(117440967,8)]
abbrev La:List E:=T 255652815 53006862 R2 (B 3775)
abbrev Mh (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oo:List J:=((a4 255652815 [63,4032,258048,2181570690] La).filter (fun l=>d3 255652815 [63,4032,258048,2181570690] l&&U 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(255651855,10)]
abbrev Lb:List E:=T 255652815 53006862 R3 (B 3831)
abbrev Mi (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Op:List J:=((a4 255652815 [1090785345,63,4032,258048,2181570690] Lb).filter (fun l=>d3 255652815 [1090785345,63,4032,258048,2181570690] l&&U 0x7ffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(255591375,10)]
abbrev Lc:List E:=T 255652815 53006862 R4 (B 3823)
abbrev Mj (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oq:List J:=((a4 255652815 [16515072,1090785345,63,4032,258048,2181570690] Lc).filter (fun l=>d3 255652815 [16515072,1090785345,63,4032,258048,2181570690] l&&U 0x7ffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(234939264,8)]
abbrev Ld:List E:=T 255652815 53006862 R5 (B 3327)
abbrev Mk (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Os:List J:=((a4 255652815 [1056964608,16515072,1090785345,63,4032,258048,2181570690] Ld).filter (fun l=>d3 255652815 [1056964608,16515072,1090785345,63,4032,258048,2181570690] l&&U 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(255651840,8),(251720655,9),(234939264,6),(1863687,6),(218104653,6),(238608384,6),(119304192,6),(221564941,7),(3727374,6)]
abbrev Le:List E:=T 255652815 53006862 R6 (B 3839)
abbrev Ml (k:ℕ) (s:J):Bool:=!O 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev Ot:List J:=((a4 255652815 [8726282760,1056964608,16515072,1090785345,63,4032,258048,2181570690] Le).filter (fun l=>d3 255652815 [8726282760,1056964608,16515072,1090785345,63,4032,258048,2181570690] l&&U 0x7ffffffffffffffffffffffff 9150170671482912 10289543958906978 10 l)).map (fun l=>⟨0,Nat.sub 10289543958906978 (N l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(255652815,11)]
abbrev bC:List E:=T 1073741823 57398814 Ao (B 3839)
abbrev eM (k:ℕ) (s:J):Bool:=!O 1073741823 57398814 1016343009 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev iK:List J:=((a4 1073741823 [] bC).filter (U 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 12)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(170394240,4)]
abbrev bD:List E:=T 443025024 40371712 Ap (B 3967)
abbrev eN (k:ℕ) (s:J):Bool:=!O 443025024 40371712 402653312 0x3ffff 32 k s.ls s.pz s.ws
abbrev iL:List J:=((a4 443025024 [] bD).filter (U 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(28353496704,7),(28360310784,6),(443025024,6)]
abbrev bE:List E:=T 28360312448 8630306304 Aq (B 3967)
abbrev eO (k:ℕ) (s:J):Bool:=!O 28360312448 8630306304 19730006144 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev iM:List J:=((a4 28360312448 [] bE).filter (U 0x7ffffffff 133152 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (N l),l⟩)
abbrev Ar:List (ℕ×ℕ):=[(28360417280,8),(20724920320,7),(28353601536,7),(11998593024,6),(323825664,6),(11995754496,6),(187478016,6),(443129856,6)]
abbrev Y7:List E:=T 29451202560 8647184384 Ar (B 3967)
abbrev A4 (k:ℕ) (s:J):Bool:=!O 29451202560 8647184384 20804018176 0x7fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Bi:List J:=((a4 29451202560 [] Y7).filter (U 0x7fffffffffffffff 142971416741920 156374987057313 9)).map (fun l=>⟨0,Nat.sub 156374987057313 (N l),l⟩)
abbrev A5:List J:=[126,125,123,119,127].map (fun m=>let l:=j6 Y7 m;⟨0,Nat.sub 156374987057313 (N l),l⟩)
abbrev As:List (ℕ×ℕ):=[(374956032,7),(119304192,7),(323825664,6)]
abbrev bF:List E:=T 391999488 55136256 As (B 3967)
abbrev eP (k:ℕ) (s:J):Bool:=!O 391999488 55136256 336863232 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev iN:List J:=((a4 391999488 [] bF).filter (U 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (N l),l⟩)
abbrev At:List (ℕ×ℕ):=[(369190272,7)]
abbrev bG:List E:=T 23991510400 33637376 At (B 3965)
abbrev eQ (k:ℕ) (s:J):Bool:=!O 23991510400 33637376 23957873024 0xffffffff 32 k s.ls s.pz s.ws
abbrev iO:List J:=((a4 23991510400 [] bG).filter (U 0xffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Au:List (ℕ×ℕ):=[(31632654336,8),(357826581,7),(27262976025,7)]
abbrev bH:List E:=T 31632654365 8613003292 Au (B 3055)
abbrev eR (k:ℕ) (s:J):Bool:=!O 31632654365 8613003292 23019651073 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev iP:List J:=((a4 31632654365 [] bH).filter (U 0x7fffffffffffffff 133152 141473 9)).map (fun l=>⟨0,Nat.sub 141473 (N l),l⟩)
abbrev Av:List (ℕ×ℕ):=[(255590415,7),(238608398,7),(221564941,7),(3993615,7),(187478016,6),(184594443,6),(238608384,6),(119304192,6),(1863687,6),(117469191,6)]
abbrev bI:List E:=T 255651855 53006350 Av F
abbrev eS (k:ℕ) (s:J):Bool:=!O 255651855 53006350 202645505 0xfffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev iQ:List J:=((a4 255651855 [] bI).filter (U 0xfffffffffffffff 585610922974906400 622211605660571745 8)).map (fun l=>⟨0,Nat.sub 622211605660571745 (N l),l⟩)
abbrev Aw:List (ℕ×ℕ):=[(704645802,5)]
abbrev bJ:List E:=T 771754926 33554958 Aw F
abbrev eT (k:ℕ) (s:J):Bool:=!O 771754926 33554958 738199968 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev iR:List J:=((a4 771754926 [] bJ).filter (U 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Ax:List (ℕ×ℕ):=[(255590415,7),(16361717760,7),(11998593024,6),(221511693,6),(7635468295,6),(187432971,5),(15270936576,5)]
abbrev bK:List E:=T 16361717775 8642887694 Ax (B 4087)
abbrev eU (k:ℕ) (s:J):Bool:=!O 16361717775 8642887694 7718830081 0xffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev iS:List J:=((a4 16361717775 [] bK).filter (U 0xffffffffffffffff 2233928386592 2443342129249 8)).map (fun l=>⟨0,Nat.sub 2443342129249 (N l),l⟩)
abbrev Ay:List (ℕ×ℕ):=[(27262977600,6),(352322901,6),(14176747533,6)]
abbrev bL:List E:=T 31625054045 8606713372 Ay F
abbrev eV (k:ℕ) (s:J):Bool:=!O 31625054045 8606713372 23018340673 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev iT:List J:=((a4 31625054045 [] bL).filter (U 0x7fffffffffffffff 133152 137313 7)).map (fun l=>⟨0,Nat.sub 137313 (N l),l⟩)
abbrev Az:List (ℕ×ℕ):=[(31632654365,8),(357912576,6)]
abbrev bM:List E:=T 31632773149 8613122076 Az (B 3071)
abbrev eW (k:ℕ) (s:J):Bool:=!O 31632773149 8613122076 23019651073 0x7ffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev iU:List J:=((a4 31632773149 [] bM).filter (U 0x7ffffffffffffffffffffffff 2080 2208 8)).map (fun l=>⟨0,Nat.sub 2208 (N l),l⟩)
abbrev Ba:List (ℕ×ℕ):=[(218104653,6)]
abbrev bN:List E:=T 754977645 16777740 Ba F
abbrev eX (k:ℕ) (s:J):Bool:=!O 754977645 16777740 738199905 0xffffffff 32 k s.ls s.pz s.ws
abbrev iV:List J:=((a4 754977645 [] bN).filter (U 0xffffffff 32 31 5)).map (fun l=>⟨0,Nat.sub 31 (N l),l⟩)
abbrev Bb:List (ℕ×ℕ):=[(28353496730,7),(838864050,5),(63250108032,6),(45801799722,5)]
abbrev bO:List E:=T 63250108090 8623490586 Bb F
abbrev eY (k:ℕ) (s:J):Bool:=!O 63250108090 8623490586 54626617504 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev iW:List J:=((a4 63250108090 [] bO).filter (U 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨0,Nat.sub 9050272 (N l),l⟩)
abbrev Bc:List (ℕ×ℕ):=[(391999511,9),(24702185495,8),(25087967255,8),(7633661959,7),(20719939603,7),(20724920320,7),(23997276160,7),(7518056455,7),(22906404885,6)]
abbrev bP:List E:=T 25088061463 55136278 Bc F
abbrev eZ (k:ℕ) (s:J):Bool:=!O 25088061463 55136278 25032925185 0xfffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev iX:List J:=((a4 25088061463 [] bP).filter (U 0xfffffffffffffffffffffffff 9150170671482912 10003531315157088 9)).map (fun l=>⟨0,Nat.sub 10003531315157088 (N l),l⟩)
abbrev Bd:List (ℕ×ℕ):=[(28353601562,7),(15267323918,7),(238608384,6),(374956032,6)]
abbrev bQ:List E:=T 32723558430 8630419486 Bd F
abbrev fA (k:ℕ) (s:J):Bool:=!O 32723558430 8630419486 24093138944 0xffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev iY:List J:=((a4 32723558430 [] bQ).filter (U 0xffffffffffffffffffffffff 8521760 9054305 8)).map (fun l=>⟨0,Nat.sub 9054305 (N l),l⟩)
abbrev Be:List (ℕ×ℕ):=[(27263078425,7),(14176800781,7),(27269529600,6),(221511693,6)]
abbrev bR:List E:=T 31632773149 8613122076 Be F
abbrev fB (k:ℕ) (s:J):Bool:=!O 31632773149 8613122076 23019651073 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev iZ:List J:=((a4 31632773149 [] bR).filter (U 0x7ffffffffffffffffffffffff 8521760 9054305 8)).map (fun l=>⟨0,Nat.sub 9054305 (N l),l⟩)
abbrev Bf:List (ℕ×ℕ):=[(14176747533,6),(27262976025,6),(11995709451,6),(221511693,6),(27269529600,6),(11998593024,6)]
abbrev bS:List E:=T 33814216735 8647082014 Bf F
abbrev fC (k:ℕ) (s:J):Bool:=!O 33814216735 8647082014 25167134721 0xfffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev jA:List J:=((a4 33814216735 [] bS).filter (U 0xfffffffffffffffffffffffff 34905131040 37086701730 8)).map (fun l=>⟨0,Nat.sub 37086701730 (N l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(29444124699,10),(255651840,9)]
abbrev Lf:List E:=T 33814343711 8647200798 R7 (B 3967)
abbrev Mm (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Ou:List J:=((a4 33814343711 [] Lf).filter (fun l=>d3 33814343711 [] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 2080 2209 11 l)).map (fun l=>⟨0,Nat.sub 2209 (N l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(29451202560,10),(16357847055,10)]
abbrev Lg:List E:=T 33814343711 8647200798 R8 (B 4031)
abbrev Mn (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Ov:List J:=((a4 33814343711 [2181570690] Lg).filter (fun l=>d3 33814343711 [2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 2080 2145 11 l)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(29444124699,10),(16357847055,10)]
abbrev Lh:List E:=T 33814343711 8647200798 R9 (B 4063)
abbrev Mo (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Ow:List J:=((a4 33814343711 [1090785345,2181570690] Lh).filter (fun l=>d3 33814343711 [1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 2080 2145 11 l)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(29444124699,10),(16357847055,10)]
abbrev Li:List E:=T 33814343711 8647200798 S0 (B 4094)
abbrev Mp (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Ox:List J:=((a4 33814343711 [67645734912,1090785345,2181570690] Li).filter (fun l=>d3 33814343711 [67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 2080 2145 11 l)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(11998638080,9)]
abbrev Lj:List E:=T 33814343711 8647200798 S1 (B 3583)
abbrev Mq (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oy:List J:=((a4 33814343711 [63,67645734912,1090785345,2181570690] Lj).filter (fun l=>d3 33814343711 [63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(255651840,9),(29444124699,10)]
abbrev Lk:List E:=T 33814343711 8647200798 S2 (B 4091)
abbrev Mr (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Oz:List J:=((a4 33814343711 [8726282760,63,67645734912,1090785345,2181570690] Lk).filter (fun l=>d3 33814343711 [8726282760,63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 2080 2146 11 l)).map (fun l=>⟨0,Nat.sub 2146 (N l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(31632654365,10)]
abbrev Ll:List E:=T 33814343711 8647200798 S3 (B 3055)
abbrev Ms (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Pa:List J:=((a4 33814343711 [258048,8726282760,63,67645734912,1090785345,2181570690] Ll).filter (fun l=>d3 33814343711 [258048,8726282760,63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(221511693,7),(357826581,7),(11995754507,9),(15267323904,7),(27269529600,7)]
abbrev Lm:List E:=T 33814343711 8647200798 S4 (B 4079)
abbrev Mt (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Pb:List J:=((a4 33814343711 [17452565520,258048,8726282760,63,67645734912,1090785345,2181570690] Lm).filter (fun l=>d3 33814343711 [17452565520,258048,8726282760,63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 545392672 613558564 11 l)).map (fun l=>⟨0,Nat.sub 613558564 (N l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(16361779215,11)]
abbrev Ln:List E:=T 33814343711 8647200798 S5 (B 3839)
abbrev Mu (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Pc:List J:=((a4 33814343711 [1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] Ln).filter (fun l=>d3 33814343711 [1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev O9:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Ii:List E:=T 33814343711 8647200798 O9 (B 4087)
abbrev Io (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jh:List J:=((a4 33814343711 [4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] Ii).filter (fun l=>d3 33814343711 [4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev P0:List (ℕ×ℕ):=[(29451202560,9),(29444124699,9),(391999511,9),(32723558400,9),(31632773149,9),(25088061463,10)]
abbrev O5:List E:=T 33814343711 8647200798 P0 (B 3071)
abbrev x0 (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev P6:List J:=((a4 33814343711 [16515072,4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] O5).filter (fun l=>d3 33814343711 [16515072,4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 36012959906 11 l)).map (fun l=>⟨0,Nat.sub 36012959906 (N l),l⟩)
abbrev z6:List J:=[511].map (fun m=>let l:=j6 O5 m;⟨0,Nat.sub 36012959906 (N l),l⟩)
abbrev C6:List J:=z6.flatMap (g9 33814343711 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 10)
abbrev P1:List (ℕ×ℕ):=[(29451202560,9),(29444124699,9),(16357847055,9),(391999511,9),(33294250015,9),(32723558430,9),(31632773149,9),(33814216735,9),(255651855,9)]
abbrev O6:List E:=T 33814343711 8647200798 P1 F
abbrev p0 (k:ℕ) (s:J):Bool:=!O 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev P7:List J:=((a4 33814343711 [17452565520,16515072,4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] O6).filter (fun l=>d3 33814343711 [17452565520,16515072,4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690] l&&U 0x3ffffffffffffffffffffffffffffffffffffff 9150170671482912 9722056338450594 11 l)).map (fun l=>⟨0,Nat.sub 9722056338450594 (N l),l⟩)
abbrev z7:List J:=[1023].map (fun m=>let l:=j6 O6 m;⟨0,Nat.sub 9722056338450594 (N l),l⟩)
abbrev w8:List J:=z7.flatMap (g9 33814343711 0x3ffffffffffffffffffffffffffffffffffffff 9150170671482912 10)
abbrev T2:List (ℕ×ℕ):=[(67628691390,13)]
abbrev Qi:List E:=T 68719476735 8647333406 T2 (B 2015)
abbrev T3:List (ℕ×ℕ):=[(771943342,10)]
abbrev Qj:List E:=T 68719476735 8647333406 T3 (B 2031)
abbrev T4:List (ℕ×ℕ):=[(63265546240,10)]
abbrev Qk:List E:=T 68719476735 8647333406 T4 (B 2039)
abbrev T5:List (ℕ×ℕ):=[(855846963,9)]
abbrev Ql:List E:=T 68719476735 8647333406 T5 (B 2043)
abbrev T6:List (ℕ×ℕ):=[(67628691390,13)]
abbrev Qm:List E:=T 68719476735 8647333406 T6 (B 2045)
abbrev T7:List (ℕ×ℕ):=[(50164064302,10)]
abbrev Qn:List E:=T 68719476735 8647333406 T7 (B 2046)
abbrev T8:List (ℕ×ℕ):=[(67628687422,12)]
abbrev Qo:List E:=T 68719476735 8647333406 T8 (B 2047)
abbrev T9:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Qp:List E:=T 68719476735 8647333406 T9 (B 3039)
abbrev U0:List (ℕ×ℕ):=[(323826880,9)]
abbrev Qq:List E:=T 68719476735 8647333406 U0 (B 3055)
abbrev U1:List (ℕ×ℕ):=[(323826880,9)]
abbrev Qr:List E:=T 68719476735 8647333406 U1 (B 3063)
abbrev U2:List (ℕ×ℕ):=[(855846963,9)]
abbrev Qs:List E:=T 68719476735 8647333406 U2 (B 3067)
abbrev U3:List (ℕ×ℕ):=[(25088062935,12)]
abbrev Qt:List E:=T 68719476735 8647333406 U3 (B 3069)
abbrev U4:List (ℕ×ℕ):=[(33814345695,13)]
abbrev Qu:List E:=T 68719476735 8647333406 U4 (B 3070)
abbrev U5:List (ℕ×ℕ):=[(318846163,9)]
abbrev Qv:List E:=T 68719476735 8647333406 U5 (B 3071)
abbrev U6:List (ℕ×ℕ):=[(11995754507,9)]
abbrev Qw:List E:=T 68719476735 8647333406 U6 (B 3551)
abbrev U7:List (ℕ×ℕ):=[(11995754507,9)]
abbrev Qx:List E:=T 68719476735 8647333406 U7 (B 3567)
abbrev U8:List (ℕ×ℕ):=[(11998638080,9)]
abbrev Qy:List E:=T 68719476735 8647333406 U8 (B 3575)
abbrev U9:List (ℕ×ℕ):=[(11998638080,9)]
abbrev Qz:List E:=T 68719476735 8647333406 U9 (B 3579)
abbrev V0:List (ℕ×ℕ):=[(251720655,10)]
abbrev Ra:List E:=T 68719476735 8647333406 V0 (B 3581)
abbrev V1:List (ℕ×ℕ):=[(33806219231,12)]
abbrev Rb:List E:=T 68719476735 8647333406 V1 (B 3582)
abbrev V2:List (ℕ×ℕ):=[(11998638080,9)]
abbrev Rc:List E:=T 68719476735 8647333406 V2 (B 3583)
abbrev V3:List (ℕ×ℕ):=[(16361779215,11)]
abbrev Rd:List E:=T 68719476735 8647333406 V3 (B 3807)
abbrev V4:List (ℕ×ℕ):=[(392000983,11)]
abbrev Re:List E:=T 68719476735 8647333406 V4 (B 3823)
abbrev V5:List (ℕ×ℕ):=[(16361779215,11)]
abbrev Rf:List E:=T 68719476735 8647333406 V5 (B 3831)
abbrev V6:List (ℕ×ℕ):=[(255651840,9)]
abbrev Rg:List E:=T 68719476735 8647333406 V6 (B 3835)
abbrev V7:List (ℕ×ℕ):=[(1073741823,13)]
abbrev Rh:List E:=T 68719476735 8647333406 V7 (B 3837)
abbrev V8:List (ℕ×ℕ):=[(33814345695,13)]
abbrev Ri:List E:=T 68719476735 8647333406 V8 (B 3838)
abbrev V9:List (ℕ×ℕ):=[(1073741823,13)]
abbrev Rj:List E:=T 68719476735 8647333406 V9 (B 3839)
abbrev W0:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Rk:List E:=T 68719476735 8647333406 W0 (B 3935)
abbrev W1:List (ℕ×ℕ):=[(391999488,9)]
abbrev Rl:List E:=T 68719476735 8647333406 W1 (B 3951)
abbrev W2:List (ℕ×ℕ):=[(119304199,9)]
abbrev Rm:List E:=T 68719476735 8647333406 W2 (B 3959)
abbrev W3:List (ℕ×ℕ):=[(391999488,9)]
abbrev Rn:List E:=T 68719476735 8647333406 W3 (B 3963)
abbrev W4:List (ℕ×ℕ):=[(25088062935,12)]
abbrev Ro:List E:=T 68719476735 8647333406 W4 (B 3965)
abbrev W5:List (ℕ×ℕ):=[(721596459,9)]
abbrev Rp:List E:=T 68719476735 8647333406 W5 (B 3966)
abbrev W6:List (ℕ×ℕ):=[(391999488,9)]
abbrev Rq:List E:=T 68719476735 8647333406 W6 (B 3967)
abbrev W7:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Rr:List E:=T 68719476735 8647333406 W7 (B 3999)
abbrev W8:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Rs:List E:=T 68719476735 8647333406 W8 (B 4015)
abbrev W9:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Rt:List E:=T 68719476735 8647333406 W9 (B 4023)
abbrev X0:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Ru:List E:=T 68719476735 8647333406 X0 (B 4027)
abbrev X1:List (ℕ×ℕ):=[(255652815,11)]
abbrev Rv:List E:=T 68719476735 8647333406 X1 (B 4029)
abbrev X2:List (ℕ×ℕ):=[(33814345695,13)]
abbrev Rw:List E:=T 68719476735 8647333406 X2 (B 4030)
abbrev X3:List (ℕ×ℕ):=[(385971671,10)]
abbrev Rx:List E:=T 68719476735 8647333406 X3 (B 4031)
abbrev X4:List (ℕ×ℕ):=[(16357847055,10)]
abbrev Ry:List E:=T 68719476735 8647333406 X4 (B 4063)
abbrev X5:List (ℕ×ℕ):=[(11995754507,9)]
abbrev Rz:List E:=T 68719476735 8647333406 X5 (B 4079)
abbrev X6:List (ℕ×ℕ):=[(29451202560,10)]
abbrev Sa:List E:=T 68719476735 8647333406 X6 (B 4087)
abbrev X7:List (ℕ×ℕ):=[(855846963,9)]
abbrev Sb:List E:=T 68719476735 8647333406 X7 (B 4091)
abbrev X8:List (ℕ×ℕ):=[(25088062935,12)]
abbrev Sc:List E:=T 68719476735 8647333406 X8 (B 4093)
abbrev X9:List (ℕ×ℕ):=[(33814345695,13)]
abbrev Sd:List E:=T 68719476735 8647333406 X9 (B 4094)
abbrev Y0:List (ℕ×ℕ):=[(33814343711,12)]
abbrev Se:List E:=T 68719476735 8647333406 Y0 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vT:X 28679 20486 8193 0xff 0 0 3 Eg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vU:X 29127 20486 8641 0xfffff 32 32 4 B8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vV:X 119275975 50855942 68420033 0x7ffffffff 32 33 6 Eh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vW:X 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 133152 141474 9 Ei=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vX:X 67628437438 8630306334 58998131104 0x3ffffffffffffffffffffffffffffffffffffff 32 32 10 Ej=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vY:X 143395 135170 8225 0x1ff 0 0 3 Ek=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oJ:X 1863687 544774 1318913 0xfffff 32 33 5 Ck=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oK:X 721423083 50332170 671090913 0x7ffffffff 2080 2144 6 Cl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oL:X 57996438966 4932630 57991506336 0x7ffffffffffffffffffffffff 133152 141474 9 Cm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM:X 218104653 16777740 201326913 0xfffff 32 33 5 Cn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oN:X 391906775 55051286 336855489 0xffffffffffffffff 545392672 596256865 8 Co=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oO:X 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523169 12 Cp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oP:X 28353496704 8623490560 19730006144 0xfffff 32 34 6 Cq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oQ:X 7635468295 50855942 7584612353 0x7ffffffff 32 34 6 Cr=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR:X 771943342 33735182 738208160 0xffffffffffffffff 8521760 9320610 9 Cs=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oS:X 20406154432 4789248 20401365184 0x7ffffffff 32 33 6 Ct=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oT:X 20719939584 50401280 20669538304 0xfffff 32 33 5 Cu=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oU:X 28360310784 8630304768 19730006016 0xfffff 32 33 5 Cv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oV:X 50164064302 8623669262 41540395040 0xffffffffffffffff 545392672 596523234 9 Cw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oW:X 323749056 55051264 268697792 0xfffff 32 34 6 Cx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oX:X 117469191 50352134 67117057 0x3ffff 32 33 5 Cy=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oY:X 159783 151558 8225 0x7fff 32 32 4 Cz=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oZ:X 323826880 55120896 268705984 0x7ffffffff 545392672 596519009 8 Da=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pA:X 22900901205 16778260 22884122945 0xffffffff 32 32 6 Db=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pB:X 67612184510 8623490590 58988693920 0xffffffffffffffffffffffff 133152 141474 9 Dc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pC:X 32715696000 8623605248 24092090752 0x7fffffffffffffff 133152 141473 8 Dd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pD:X 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 8521760 9054369 11 De=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pE:X 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 Df=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pF:X 251659215 50332174 201327041 0xfffffffff 133152 141473 8 Dg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pG:X 50163875886 8623489038 41540386848 0x7ffffffff 32 35 7 Dh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pH:X 58902405174 38486038 58863919136 0x7ffffffffffffffffffffffff 133152 141474 9 Di=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pI:X 2928651 2658314 270337 0x3ffff 32 32 4 Dj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pJ:X 3993615 2674702 1318913 0xffffffff 2080 2144 6 Dk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pK:X 24702185495 4804630 24697380865 0xffffffffffffffff 8521760 9054240 7 Dl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL:X 62415 53774 8641 0x7ffffffff 32 32 5 Dm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pM:X 3994575 2675214 1319361 0x7fffffffffffffff 133152 137248 7 Dn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pN:X 66588500030 8596996126 57991503904 0xffffffffffffffffffffffff 2080 2080 8 Do=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pO:X 47256354816 8592211968 38664142848 0xfffff 0 0 7 Dp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pP:X 7518027783 524294 7517503489 0x3ffff 0 0 7 Dq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bT:X 783999022 36356110 747642912 0x7fffffffffffffff 8521760 8788065 7 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bU:X 58902405174 38486038 58863919136 0x7ffffffffffffffffffffffff 133152 137312 8 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bV:X 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 2080 2145 8 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ue:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uf:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ug:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uh:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uj:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 34905131040 37069920418 11 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 32 35 11 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:X 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 545392672 579479714 11 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bW:X 11998638080 8642924544 3355713536 0x7ffffffff 8521760 9320545 7 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bX:X 117469639 50352134 67117505 0xfffffffff 8521760 8788064 6 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bY:X 251720655 50385422 201335233 0x7fffffffffffffff 2233928386592 2443359172769 9 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bZ:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 32 10 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cA:X 25088062935 55137302 25032925633 0x7fffffffffffffffffffffffffffffffffff 32 32 11 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cB:X 255590415 52953102 202637313 0x7ffffffff 32 32 6 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cC:X 460173312 57249792 402923520 0xffffffff 8521760 9050144 6 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:X 251720655 50385422 201335233 0x7fffffffffffffff 9150170671482912 10007999171934370 9 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cE:X 33806219231 8640386590 25165832641 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 11 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:X 33814345695 8647202334 25167143361 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:X 771943342 33735182 738208160 0xffffffffffffffff 8521760 8788065 7 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:X 23628177408 4800512 23623376896 0xfffff 32 35 7 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:X 187478720 52990464 134488256 0x7ffffffff 2080 2145 7 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:X 3727374 2670606 1056768 0x3fff 32 33 5 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:X 255651855 53006350 202645505 0xfffffffffffffff 2233928386592 2443359172705 9 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:X 1864135 544774 1319361 0x7ffffffff 32 35 7 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:X 369190272 33637376 335552896 0xfffff 32 34 6 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:X 374957440 38355968 336601472 0xfffffffff 32 32 7 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:X 117440967 50331654 67109313 0xfffff 32 33 5 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:X 119275975 50855942 68420033 0x7ffffffff 32 32 6 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cQ:X 255591375 52953614 202637761 0xffffffffffffffff 8521760 9054305 9 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cR:X 27262976025 8606711832 18656264193 0xfffff 32 35 7 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cS:X 251720655 50385422 201335233 0x7fffffffffffffff 37479099070394009632 40974464266900478049 8 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 34 10 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 33 10 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 32 10 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 32 10 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 34 10 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 32 10 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 32 10 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 32 34 10 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:X 255652815 53006862 202645953 0x7ffffffffffffffffffffffff 9150170671482912 10289543958906978 10 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:X 1073741823 57398814 1016343009 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 12 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:X 443025024 40371712 402653312 0x3ffff 32 33 5 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:X 28360312448 8630306304 19730006144 0x7ffffffff 133152 137312 7 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cW:X 29451202560 8647184384 20804018176 0x7fffffffffffffff 142971416741920 156374987057313 9 Ar=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:X 391999488 55136256 336863232 0x7ffffffff 133152 141409 8 As=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:X 23991510400 33637376 23957873024 0xffffffff 32 32 7 At=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:X 31632654365 8613003292 23019651073 0x7fffffffffffffff 133152 141473 9 Au=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:X 255651855 53006350 202645505 0xfffffffffffffff 585610922974906400 622211605660571745 8 Av=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:X 771754926 33554958 738199968 0x7ffffffff 32 32 5 Aw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:X 16361717775 8642887694 7718830081 0xffffffffffffffff 2233928386592 2443342129249 8 Ax=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:X 31625054045 8606713372 23018340673 0x7fffffffffffffff 133152 137313 7 Ay=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:X 31632773149 8613122076 23019651073 0x7ffffffffffffffffffffffff 2080 2208 8 Az=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:X 754977645 16777740 738199905 0xffffffff 32 31 5 Ba=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dG:X 63250108090 8623490586 54626617504 0x7fffffffffffffff 8521760 9050272 7 Bb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dH:X 25088061463 55136278 25032925185 0xfffffffffffffffffffffffff 9150170671482912 10003531315157088 9 Bc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:X 32723558430 8630419486 24093138944 0xffffffffffffffffffffffff 8521760 9054305 8 Bd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:X 31632773149 8613122076 23019651073 0x7ffffffffffffffffffffffff 8521760 9054305 8 Be=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:X 33814216735 8647082014 25167134721 0xfffffffffffffffffffffffff 34905131040 37086701730 8 Bf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 2209 11 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 2145 11 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 2145 11 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 2145 11 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 34 11 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 2080 2146 11 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 33 11 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 545392672 613558564 11 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 32 33 11 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 36012959906 11 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:X 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 9150170671482912 9722056338450594 11 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sg:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sh:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sj:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sk:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sp:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sq:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ss:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sv:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sw:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sx:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ta:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tb:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tc:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Td:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Te:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tf:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tg:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ti:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tj:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tl:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tn:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma To:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tp:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tr:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ts:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tv:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tw:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tx:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ty:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tz:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ua:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ub:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 X8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uc:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 X9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t4:(((V [(13,14),(14,26),(13,25),(12,24),(7,8),(1,2)] 117440967 29127 F F&&V [(8,20),(20,2),(2,26),(8,6),(8,18),(6,0),(26,35),(0,24),(24,34),(20,33),(2,31),(18,29),(8,28),(6,27),(6,5),(5,7),(2,19),(0,1),(2,4),(1,25),(0,3)] 63250104378 119275975 (B 2047) (B 4093))&&(V [(8,20),(20,2),(2,26),(8,6),(2,18),(6,0),(26,35),(0,24),(24,34),(2,7),(0,19),(0,1),(20,33),(19,25),(18,31),(8,29),(7,28),(6,27),(2,23),(1,22),(0,21)] 63265308672 119275975 (B 2047) (B 4093)&&V [(2,20),(8,6),(6,0),(26,18),(0,24),(24,35),(20,33),(2,32),(18,31),(8,29),(6,27),(6,5),(5,7),(0,1),(2,19),(1,25),(0,3)] 50163875886 119275975 (B 2047) (B 4093)))&&((((B 2015)).all (fun a=>((B 2047)).contains a)&&((B 2015)).all (fun a=>((B 2047)).contains a))&&(((B 2015)).all (fun a=>((B 2047)).contains a)&&V [(5,1),(1,0),(0,20),(0,17),(5,19),(1,18),(0,14)] 1863680 143395 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t5:(((V [(13,27),(14,25),(12,24),(14,9),(13,7),(12,6),(9,19),(7,20),(6,18),(1,3),(1,2)] 184550091 1863687 F F&&V [(7,29),(13,27),(1,25),(1,6),(6,12),(1,11),(7,0),(6,9),(1,8),(0,14),(1,5),(1,2),(0,3)] 704645802 29127 F F)&&(V [(11,29),(29,35),(5,32),(11,31),(5,23),(23,6),(11,0),(5,24),(5,9),(6,3),(3,27),(11,20),(9,19),(5,17),(6,14),(5,7),(3,13),(0,1),(1,25),(0,2)] 40812306470 721423083 F F&&V [(8,35),(7,34),(6,31),(8,17),(6,16),(7,13),(17,2),(16,1),(13,0),(8,20),(6,19),(8,11),(7,18),(6,10),(2,26),(0,25),(2,5),(1,24),(0,4)] 53687299250 119275975 (B 4063) (B 4093)))&&((V [(8,6),(6,35),(7,34),(8,31),(6,26),(7,25),(6,23),(8,24),(7,22),(8,2),(6,1),(2,0),(1,20),(0,19),(8,17),(7,18),(6,16),(2,13),(1,11),(0,10)] 53700406400 119275975 (B 4063) (B 4093)&&((B 2015)).all (fun a=>((B 4063)).contains a))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&V [(28,27),(27,26),(26,29),(5,1),(3,0),(0,22),(1,9),(9,20),(0,11),(5,19),(3,18),(1,10),(0,8)] 391906752 721423083 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8:(((V [(5,27),(0,26),(1,24),(5,3),(3,17),(1,12),(1,2),(0,13)] 218103821 143395 F F&&V [(27,28),(9,10),(3,4)] 352322901 218104653 F F)&&(V [(13,28),(14,25),(12,24),(14,10),(13,7),(12,6),(10,19),(7,20),(6,18),(1,4),(1,2)] 318768339 1863687 F F&&V [(20,2),(8,26),(8,18),(8,0),(26,35),(2,24),(24,34),(2,19),(6,1),(20,33),(19,25),(18,31),(1,10),(2,22),(1,4),(0,28),(10,29),(8,27),(7,23),(6,21),(4,17),(2,16),(1,15),(0,13)] 63265546240 391906775 (B 2047) (B 4093)))&&((V [(8,20),(8,2),(20,26),(2,6),(6,18),(18,0),(26,35),(0,24),(24,34),(8,33),(20,31),(2,29),(18,27),(8,22),(2,4),(6,28),(10,17),(8,16),(2,15),(6,13),(2,7),(4,19),(0,1),(2,5),(1,25),(0,3)] 63250341946 391906775 (B 2047) (B 4093)&&V [(8,2),(8,20),(20,26),(2,6),(6,35),(26,0),(26,18),(0,24),(24,33),(8,32),(20,31),(2,29),(18,27),(8,4),(4,22),(6,28),(10,17),(8,15),(4,14),(6,13),(4,7),(4,5),(0,1),(2,19),(1,25),(0,3)] 50164064302 391906775 (B 2047) (B 4093))&&(((B 2015)).all (fun a=>((B 2047)).contains a)&&((B 2015)).all (fun a=>((B 2047)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m7:(((((B 2015)).all (fun a=>((B 2047)).contains a)&&V [(5,13),(5,1),(17,33),(13,31),(1,27),(1,12),(5,25),(1,9),(0,7)] 10905191040 143395 F F)&&(V [(29,15),(29,31),(13,7),(17,33),(15,9),(13,27),(9,34),(9,11),(9,10),(7,28)] 704817792 28353496704 (B 4079) (B 3967)&&V [(13,14),(14,26),(13,25),(12,24),(1,2)] 117440519 28679 F F))&&((V [(29,32),(27,26),(26,20),(20,8),(2,7),(8,5),(11,30),(9,24),(8,18),(7,0),(5,31),(0,25),(2,19),(0,3)] 771754926 7635468295 (B 2031) (B 3807)&&V [(18,20),(18,19),(20,29),(19,27),(18,25),(12,14),(14,17),(12,15),(0,2),(2,5),(0,3)] 704815146 1863687 F F)&&(V [(18,20),(18,19),(20,29),(19,26),(18,25),(12,17),(0,5)] 637689894 1863687 F F&&((B 2031)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t6:(((V [(8,6),(6,14),(12,13),(13,2),(14,34),(13,0),(12,1),(8,31),(7,30),(6,22),(2,19),(1,18),(0,16)] 20406153216 29127 F F&&V [(31,35),(31,13),(19,33),(19,30),(13,12),(7,32),(19,29),(18,27),(6,26),(13,25),(12,5),(7,3),(7,2),(6,1),(5,34),(3,22),(2,10),(1,16)] 50163875886 20406154432 (B 2046) (B 3039))&&(V [(13,14),(13,1),(14,28),(13,0),(12,2),(2,25),(1,24),(0,16)] 318844928 28679 F F&&V [(31,35),(31,34),(30,32),(17,14),(14,5),(17,25),(14,24),(5,28),(2,1),(5,13),(2,12),(1,16)] 40802344998 20719939584 (B 4094) (B 4091)))&&((V [(12,0),(12,13),(0,1),(1,14),(0,2),(14,33),(13,31),(12,27),(2,25),(1,21),(0,19)] 10907811840 28679 F F&&V [(28,35),(28,34),(28,17),(22,15),(17,13),(22,5),(15,1),(17,25),(15,19),(13,31),(5,27),(3,21),(1,33)] 45097328682 28360310784 (B 4094) (B 3583))&&(((B 2046)).all (fun a=>((B 4094)).contains a)&&((B 2046)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t7:(((V [(32,34),(26,28),(5,2),(2,1),(1,14),(14,23),(5,22),(3,21),(2,19),(1,16)] 63265546240 50164064302 (B 2039) (B 2046)&&V [(13,1),(1,17),(17,28),(13,24),(1,22),(1,12),(5,18),(1,10),(0,6)] 289670208 143395 F F)&&(V [(24,25),(13,12),(16,22),(13,18),(12,19),(6,7)] 318846144 323749056 (B 3071) (B 3071)&&V [(26,28),(24,25),(12,13),(13,2),(14,22),(13,0),(12,1),(2,19),(1,18),(0,16)] 323825664 117469191 F F))&&((V [(13,17),(17,28),(1,14),(14,24),(13,22),(1,2),(1,12),(5,18),(2,16),(1,10),(0,6)] 289739840 159783 F F&&V [(1,14),(13,2),(2,28),(2,17),(14,25),(13,5),(1,22),(1,12),(5,19),(2,16),(1,10),(0,7)] 306783360 159783 F F)&&(V [(7,19),(19,29),(19,17),(17,10),(13,28),(10,22),(10,4),(7,1),(5,0),(5,6),(4,12),(1,24),(0,18)] 855846963 323826880 (B 4091) (B 3071)&&V [(8,2),(32,35),(8,33),(8,30),(8,6),(8,0),(26,31),(6,24),(24,29),(2,34),(2,4),(8,27),(0,28),(6,25),(4,11),(2,9),(0,7)] 63250108032 22900901205 (B 4093) (B 3071))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t8:(((V [(26,20),(8,29),(20,27),(2,11),(8,9),(11,6),(9,24),(8,18),(6,0),(6,5),(5,7),(0,25),(2,19),(0,3)] 771754926 119275975 (B 2047) (B 4093)&&V [(26,20),(8,29),(20,28),(2,11),(8,10),(11,6),(10,24),(8,18),(6,0),(6,5),(5,7),(0,25),(2,19),(0,4)] 905973174 119275975 (B 2047) (B 4093))&&(((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 2047)).contains a)))&&((((B 2045)).all (fun a=>((B 2047)).contains a)&&V [(2,26),(26,33),(6,0),(26,30),(2,24),(24,31),(2,4),(8,34),(0,28),(6,27),(4,25),(2,9),(0,7)] 32715573120 22900901205 (B 4093) (B 3071))&&(V [(24,25),(3,2),(2,0),(0,6),(6,15),(3,14),(2,13),(0,7)] 234939264 218104653 F F&&V [(27,28),(24,25),(3,2),(3,0),(2,9),(9,16),(0,6),(6,14),(3,13),(2,10),(0,7)] 369190272 218104653 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t9:(((((B 3837)).all (fun a=>((B 4093)).contains a)&&V [(32,35),(26,29),(14,17),(8,11)] 63250345600 32715696000 (B 2045) (B 3837))&&(V [(0,18),(6,24),(24,29),(6,16),(17,14),(18,13),(17,10),(16,4),(14,22),(13,28),(6,8),(10,2),(8,20),(0,26),(6,11),(0,7),(4,1),(2,19),(1,25),(0,5)] 906194358 391906775 (B 2047) (B 4093)&&V [(6,29),(6,18),(0,24),(24,27),(6,17),(17,15),(6,14),(18,13),(17,10),(15,4),(14,22),(13,28),(10,8),(10,11),(6,2),(8,20),(4,26),(6,9),(4,7),(4,5),(0,1),(2,19),(1,25),(0,3)] 771943342 391906775 (B 2047) (B 4093)))&&((((B 2045)).all (fun a=>((B 2047)).contains a)&&((B 2045)).all (fun a=>((B 2047)).contains a))&&(V [(27,28),(9,3),(9,1),(9,0),(9,10),(3,22),(1,19),(0,18)] 184550091 323749056 (B 3583) (B 3071)&&V [(26,8),(26,7),(26,28),(3,2),(9,33),(8,34),(7,31),(3,21),(2,22),(1,19)] 234881934 28360310784 (B 3583) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u0:(((((B 3581)).all (fun a=>((B 3583)).contains a)&&((B 3581)).all (fun a=>((B 3583)).contains a))&&(V [(8,2),(2,26),(8,6),(26,35),(6,24),(24,33),(6,1),(1,25),(2,9),(1,3),(0,27),(9,31),(8,29),(7,23),(6,21),(3,19),(2,17),(1,15),(0,13)] 45812981760 251659215 (B 2043) (B 3581)&&V [(12,0),(12,13),(0,33),(13,31),(12,27),(0,14),(1,25),(1,2),(0,3)] 10905190410 28679 F F))&&((V [(11,29),(29,6),(5,0),(6,35),(0,24),(24,34),(5,9),(6,3),(3,27),(11,31),(9,28),(5,17),(6,16),(5,7),(0,1),(3,13),(1,25),(0,4)] 54526156850 721423083 F F&&V [(11,29),(29,6),(6,0),(0,35),(5,24),(24,34),(6,1),(5,25),(1,9),(1,3),(0,27),(11,31),(9,28),(7,23),(6,22),(5,19),(3,17),(1,16),(0,13)] 54539264000 721423083 F F)&&(V [(17,19),(5,18),(1,12)] 798723 143395 F F&&V [(21,22),(15,16),(3,4)] 6123543 3993615 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u2:(((V [(5,29),(29,32),(5,31),(11,30),(11,20),(20,0),(11,24),(5,6),(0,3),(6,27),(5,9),(11,19),(9,18),(0,14),(6,13),(5,12),(3,2),(2,1),(1,25),(0,7)] 7518056455 721423083 F F&&V [(8,7),(7,6),(6,14),(14,12),(13,2),(14,1),(13,0),(12,34),(8,32),(7,31),(6,22),(2,20),(1,19),(0,16)] 23628177408 29127 F F)&&(V [(8,7),(7,6),(6,14),(14,34),(8,31),(7,30),(6,16),(2,4)] 20401172499 29127 F F&&V [(30,35),(18,23),(12,17),(0,5)] 57996435510 24702185495 F F))&&((V [(19,18),(19,14),(20,0),(19,24),(18,6),(14,3),(6,27),(6,13),(9,12),(0,29),(6,11),(5,8),(3,2),(2,1),(1,25),(0,7)] 1864135 721423083 F F&&V [(6,9),(9,8),(8,7),(7,18),(18,35),(6,12),(12,33),(9,32),(8,31),(7,23),(6,17),(0,5)] 49404370990 3994575 F F)&&(V [(11,8),(11,9),(9,7),(8,26),(26,35),(7,5),(5,2),(2,1),(1,14),(14,34),(11,33),(9,31),(8,28),(7,23),(5,22),(3,21),(2,19),(1,16)] 63265546240 771943342 (B 2031) (B 2031)&&V [(30,18),(18,35),(18,0),(30,34),(0,32),(0,20),(18,2),(20,29),(0,28),(18,25),(2,31),(0,19),(2,5),(0,4)] 54525952050 7518027783 (B 1023) (B 4039))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((V [(18,20),(19,0),(20,29),(19,1),(18,27),(1,12),(0,14),(14,25),(12,23),(2,21),(1,17),(0,15)] 715825152 1863687 F F&&V [(20,18),(19,2),(20,0),(19,1),(18,27),(0,14),(14,12),(12,26),(2,25),(1,21),(0,15)] 238608384 1863687 F F)&&(V [(27,28),(21,22),(15,16),(3,4)] 920346678 783999022 F F&&((B 1919)).all (fun a=>((B 2047)).contains a)))&&((((B 1759)).all (fun a=>((B 1791)).contains a)&&((B 2015)).all (fun a=>a==4363141380||((B 1759)).contains a))&&(((B 2047)).all (fun a=>a==17452565520||((B 1023)).contains a)&&((B 2047)).all (fun a=>a==4363141380||((B 1791)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 2047)).all (fun a=>a==8726282760||((B 1535)).contains a)&&((B 2047)).all (fun a=>a==1056964608||((B 2031)).contains a))&&(((B 2047)).all (fun a=>a==67645734912||((B 2015)).contains a)&&((B 2047)).all (fun a=>a==258048||((B 2043)).contains a)))&&((((B 2047)).all (fun a=>a==2181570690||((B 1919)).contains a)&&((B 2047)).all (fun a=>a==16515072||((B 2039)).contains a))&&(((B 2047)).all (fun a=>a==63||((B 2046)).contains a)&&V [(19,20),(18,13),(19,14),(18,12),(18,1),(20,33),(19,2),(18,0),(14,31),(13,30),(12,27),(2,25),(1,24),(0,21)] 11998593024 1863687 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((V [(19,18),(18,20),(13,14),(20,33),(19,31),(18,30),(13,1),(14,27),(13,0),(12,2),(2,25),(1,24),(0,15)] 11995754496 1863687 F F&&V [(5,13),(17,33),(13,12),(13,0),(12,31),(5,27),(1,25),(0,15)] 10905231360 143395 F F)&&(V [(5,13),(5,1),(1,12),(17,33),(13,30),(12,27),(5,24),(1,21),(0,18)] 9817030656 143395 F F&&V [(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] 184595147 11998638080 (B 4093) (B 3039)))&&((V [(13,12),(13,14),(14,1),(13,0),(12,2),(7,6),(6,8),(2,26),(1,25),(0,24)] 117469632 29127 F F&&V [(13,27),(12,25),(14,24),(14,1),(14,15),(13,0),(12,2),(2,19),(1,18),(0,20),(2,9),(1,7),(0,6)] 184595136 1863687 F F)&&(V [(8,9),(9,7),(8,6),(7,26),(26,34),(6,2),(2,1),(1,0),(0,14),(14,33),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] 29451202560 251720655 (B 4063) (B 4093)&&V [(27,28),(21,22),(15,16),(9,10),(3,4)] 392000983 255652815 (B 4093) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((V [(9,21),(8,20),(6,18)] 221511693 218104653 F F&&V [(0,18),(24,15),(18,13),(18,8),(15,3),(14,21),(13,27),(9,2),(8,20),(0,26),(3,1),(2,19),(1,25),(0,7)] 234939278 255590415 F F)&&(V [(26,27),(24,25),(12,13),(13,2),(14,21),(13,0),(12,1),(2,19),(1,18),(0,15)] 187478016 117469191 F F&&V [(18,0),(0,19),(0,1),(19,28),(18,13),(0,21),(12,3),(13,27),(12,15),(3,24),(1,22),(0,16)] 426086400 2928651 F F))&&((V [(5,1),(1,28),(1,17),(0,12),(12,27),(5,25),(1,16),(0,15)] 436314112 143395 F F&&V [(26,28),(26,27),(24,25),(14,3),(3,2),(3,1),(3,0),(2,22),(14,21),(0,18),(1,19),(3,16),(2,15),(1,12),(0,13)] 251719695 460173312 (B 4094) (B 4091))&&(V [(26,27),(14,15),(2,3)] 184594443 117469191 F F&&V [(13,12),(12,9),(15,7),(12,6),(9,3),(3,1),(15,0),(15,19),(13,31),(12,25),(9,22),(7,34),(6,28),(3,21),(1,33),(0,27)] 45771 28360310784 (B 4094) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((V [(26,8),(26,6),(26,28),(24,25),(1,0),(8,34),(7,30),(6,31),(2,16),(1,12),(0,13)] 117440967 20719939584 (B 4094) (B 4091)&&V [(14,8),(8,7),(14,6),(14,1),(1,0),(14,24),(0,28),(2,25),(8,30),(7,34),(6,31),(2,12),(1,16),(0,13)] 29127 20719939584 (B 4094) (B 4091))&&(V [(27,28),(15,16),(9,10),(3,4)] 385971671 251720655 (B 4094) (B 4094)&&V [(4,22),(1,19),(0,18)] 318846163 323826880 (B 3071) (B 3071)))&&((V [(10,7),(7,6),(6,33),(6,28),(10,31),(7,30),(6,27),(15,16),(10,3),(7,1),(6,0),(3,22),(1,19),(0,18)] 11995754507 323826880 (B 3583) (B 3071)&&V [(10,33),(10,28),(7,31),(7,22),(6,30),(6,16),(10,27),(7,21),(6,15)] 11998638080 323826880 (B 3583) (B 3071))&&(V [(26,29),(24,25),(3,0),(2,8),(8,17),(0,6),(6,15),(3,13),(2,11),(0,7)] 704817792 218104653 F F&&V [(13,7),(24,1),(24,25),(1,8),(14,2),(13,26),(2,21),(1,20),(14,19),(13,18),(8,6),(2,17),(8,11),(7,5),(6,29),(5,0),(1,15),(2,9),(1,3),(0,27)] 255591375 771943342 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((V [(27,13),(7,26),(7,12),(19,24),(7,21),(7,16),(6,10),(13,28),(12,22),(10,20),(7,15),(6,14)] 255651840 323826880 (B 4091) (B 3071)&&V [(14,12),(13,2),(14,1),(13,0),(12,22),(2,20),(1,19),(0,16)] 5857280 28679 F F)&&(V [(26,20),(25,22),(24,19),(22,8),(20,7),(19,6),(2,1),(8,32),(7,34),(6,31),(2,14),(1,16),(0,13)] 117440967 23628177408 (B 3775) (B 3711)&&V [(13,12),(12,1),(1,27),(14,25),(13,24),(12,21),(2,19),(1,20),(0,18),(2,9),(1,7),(0,6)] 187433664 1863687 F F))&&((V [(26,13),(20,7),(15,14),(14,25),(13,27),(12,24),(9,2),(7,1),(6,0),(2,19),(1,21),(0,18)] 119304199 187478720 (B 3831) (B 3965)&&V [(26,20),(20,14),(26,31),(20,30),(19,24),(14,33),(13,27),(12,21)] 255651840 11998638080 (B 3839) (B 3039))&&(V [(0,2),(18,20),(12,14),(2,26),(1,25),(0,24)] 119304192 1863687 F F&&V [(14,12),(13,2),(14,1),(13,0),(12,21),(2,20),(1,19),(0,15)] 3727360 28679 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((((B 3831)).all (fun a=>((B 3839)).contains a)&&((B 3831)).all (fun a=>((B 3839)).contains a))&&(V [(13,7),(7,1),(1,14),(19,2),(8,20),(14,27),(13,26),(7,25),(7,12),(8,6),(7,0),(6,18),(2,24),(1,21),(0,9)] 255591360 1864135 (B 3823) (B 3965)&&V [(13,28),(13,17),(13,5),(1,25),(1,12),(5,16),(1,10),(0,7)] 302064768 143395 F F))&&((V [(27,13),(13,7),(13,19),(13,25),(13,24),(7,9),(19,6),(9,2),(13,1),(2,0),(9,14),(7,20),(6,26),(3,16),(2,10),(1,22),(0,28)] 251659215 374957440 (B 3823) (B 3965)&&V [(18,20),(6,8),(2,24),(1,25),(0,26)] 119275975 119275975 (B 3823) (B 4030))&&(V [(26,24),(26,21),(24,20),(26,31),(24,18),(24,25),(21,10),(20,34),(18,28),(10,3),(3,2),(7,0),(3,9),(2,33),(0,27)] 221511693 28353496704 (B 4079) (B 3967)&&((B 3823)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m5:(((V [(5,13),(5,1),(17,33),(13,30),(1,27),(5,24),(1,12),(1,3)] 9814671369 143395 F F&&V [(26,25),(25,15),(26,14),(26,28),(25,24),(24,13),(15,3),(14,4),(13,0),(4,33),(3,34),(0,30),(4,9),(3,8),(0,7)] 234939264 27262976025 (B 3327) (B 2559))&&(V [(18,15),(18,12),(14,9),(18,8),(15,1),(14,19),(12,25),(9,2),(8,20),(1,26),(2,21),(1,6),(0,27)] 218157901 255590415 F F&&V [(18,12),(12,27),(0,26),(18,24),(12,21),(0,3),(0,14),(12,15),(3,19),(1,2),(0,13)] 218157069 2928651 F F))&&((V [(18,26),(15,1),(14,19),(1,25),(2,21),(1,12),(0,27)] 221564941 255590415 F F&&((B 3835)).all (fun a=>((B 4091)).contains a))&&(((B 3837)).all (fun a=>((B 4093)).contains a)&&((B 3838)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((((B 3839)).all (fun a=>a==8726282760||((B 3327)).contains a)&&((B 3839)).all (fun a=>a==1056964608||((B 3823)).contains a))&&(((B 3839)).all (fun a=>a==16515072||((B 3831)).contains a)&&((B 3839)).all (fun a=>a==1090785345||((B 3775)).contains a)))&&((((B 3839)).all (fun a=>a==63||((B 3838)).contains a)&&((B 3839)).all (fun a=>a==4032||((B 3837)).contains a))&&(((B 3839)).all (fun a=>a==258048||((B 3835)).contains a)&&((B 3839)).all (fun a=>a==2181570690||((B 3711)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((V [(9,33),(8,32),(7,31),(6,30)] 16361779215 255652815 (B 3839) (B 3839)&&V [(27,28),(21,22),(15,16),(9,10),(3,4)] 392000983 255652815 (B 3839) (B 3839))&&(V [(28,34),(27,31),(25,33),(19,21)] 28360310784 28360310784 (B 3967) (B 3583)&&V [(13,1),(1,14),(14,27),(13,25),(1,21),(1,12),(2,19),(1,9),(0,7)] 170394240 28679 F F))&&((V [(10,16),(9,15),(7,13)] 28360417280 28360312448 (B 3967) (B 3967)&&V [(8,7),(8,6),(7,26),(26,34),(6,2),(2,1),(1,0),(0,14),(14,31),(8,30),(7,28),(6,22),(2,19),(1,18),(0,16)] 20724920320 117469639 F F)&&(V [(10,16),(9,15),(7,13)] 28353601536 28353496704 (B 3967) (B 3967)&&V [(10,16),(9,15),(7,13)] 443129856 443025024 (B 3967) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((V [(7,6),(7,26),(19,22),(18,20),(10,25),(7,24),(6,28),(10,16),(7,14),(6,13)] 374956032 323749056 (B 3967) (B 3071)&&V [(26,18),(22,20),(20,6),(19,10),(18,7),(10,24),(7,28),(6,25),(10,14),(7,13),(6,12)] 119304192 323749056 (B 3967) (B 3071))&&(V [(26,13),(20,7),(16,14),(14,25),(13,28),(12,24),(10,2),(7,1),(6,0),(2,19),(1,22),(0,18)] 119304199 323826880 (B 3967) (B 3071)&&V [(26,29),(26,28),(26,27),(15,5),(17,3),(17,14),(15,1),(15,16),(14,0),(5,20),(3,22),(1,19),(0,18)] 721596459 391999488 (B 3967) (B 3967)))&&((V [(30,31),(24,25),(16,22),(15,21),(13,18),(12,19)] 29451202560 29451202560 (B 4031) (B 3967)&&V [(14,10),(26,8),(26,27),(27,7),(26,28),(24,25),(14,6),(4,2),(4,1),(2,21),(4,0),(14,22),(0,18),(1,19),(10,33),(8,34),(7,30),(6,31),(4,15),(2,16),(1,12),(0,13)] 385971671 29451202560 (B 4031) (B 3967))&&(V [(9,33),(8,32),(7,31),(6,30)] 16357847055 251720655 (B 4063) (B 4093)&&V [(14,20),(20,33),(20,13),(26,31),(14,30),(20,27),(19,15),(14,3),(15,1),(15,16),(14,0),(13,28),(3,22),(3,12),(1,24),(0,18)] 11995754507 391999488 (B 4079) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((V [(8,9),(9,7),(8,6),(7,26),(26,34),(6,2),(2,1),(1,0),(0,14),(14,33),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] 29451202560 251720655 (B 4087) (B 4094)&&V [(4,22),(3,21),(1,19),(0,18)] 29444124699 29451202560 (B 3967) (B 3967))&&(V [(27,28),(21,22),(15,16)] 255651840 391999488 (B 3967) (B 3967)&&V [(32,34),(30,31),(26,28),(24,25),(2,1),(2,0),(3,21),(14,22),(0,18),(1,19),(3,15),(2,16),(1,12),(0,13)] 16357847055 29451202560 (B 4031) (B 3967)))&&((V [(8,9),(9,7),(8,6),(7,26),(26,34),(6,14),(14,33),(9,31),(8,30),(7,28),(6,16),(2,4)] 29444124699 251720655 (B 4063) (B 4093)&&V [(8,9),(9,7),(8,6),(7,26),(26,34),(6,14),(14,33),(9,31),(8,30),(7,28),(6,16),(2,4)] 29444124699 251720655 (B 4094) (B 4094))&&(V [(9,33),(8,32),(7,31),(6,30)] 16357847055 251720655 (B 4094) (B 4094)&&V [(9,6),(8,7),(7,26),(26,34),(24,25),(6,2),(2,33),(9,31),(8,30),(7,28),(6,16),(2,14),(3,15),(2,4),(1,12),(0,13)] 29444124699 251720655 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((V [(14,33),(14,26),(26,31),(14,30),(14,25),(13,10),(10,16),(8,34),(7,28),(16,27),(14,24),(13,22),(10,21),(8,20),(7,18)] 31632654336 23991510400 (B 3055) (B 3965)&&V [(26,24),(26,22),(24,7),(7,20),(26,31),(24,18),(24,25),(22,10),(20,34),(18,28),(10,4),(4,2),(7,0),(4,9),(2,33),(0,27)] 357826581 28353496704 (B 4079) (B 3967))&&(V [(30,28),(28,31),(24,25),(10,4),(7,0),(4,33),(3,9),(0,27)] 27262976025 28353496704 (B 4079) (B 3967)&&((B 3055)).all (fun a=>((B 4079)).contains a)))&&((((B 3055)).all (fun a=>((B 4079)).contains a)&&V [(32,34),(28,26),(26,31),(10,9),(9,33),(7,27),(10,15),(9,14),(7,13)] 15267323904 28353496704 (B 4079) (B 3967))&&(V [(30,28),(28,31),(24,25),(10,33),(7,27),(10,22),(9,21),(7,18)] 27269529600 28353496704 (B 4079) (B 3967)&&V [(9,6),(8,7),(7,26),(26,34),(24,25),(6,14),(12,13),(13,2),(15,3),(14,33),(13,0),(12,1),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] 29451202560 251720655 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((V [(8,9),(9,7),(8,6),(7,26),(26,34),(6,14),(14,33),(9,31),(8,30),(7,28),(6,16),(2,4)] 29444124699 251720655 F F&&V [(0,18),(0,12),(18,27),(14,19),(12,26),(2,21),(1,15),(0,25)] 238608398 3993615 F F)&&(V [(27,28),(21,22),(15,16),(3,4)] 391999511 255651855 F F&&V [(9,7),(7,6),(6,33),(6,29),(3,5),(11,32),(9,31),(7,30),(6,26),(5,21),(3,20),(1,19),(0,18)] 16361717760 721423083 F F))&&((V [(29,32),(5,31),(5,27),(5,26),(3,2),(5,8),(11,30),(9,24),(8,20),(3,19),(5,18),(3,0),(2,25),(0,7)] 7635468295 771754926 F F&&V [(13,15),(19,21),(15,27),(13,25),(12,24),(1,3)] 187432971 2928651 F F)&&(V [(12,0),(6,13),(6,1),(0,14),(1,8),(0,2),(14,33),(13,32),(12,31),(8,27),(7,26),(6,25),(2,21),(1,20),(0,19)] 15270936576 29127 F F&&V [(20,26),(26,34),(26,30),(18,24),(24,28),(18,19),(2,1),(20,31),(19,25),(18,22),(2,21),(2,3),(1,33),(0,27),(3,16),(2,15),(1,14),(0,13)] 32723558400 16361717775 (B 3071) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:(((V [(8,9),(9,6),(6,26),(26,34),(6,2),(9,3),(8,33),(6,0),(3,30),(2,28),(0,10)] 27262977600 218104653 F F&&V [(9,33),(8,32),(6,30)] 14176747533 218104653 F F)&&(V [(10,22),(9,21),(8,20),(6,18)] 31632654365 31625054045 F F&&V [(26,20),(26,27),(27,18),(26,28),(24,16),(24,25),(16,33),(16,14),(20,34),(18,31),(16,21),(14,22),(12,19)] 357912576 28360310784 (B 3071) (B 3583)))&&((V [(20,2),(2,26),(20,18),(2,0),(26,34),(18,24),(24,33),(0,31),(20,28),(0,10),(18,9),(10,21),(9,3),(2,27),(0,19),(3,1),(2,7),(1,25),(0,4)] 28353496730 255590415 F F&&V [(7,29),(13,28),(1,25),(1,6),(6,12),(1,11),(7,0),(6,10),(1,8),(0,14),(1,5),(1,2),(0,4)] 838864050 29127 F F)&&(V [(8,9),(11,26),(26,35),(9,24),(24,34),(11,5),(9,3),(8,33),(6,31),(5,28),(3,25),(2,10),(0,7)] 63250108032 754977645 F F&&V [(6,12),(12,0),(6,7),(7,13),(6,1),(0,35),(13,33),(12,31),(1,29),(7,27),(6,25),(1,8),(0,14),(1,5),(1,2),(0,3)] 45801799722 29127 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:(((V [(32,35),(30,5),(30,29),(29,26),(26,31),(24,1),(24,25),(11,10),(10,34),(7,28),(11,22),(10,20),(4,19),(7,18),(5,2),(4,9),(1,0),(2,33),(1,3),(0,27)] 25087967255 63250108090 F F&&V [(8,32),(7,31),(6,30)] 7633661959 117469639 F F)&&(V [(8,7),(8,6),(7,26),(26,34),(6,14),(14,31),(8,30),(7,28),(6,16),(2,4)] 20719939603 117469639 F F&&V [(5,29),(29,34),(11,0),(0,32),(5,24),(24,31),(6,1),(6,7),(5,25),(1,9),(0,27),(11,28),(9,26),(7,22),(6,20),(5,19),(3,16),(1,14),(0,13)] 23997276160 721423083 F F))&&((V [(5,11),(11,29),(29,34),(5,0),(0,32),(5,6),(6,2),(6,8),(5,26),(11,30),(2,28),(8,22),(6,20),(5,18),(3,4),(2,9),(0,27)] 22906404885 754977645 F F&&V [(9,33),(8,32),(7,31),(6,30)] 16357847055 251720655 F F)&&(V [(30,35),(18,23),(12,17),(0,5)] 33294250015 66588500030 F F&&V [(20,2),(2,26),(20,18),(2,0),(26,34),(18,24),(24,33),(0,31),(20,28),(0,16),(18,15),(16,21),(15,3),(2,27),(0,19),(3,1),(2,13),(1,25),(0,4)] 28353601562 255590415 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:(((V [(20,26),(26,18),(2,24),(24,33),(18,32),(20,31),(2,15),(18,14),(15,3),(14,21),(0,27),(3,1),(2,19),(1,25),(0,13)] 15267323918 255590415 F F&&V [(20,18),(19,2),(20,0),(19,1),(18,28),(0,14),(14,12),(12,26),(2,25),(1,22),(0,16)] 374956032 1863687 F F)&&(V [(20,26),(20,18),(26,34),(2,33),(18,30),(20,28),(18,15),(16,19),(15,1),(2,25),(1,21),(2,12),(1,4),(0,27)] 27263078425 255590415 F F&&V [(2,20),(20,26),(26,18),(18,33),(2,32),(20,30),(18,15),(18,14),(15,1),(14,19),(1,25),(2,21),(1,12),(0,27)] 14176800781 255590415 F F))&&((V [(8,6),(6,26),(26,34),(2,3),(9,33),(8,30),(6,28),(3,22),(2,21),(0,18)] 27269529600 218104653 F F&&V [(8,6),(6,26),(26,34),(9,33),(8,30),(6,28),(2,4)] 27262976025 218104653 F F)&&(V [(19,20),(13,14),(20,33),(19,31),(18,30),(14,27),(13,25),(12,24),(1,3),(1,2)] 11995709451 1863687 F F&&((B 4079)).all (fun a=>a==17452565520||((B 3055)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9:((((F).all (fun a=>a==17452565520||((B 3071)).contains a)&&(F).all (fun a=>a==16515072||((B 4087)).contains a))&&((F).all (fun a=>a==4363141380||((B 3839)).contains a)&&(F).all (fun a=>a==1056964608||((B 4079)).contains a)))&&(((F).all (fun a=>a==258048||((B 4091)).contains a)&&(F).all (fun a=>a==8726282760||((B 3583)).contains a))&&((F).all (fun a=>a==63||((B 4094)).contains a)&&(F).all (fun a=>a==67645734912||((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r4:((((F).all (fun a=>a==1090785345||((B 4031)).contains a)&&(F).all (fun a=>a==2181570690||((B 3967)).contains a))&&(((B 2043)).all (fun a=>((B 4091)).contains a)&&((B 3039)).all (fun a=>((B 4063)).contains a)))&&((((B 3055)).all (fun a=>((B 3071)).contains a)&&((B 3063)).all (fun a=>((B 3071)).contains a))&&(((B 3067)).all (fun a=>((B 4091)).contains a)&&((B 3069)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r5:(((((B 3070)).all (fun a=>((B 4094)).contains a)&&((B 3551)).all (fun a=>((B 3583)).contains a))&&(((B 3567)).all (fun a=>((B 3583)).contains a)&&((B 3575)).all (fun a=>((B 3583)).contains a)))&&((((B 3579)).all (fun a=>((B 3583)).contains a)&&((B 3581)).all (fun a=>((B 4093)).contains a))&&(((B 3582)).all (fun a=>((B 4094)).contains a)&&((B 3807)).all (fun a=>((B 3839)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r6:(((((B 3823)).all (fun a=>((B 3839)).contains a)&&((B 3831)).all (fun a=>((B 3839)).contains a))&&(((B 3837)).all (fun a=>((B 3839)).contains a)&&((B 3838)).all (fun a=>((B 4094)).contains a)))&&((((B 3935)).all (fun a=>((B 3967)).contains a)&&((B 3951)).all (fun a=>((B 3967)).contains a))&&(((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3963)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t0:(((((B 3965)).all (fun a=>((B 4093)).contains a)&&((B 3966)).all (fun a=>((B 3967)).contains a))&&(((B 3999)).all (fun a=>((B 4031)).contains a)&&((B 4015)).all (fun a=>((B 4031)).contains a)))&&((((B 4023)).all (fun a=>((B 4031)).contains a)&&((B 4027)).all (fun a=>((B 4031)).contains a))&&(((B 4029)).all (fun a=>((B 4093)).contains a)&&((B 4030)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wG:c4.all (vZ 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wH:g2.all (wB 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wI:wM.all (wC 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wJ:wN.all (wD 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wK:wO.all (wE 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wL:wP.all (wF 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qX:sF.all (pQ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qY:sG.all (pR 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qZ:sH.all (pS 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rA:sI.all (pT 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rB:sJ.all (pU 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:Dr=B1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qU:B1.all (fun s=>!g8 8630552094 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vr:(D8.take 8).all (x9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:(D8.drop 8).all (x9 11)=true:=by decide +kernel
lemma gV:D8.all (x9 11)=true:=k6 D8 (x9 11) 8 Vr Vs
lemma gY:B1.all (x9 12)=true:=n6 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 9 B1 qU gV
lemma rC:Dr.all (x9 12)=true:=l5 dL gY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rD:sK.all (pV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rE:sL.all (pW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rF:sM.all (pX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rG:sN.all (pY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rH:sO.all (pZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rI:sP.all (qA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:Ds=B2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV:B2.all (fun s=>!g8 8623669262 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:(D9.take 36).all (y0 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:(D9.drop 36).all (y0 8)=true:=by decide +kernel
lemma gW:D9.all (y0 8)=true:=k6 D9 (y0 8) 36 Vt Vu
lemma gZ:B2.all (y0 9)=true:=n6 50164064302 8623669262 41540395040 0xffffffffffffffff 545392672 6 B2 qV gW
lemma rJ:Ds.all (y0 9)=true:=l5 dM gZ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rK:sQ.all (qB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rL:sR.all (qC 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rM:sS.all (qD 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rN:sT.all (qE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rO:sU.all (qF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rP:sV.all (qG 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rQ:sW.all (qH 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:Dt=B3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qW:B3.all (fun s=>!g8 8623736350 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:(k0.take 2).all (i4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:((k0.drop 2).take 2).all (i4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vx:((k0.drop 4).take 5).all (i4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vy:((k0.drop 9).take 3).all (i4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vz:((k0.drop 12).take 5).all (i4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wa:(k0.drop 17).all (i4 10)=true:=by decide +kernel
lemma gX:k0.all (i4 10)=true:=k6 k0 (i4 10) 2 Vv (k7 k0 (i4 10) 2 2 Vw (k7 k0 (i4 10) 4 5 Vx (k7 k0 (i4 10) 9 3 Vy (k7 k0 (i4 10) 12 5 Vz Wa))))
lemma hB:B3.all (i4 11)=true:=n6 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 8521760 8 B3 qW gX
lemma rR:Dt.all (i4 11)=true:=l5 dN hB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rS:sX.all (qI 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rT:sY.all (qJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rU:sZ.all (qK 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rV:tA.all (qL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rW:tB.all (qM 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rX:tC.all (qN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rY:tD.all (qO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rZ:tE.all (qP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sB:tF.all (qQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sC:tG.all (qR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sD:tH.all (qS 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sE:tI.all (qT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:hC.all (dO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:hE.all (dP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:hG.all (dQ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:Oc.all (Lv 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:Od.all (Lw 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:Oe.all (Lx 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:Of.all (Ly 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Og.all (Lz 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im:T0=z9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:z9.all (fun s=>!g8 8630550558 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hh:(C8.take 5).all (x2 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hi:(C8.drop 5).all (x2 10)=true:=by decide +kernel
lemma Iy:C8.all (x2 10)=true:=k6 C8 (x2 10) 5 Hh Hi
lemma Je:z9.all (x2 11)=true:=n6 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 34905131040 8 z9 Mv Iy
lemma Ng:T0.all (x2 11)=true:=l5 Im Je
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Oh.all (Ma 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:Oi.all (Mb 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:Oj.all (Mc 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iz:Jg.all (In 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:P5=z5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ip:z5.all (fun s=>!g8 8630550558 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:(o6.take 14).all (l7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gu:((o6.drop 14).take 16).all (l7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:((o6.drop 30).take 21).all (l7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:(o6.drop 51).all (l7 10)=true:=by decide +kernel
lemma Hy:o6.all (l7 10)=true:=k6 o6 (l7 10) 14 Gt (k7 o6 (l7 10) 14 16 Gu (k7 o6 (l7 10) 30 21 Gv Gw))
lemma Ib:z5.all (l7 11)=true:=n6 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 545392672 8 z5 Ip Hy
lemma Ja:P5.all (l7 11)=true:=l5 Hs Ib
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:hH.all (dR 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:hI.all (dS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zx:Bg=j9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:(j9.take 2).all (j0 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:((j9.drop 2).take 1).all (j0 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:((j9.drop 3).take 1).all (j0 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:(j9.drop 4).all (fun s=>!g8 50385422 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hw:(C9.take 47).all (j0 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hx:(C9.drop 47).all (j0 8)=true:=by decide +kernel
lemma Mz:C9.all (j0 8)=true:=k6 C9 (j0 8) 47 Hw Hx
lemma Vk:(j9.drop 4).all (j0 9)=true:=n6 251720655 50385422 201335233 0x7fffffffffffffff 2233928386592 6 (j9.drop 4) Vf Mz
lemma aB:j9.all (j0 9)=true:=k6 j9 (j0 9) 2 Vh (k7 j9 (j0 9) 2 1 Vi (k7 j9 (j0 9) 3 1 Vj Vk))
lemma fI:Bg.all (j0 9)=true:=l5 Zx aB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:hJ.all (dT 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:hO.all (dU 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:hQ.all (dV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:hU.all (dW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:Bh=n2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vl:(n2.take 1).all (n1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vm:((n2.drop 1).take 1).all (n1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:((n2.drop 2).take 1).all (n1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:(n2.drop 3).all (n1 9)=true:=by decide +kernel
lemma aC:n2.all (n1 9)=true:=k6 n2 (n1 9) 1 Vl (k7 n2 (n1 9) 1 1 Vm (k7 n2 (n1 9) 2 1 Vn Vo))
lemma fN:Bh.all (n1 9)=true:=l5 Zy aC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:hV.all (dX 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:hW.all (dY 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:hX.all (dZ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:hY.all (eA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:hZ.all (eB 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:iA.all (eC 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:iB.all (eD 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fV:iC.all (eE 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fW:iD.all (eF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fX:iE.all (eG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fY:iF.all (eH 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:iG.all (eI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:iH.all (eJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:iI.all (eK 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:iJ.all (eL 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:Ok.all (Md 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:Ol.all (Me 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:Om.all (Mf 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:On.all (Mg 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:Oo.all (Mh 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:Op.all (Mi 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:Oq.all (Mj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:Os.all (Mk 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:Ot.all (Ml 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gD:iK.all (eM 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gE:iL.all (eN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gF:iM.all (eO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:Bi=A5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:(A5.take 2).all (A4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vq:(A5.drop 2).all (A4 9)=true:=by decide +kernel
lemma aD:A5.all (A4 9)=true:=k6 A5 (A4 9) 2 Vp Vq
lemma gG:Bi.all (A4 9)=true:=l5 Zz aD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gH:iN.all (eP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gI:iO.all (eQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:iP.all (eR 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gK:iQ.all (eS 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gL:iR.all (eT 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM:iS.all (eU 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:iT.all (eV 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gO:iU.all (eW 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gP:iV.all (eX 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gQ:iW.all (eY 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gR:iX.all (eZ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:iY.all (fA 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:iZ.all (fB 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:jA.all (fC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:Ou.all (Mm 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:Ov.all (Mn 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:Ow.all (Mo 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:Ox.all (Mp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:Oy.all (Mq 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:Oz.all (Mr 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:Pa.all (Ms 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:Pb.all (Mt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:Pc.all (Mu 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jb:Jh.all (Io 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:P6=z6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iq:z6.all (fun s=>!g8 8647200798 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:(C6.take 22).all (x0 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gy:(C6.drop 22).all (x0 10)=true:=by decide +kernel
lemma Hz:C6.all (x0 10)=true:=k6 C6 (x0 10) 22 Gx Gy
lemma Ic:z6.all (x0 11)=true:=n6 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 8 z6 Iq Hz
lemma Jc:P6.all (x0 11)=true:=l5 Ht Ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:P7=z7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ir:z7.all (fun s=>!g8 8647200798 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:(w8.take 15).all (p0 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:((w8.drop 15).take 19).all (p0 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hb:(w8.drop 34).all (p0 10)=true:=by decide +kernel
lemma Ia:w8.all (p0 10)=true:=k6 w8 (p0 10) 15 Gz (k7 w8 (p0 10) 15 19 Ha Hb)
lemma Id:z7.all (p0 11)=true:=n6 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 9150170671482912 8 z7 Ir Ia
lemma Jd:P7.all (p0 11)=true:=l5 Hu Id
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:(let inpw:=Qi;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:(let inpw:=Qj;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:(let inpw:=Qk;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:(let inpw:=Ql;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wf:(let inpw:=Qm;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wg:(let inpw:=Qn;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:(let inpw:=Qo;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:(let inpw:=Qp;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wj:(let inpw:=Qq;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:(let inpw:=Qr;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wl:(let inpw:=Qs;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:(let inpw:=Qt;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wn:(let inpw:=Qu;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:(let inpw:=Qv;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:(let inpw:=Qw;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wq:(let inpw:=Qx;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wr:(let inpw:=Qy;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ws:(let inpw:=Qz;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:(let inpw:=Ra;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:(let inpw:=Rb;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:(let inpw:=Rc;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:(let inpw:=Rd;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:(let inpw:=Re;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:(let inpw:=Rf;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:(let inpw:=Rg;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:(let inpw:=Rh;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:(let inpw:=Ri;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:(let inpw:=Rj;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:(let inpw:=Rk;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:(let inpw:=Rl;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:(let inpw:=Rm;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:(let inpw:=Rn;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:(let inpw:=Ro;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:(let inpw:=Rp;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:(let inpw:=Rq;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:(let inpw:=Rr;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:(let inpw:=Rs;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:(let inpw:=Rt;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:(let inpw:=Ru;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:(let inpw:=Rv;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:(let inpw:=Rw;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:(let inpw:=Rx;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:(let inpw:=Ry;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:(let inpw:=Rz;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:(let inpw:=Sa;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:(let inpw:=Sb;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:(let inpw:=Sc;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:(let inpw:=Sd;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:(let inpw:=Se;if U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !O 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 28679 F 3:=a8 vT a1 wG
lemma s1:H 29127 F 4:=a8 vU (G s0 a1) wH
lemma f5:H 117440967 F 4:=Z (M':=29127) (A':=F) [(13,14),(14,26),(13,25),(12,24),(7,8),(1,2)] (a2 (b4 t4)) s1
lemma u6:H 119275975 (B 4093) 6:=a8 vV (G (a7 4093 (a6 f5)) a1) wI
lemma El:H 63250104378 (B 2047) 6:=Z (M':=119275975) (A':=(B 4093)) [(8,20),(20,2),(2,26),(8,6),(8,18),(6,0),(26,35),(0,24),(24,34),(20,33),(2,31),(18,29),(8,28),(6,27),(6,5),(5,7),(2,19),(0,1),(2,4),(1,25),(0,3)] (a3 (b4 t4)) u6
lemma Em:H 63265308672 (B 2047) 6:=Z (M':=119275975) (A':=(B 4093)) [(8,20),(20,2),(2,26),(8,6),(2,18),(6,0),(26,35),(0,24),(24,34),(2,7),(0,19),(0,1),(20,33),(19,25),(18,31),(8,29),(7,28),(6,27),(2,23),(1,22),(0,21)] (a2 (b6 t4)) u6
lemma wQ:H 50163875886 (B 2047) 6:=Z (M':=119275975) (A':=(B 4093)) [(2,20),(8,6),(6,0),(26,18),(0,24),(24,35),(20,33),(2,32),(18,31),(8,29),(6,27),(6,5),(5,7),(0,1),(2,19),(1,25),(0,3)] (a3 (b6 t4)) u6
lemma En:H 67628433470 (B 2015) 9:=a8 vW (G (b7 (a2 (b5 t4)) El) (G (b7 (a3 (b5 t4)) Em) (G (b7 (a2 (b3 t4)) wQ) a1))) wJ
lemma wR:H 67628437438 (B 2015) 10:=a8 vX (G En a1) wK
lemma l4:H 143395 F 3:=a8 vY a1 wL
lemma tJ:H 1863680 F 3:=Z (M':=143395) (A':=F) [(5,1),(1,0),(0,20),(0,17),(5,19),(1,18),(0,14)] (a3 (b3 t4)) l4
lemma h5:H 1863687 F 5:=a8 oJ (G tJ a1) qX
lemma E0:H 184550091 F 5:=Z (M':=1863687) (A':=F) [(13,27),(14,25),(12,24),(14,9),(13,7),(12,6),(9,19),(7,20),(6,18),(1,3),(1,2)] (a2 (b4 t5)) h5
lemma Du:H 704645802 F 4:=Z (M':=29127) (A':=F) [(7,29),(13,27),(1,25),(1,6),(6,12),(1,11),(7,0),(6,9),(1,8),(0,14),(1,5),(1,2),(0,3)] (a3 (b4 t5)) s1
lemma u3:H 721423083 F 6:=a8 oK (G E0 (G Du a1)) qY
lemma I6:H 40812306470 F 6:=Z (M':=721423083) (A':=F) [(11,29),(29,35),(5,32),(11,31),(5,23),(23,6),(11,0),(5,24),(5,9),(6,3),(3,27),(11,20),(9,19),(5,17),(6,14),(5,7),(3,13),(0,1),(1,25),(0,2)] (a2 (b6 t5)) u3
lemma tK:H 53687299250 (B 4063) 6:=Z (M':=119275975) (A':=(B 4093)) [(8,35),(7,34),(6,31),(8,17),(6,16),(7,13),(17,2),(16,1),(13,0),(8,20),(6,19),(8,11),(7,18),(6,10),(2,26),(0,25),(2,5),(1,24),(0,4)] (a3 (b6 t5)) u6
lemma tL:H 53700406400 (B 4063) 6:=Z (M':=119275975) (A':=(B 4093)) [(8,6),(6,35),(7,34),(8,31),(6,26),(7,25),(6,23),(8,24),(7,22),(8,2),(6,1),(2,0),(1,20),(0,19),(8,17),(7,18),(6,16),(2,13),(1,11),(0,10)] (a2 (b5 t5)) u6
lemma tM:H 57996438966 (B 2015) 9:=a8 oL (G (a7 2015 (a6 I6)) (G (b7 (a3 (b5 t5)) tK) (G (b7 (a2 (b3 t5)) tL) a1))) qZ
lemma tN:H 391906752 F 6:=Z (M':=721423083) (A':=F) [(28,27),(27,26),(26,29),(5,1),(3,0),(0,22),(1,9),(9,20),(0,11),(5,19),(3,18),(1,10),(0,8)] (a3 (b3 t5)) u3
lemma tO:H 218103821 F 3:=Z (M':=143395) (A':=F) [(5,27),(0,26),(1,24),(5,3),(3,17),(1,12),(1,2),(0,13)] (a2 (b4 l8)) l4
lemma h8:H 218104653 F 5:=a8 oM (G tO a1) rA
lemma J0:H 352322901 F 5:=Z (M':=218104653) (A':=F) [(27,28),(9,10),(3,4)] (a3 (b4 l8)) h8
lemma tP:H 318768339 F 5:=Z (M':=1863687) (A':=F) [(13,28),(14,25),(12,24),(14,10),(13,7),(12,6),(10,19),(7,20),(6,18),(1,4),(1,2)] (a2 (b6 l8)) h5
lemma B4:H 391906775 (B 4093) 8:=a8 oN (G u6 (G (a7 4093 (a6 tN)) (G (a7 4093 (a6 J0)) (G (a7 4093 (a6 tP)) (G (a7 4093 (a6 f5)) a1))))) rB
lemma J1:H 63265546240 (B 2047) 8:=Z (M':=391906775) (A':=(B 4093)) [(20,2),(8,26),(8,18),(8,0),(26,35),(2,24),(24,34),(2,19),(6,1),(20,33),(19,25),(18,31),(1,10),(2,22),(1,4),(0,28),(10,29),(8,27),(7,23),(6,21),(4,17),(2,16),(1,15),(0,13)] (a3 (b6 l8)) B4
lemma J2:H 63250341946 (B 2047) 8:=Z (M':=391906775) (A':=(B 4093)) [(8,20),(8,2),(20,26),(2,6),(6,18),(18,0),(26,35),(0,24),(24,34),(8,33),(20,31),(2,29),(18,27),(8,22),(2,4),(6,28),(10,17),(8,16),(2,15),(6,13),(2,7),(4,19),(0,1),(2,5),(1,25),(0,3)] (a2 (b5 l8)) B4
lemma E1:H 50164064302 (B 2047) 8:=Z (M':=391906775) (A':=(B 4093)) [(8,2),(8,20),(20,26),(2,6),(6,35),(26,0),(26,18),(0,24),(24,33),(8,32),(20,31),(2,29),(18,27),(8,4),(4,22),(6,28),(10,17),(8,15),(4,14),(6,13),(4,7),(4,5),(0,1),(2,19),(1,25),(0,3)] (a3 (b5 l8)) B4
lemma tQ:H 67628691390 (B 2015) 12:=a8 oO (G wR (G tM (G (b7 (a2 (b3 l8)) J1) (G (b7 (a3 (b3 l8)) J2) (G (b7 (a2 (b4 m7)) E1) a1))))) rC
lemma tR:H 10905191040 F 3:=Z (M':=143395) (A':=F) [(5,13),(5,1),(17,33),(13,31),(1,27),(1,12),(5,25),(1,9),(0,7)] (a3 (b4 m7)) l4
lemma u4:H 28353496704 (B 3967) 6:=a8 oP (G (a7 3967 (a6 tR)) a1) rD
lemma tS:H 704817792 (B 4079) 6:=Z (M':=28353496704) (A':=(B 3967)) [(29,15),(29,31),(13,7),(17,33),(15,9),(13,27),(9,34),(9,11),(9,10),(7,28)] (a2 (b6 m7)) u4
lemma Dv:H 117440519 F 3:=Z (M':=28679) (A':=F) [(13,14),(14,26),(13,25),(12,24),(1,2)] (a3 (b6 m7)) s0
lemma tT:H 7635468295 (B 3807) 6:=a8 oQ (G (a7 3807 (a6 Dv)) a1) rE
lemma tU:H 771754926 (B 2031) 6:=Z (M':=7635468295) (A':=(B 3807)) [(29,32),(27,26),(26,20),(20,8),(2,7),(8,5),(11,30),(9,24),(8,18),(7,0),(5,31),(0,25),(2,19),(0,3)] (a2 (b5 m7)) tT
lemma E2:H 704815146 F 5:=Z (M':=1863687) (A':=F) [(18,20),(18,19),(20,29),(19,27),(18,25),(12,14),(14,17),(12,15),(0,2),(2,5),(0,3)] (a3 (b5 m7)) h5
lemma E3:H 637689894 F 5:=Z (M':=1863687) (A':=F) [(18,20),(18,19),(20,29),(19,26),(18,25),(12,17),(0,5)] (a2 (b3 m7)) h5
lemma Dw:H 771943342 (B 2031) 9:=a8 oR (G (b7 (a3 (b3 m7)) tS) (G tU (G (a7 2031 (a6 E2)) (G (a7 2031 (a6 E3)) a1)))) rF
lemma tV:H 20406153216 F 4:=Z (M':=29127) (A':=F) [(8,6),(6,14),(12,13),(13,2),(14,34),(13,0),(12,1),(8,31),(7,30),(6,22),(2,19),(1,18),(0,16)] (a2 (b4 t6)) s1
lemma tW:H 20406154432 (B 3039) 6:=a8 oS (G (a7 3039 (a6 tV)) a1) rG
lemma tX:H 50163875886 (B 2046) 6:=Z (M':=20406154432) (A':=(B 3039)) [(31,35),(31,13),(19,33),(19,30),(13,12),(7,32),(19,29),(18,27),(6,26),(13,25),(12,5),(7,3),(7,2),(6,1),(5,34),(3,22),(2,10),(1,16)] (a3 (b4 t6)) tW
lemma tY:H 318844928 F 3:=Z (M':=28679) (A':=F) [(13,14),(13,1),(14,28),(13,0),(12,2),(2,25),(1,24),(0,16)] (a2 (b6 t6)) s0
lemma J3:H 20719939584 (B 4091) 5:=a8 oT (G (a7 4091 (a6 tY)) a1) rH
lemma tZ:H 40802344998 (B 4094) 5:=Z (M':=20719939584) (A':=(B 4091)) [(31,35),(31,34),(30,32),(17,14),(14,5),(17,25),(14,24),(5,28),(2,1),(5,13),(2,12),(1,16)] (a3 (b6 t6)) J3
lemma uA:H 10907811840 F 3:=Z (M':=28679) (A':=F) [(12,0),(12,13),(0,1),(1,14),(0,2),(14,33),(13,31),(12,27),(2,25),(1,21),(0,19)] (a2 (b5 t6)) s0
lemma B5:H 28360310784 (B 3583) 5:=a8 oU (G (a7 3583 (a6 uA)) a1) rI
lemma uB:H 45097328682 (B 4094) 5:=Z (M':=28360310784) (A':=(B 3583)) [(28,35),(28,34),(28,17),(22,15),(17,13),(22,5),(15,1),(17,25),(15,19),(13,31),(5,27),(3,21),(1,33)] (a3 (b5 t6)) B5
lemma J4:H 50164064302 (B 2046) 9:=a8 oV (G tX (G (b7 (a2 (b3 t6)) tZ) (G (a7 2046 (a6 E2)) (G (b7 (a3 (b3 t6)) uB) (G (a7 2046 (a6 E3)) a1))))) rJ
lemma Dx:H 63265546240 (B 2039) 9:=Z (M':=50164064302) (A':=(B 2046)) [(32,34),(26,28),(5,2),(2,1),(1,14),(14,23),(5,22),(3,21),(2,19),(1,16)] (a2 (b4 t7)) J4
lemma uC:H 289670208 F 3:=Z (M':=143395) (A':=F) [(13,1),(1,17),(17,28),(13,24),(1,22),(1,12),(5,18),(1,10),(0,6)] (a3 (b4 t7)) l4
lemma B6:H 323749056 (B 3071) 6:=a8 oW (G (a7 3071 (a6 uC)) a1) rK
lemma uD:H 318846144 (B 3071) 6:=Z (M':=323749056) (A':=(B 3071)) [(24,25),(13,12),(16,22),(13,18),(12,19),(6,7)] (a2 (b6 t7)) B6
lemma v9:H 117469191 F 5:=a8 oX (G s0 a1) rL
lemma E4:H 323825664 F 5:=Z (M':=117469191) (A':=F) [(26,28),(24,25),(12,13),(13,2),(14,22),(13,0),(12,1),(2,19),(1,18),(0,16)] (a3 (b6 t7)) v9
lemma Dy:H 159783 F 4:=a8 oY (G l4 a1) rM
lemma uE:H 289739840 F 4:=Z (M':=159783) (A':=F) [(13,17),(17,28),(1,14),(14,24),(13,22),(1,2),(1,12),(5,18),(2,16),(1,10),(0,6)] (a2 (b5 t7)) Dy
lemma uF:H 306783360 F 4:=Z (M':=159783) (A':=F) [(1,14),(13,2),(2,28),(2,17),(14,25),(13,5),(1,22),(1,12),(5,19),(2,16),(1,10),(0,7)] (a3 (b5 t7)) Dy
lemma u5:H 323826880 (B 3071) 8:=a8 oZ (G uD (G B6 (G (a7 3071 (a6 E4)) (G (a7 3071 (a6 uE)) (G (a7 3071 (a6 uF)) a1))))) rN
lemma J5:H 855846963 (B 4091) 8:=Z (M':=323826880) (A':=(B 3071)) [(7,19),(19,29),(19,17),(17,10),(13,28),(10,22),(10,4),(7,1),(5,0),(5,6),(4,12),(1,24),(0,18)] (a2 (b3 t7)) u5
lemma Dz:H 22900901205 (B 3071) 6:=a8 pA (G (a7 3071 (a6 J0)) a1) rO
lemma uG:H 63250108032 (B 4093) 6:=Z (M':=22900901205) (A':=(B 3071)) [(8,2),(32,35),(8,33),(8,30),(8,6),(8,0),(26,31),(6,24),(24,29),(2,34),(2,4),(8,27),(0,28),(6,25),(4,11),(2,9),(0,7)] (a3 (b3 t7)) Dz
lemma uH:H 771754926 (B 2047) 6:=Z (M':=119275975) (A':=(B 4093)) [(26,20),(8,29),(20,27),(2,11),(8,9),(11,6),(9,24),(8,18),(6,0),(6,5),(5,7),(0,25),(2,19),(0,3)] (a2 (b4 t8)) u6
lemma uI:H 905973174 (B 2047) 6:=Z (M':=119275975) (A':=(B 4093)) [(26,20),(8,29),(20,28),(2,11),(8,10),(11,6),(10,24),(8,18),(6,0),(6,5),(5,7),(0,25),(2,19),(0,4)] (a3 (b4 t8)) u6
lemma uJ:H 67612184510 (B 2045) 9:=a8 pB (G (b7 (a2 (b6 t8)) uG) (G (b7 (a3 (b6 t8)) uH) (G (b7 (a2 (b5 t8)) uI) a1))) rP
lemma uK:H 32715573120 (B 4093) 6:=Z (M':=22900901205) (A':=(B 3071)) [(2,26),(26,33),(6,0),(26,30),(2,24),(24,31),(2,4),(8,34),(0,28),(6,27),(4,25),(2,9),(0,7)] (a3 (b5 t8)) Dz
lemma B7:H 234939264 F 5:=Z (M':=218104653) (A':=F) [(24,25),(3,2),(2,0),(0,6),(6,15),(3,14),(2,13),(0,7)] (a2 (b3 t8)) h8
lemma uL:H 369190272 F 5:=Z (M':=218104653) (A':=F) [(27,28),(24,25),(3,2),(3,0),(2,9),(9,16),(0,6),(6,14),(3,13),(2,10),(0,7)] (a3 (b3 t8)) h8
lemma uM:H 32715696000 (B 3837) 8:=a8 pC (G (b7 (a2 (b4 t9)) uK) (G (a7 3837 (a6 B7)) (G (a7 3837 (a6 uL)) a1))) rQ
lemma uN:H 63250345600 (B 2045) 8:=Z (M':=32715696000) (A':=(B 3837)) [(32,35),(26,29),(14,17),(8,11)] (a3 (b4 t9)) uM
lemma uO:H 906194358 (B 2047) 8:=Z (M':=391906775) (A':=(B 4093)) [(0,18),(6,24),(24,29),(6,16),(17,14),(18,13),(17,10),(16,4),(14,22),(13,28),(6,8),(10,2),(8,20),(0,26),(6,11),(0,7),(4,1),(2,19),(1,25),(0,5)] (a2 (b6 t9)) B4
lemma uQ:H 771943342 (B 2047) 8:=Z (M':=391906775) (A':=(B 4093)) [(6,29),(6,18),(0,24),(24,27),(6,17),(17,15),(6,14),(18,13),(17,10),(15,4),(14,22),(13,28),(10,8),(10,11),(6,2),(8,20),(4,26),(6,9),(4,7),(4,5),(0,1),(2,19),(1,25),(0,3)] (a3 (b6 t9)) B4
lemma uR:H 67612438462 (B 2045) 11:=a8 pD (G uJ (G uN (G (b7 (a2 (b5 t9)) uO) (G (b7 (a3 (b5 t9)) uQ) a1)))) rR
lemma uS:H 67628691390 (B 2045) 12:=a8 pE (G uR a1) rS
lemma uT:H 184550091 (B 3583) 6:=Z (M':=323749056) (A':=(B 3071)) [(27,28),(9,3),(9,1),(9,0),(9,10),(3,22),(1,19),(0,18)] (a2 (b3 t9)) B6
lemma uU:H 234881934 (B 3583) 5:=Z (M':=28360310784) (A':=(B 3583)) [(26,8),(26,7),(26,28),(3,2),(9,33),(8,34),(7,31),(3,21),(2,22),(1,19)] (a3 (b3 t9)) B5
lemma uV:H 251659215 (B 3581) 8:=a8 pF (G (b7 (a2 (b4 u0)) uT) (G (a7 3581 (a6 h8)) (G (b7 (a3 (b4 u0)) uU) a1))) rT
lemma uW:H 45812981760 (B 2043) 8:=Z (M':=251659215) (A':=(B 3581)) [(8,2),(2,26),(8,6),(26,35),(6,24),(24,33),(6,1),(1,25),(2,9),(1,3),(0,27),(9,31),(8,29),(7,23),(6,21),(3,19),(2,17),(1,15),(0,13)] (a2 (b6 u0)) uV
lemma uX:H 10905190410 F 3:=Z (M':=28679) (A':=F) [(12,0),(12,13),(0,33),(13,31),(12,27),(0,14),(1,25),(1,2),(0,3)] (a3 (b6 u0)) s0
lemma Ea:H 50163875886 (B 1791) 7:=a8 pG (G (a7 1791 (a6 uX)) a1) rU
lemma uY:H 54526156850 F 6:=Z (M':=721423083) (A':=F) [(11,29),(29,6),(5,0),(6,35),(0,24),(24,34),(5,9),(6,3),(3,27),(11,31),(9,28),(5,17),(6,16),(5,7),(0,1),(3,13),(1,25),(0,4)] (a2 (b5 u0)) u3
lemma Eb:H 54539264000 F 6:=Z (M':=721423083) (A':=F) [(11,29),(29,6),(6,0),(0,35),(5,24),(24,34),(6,1),(5,25),(1,9),(1,3),(0,27),(11,31),(9,28),(7,23),(6,22),(5,19),(3,17),(1,16),(0,13)] (a3 (b5 u0)) u3
lemma uZ:H 58902405174 (B 2015) 9:=a8 pH (G (a7 2015 (a6 uY)) (G (a7 2015 (a6 Eb)) (G (a7 2015 (a6 I6)) a1))) rV
lemma vA:H 798723 F 3:=Z (M':=143395) (A':=F) [(17,19),(5,18),(1,12)] (a2 (b3 u0)) l4
lemma E5:H 2928651 F 4:=a8 pI (G vA a1) rW
lemma E6:H 3993615 F 6:=a8 pJ (G h5 (G E5 a1)) rX
lemma vB:H 6123543 F 6:=Z (M':=3993615) (A':=F) [(21,22),(15,16),(3,4)] (a3 (b3 u0)) E6
lemma Ec:H 7518056455 F 6:=Z (M':=721423083) (A':=F) [(5,29),(29,32),(5,31),(11,30),(11,20),(20,0),(11,24),(5,6),(0,3),(6,27),(5,9),(11,19),(9,18),(0,14),(6,13),(5,12),(3,2),(2,1),(1,25),(0,7)] (a2 (b4 u2)) u3
lemma vC:H 23628177408 F 4:=Z (M':=29127) (A':=F) [(8,7),(7,6),(6,14),(14,12),(13,2),(14,1),(13,0),(12,34),(8,32),(7,31),(6,22),(2,20),(1,19),(0,16)] (a3 (b4 u2)) s1
lemma vD:H 20401172499 F 4:=Z (M':=29127) (A':=F) [(8,7),(7,6),(6,14),(14,34),(8,31),(7,30),(6,16),(2,4)] (a2 (b6 u2)) s1
lemma Ed:H 24702185495 F 7:=a8 pK (G vB (G Ec (G vC (G vD a1)))) rY
lemma vE:H 57996435510 F 7:=Z (M':=24702185495) (A':=F) [(30,35),(18,23),(12,17),(0,5)] (a3 (b6 u2)) Ed
lemma vF:H 1864135 F 6:=Z (M':=721423083) (A':=F) [(19,18),(19,14),(20,0),(19,24),(18,6),(14,3),(6,27),(6,13),(9,12),(0,29),(6,11),(5,8),(3,2),(2,1),(1,25),(0,7)] (a2 (b5 u2)) u3
lemma J6:H 62415 F 5:=a8 pL (G s1 a1) rZ
lemma vG:H 3994575 F 7:=a8 pM (G E6 (G vF (G J6 a1))) sB
lemma vH:H 49404370990 F 7:=Z (M':=3994575) (A':=F) [(6,9),(9,8),(8,7),(7,18),(18,35),(6,12),(12,33),(9,32),(8,31),(7,23),(6,17),(0,5)] (a3 (b5 u2)) vG
lemma Ee:H 66588500030 F 8:=a8 pN (G vE (G vH a1)) sC
lemma vI:H 63265546240 (B 2031) 9:=Z (M':=771943342) (A':=(B 2031)) [(11,8),(11,9),(9,7),(8,26),(26,35),(7,5),(5,2),(2,1),(1,14),(14,34),(11,33),(9,31),(8,28),(7,23),(5,22),(3,21),(2,19),(1,16)] (a2 (b3 u2)) Dw
lemma vJ:H 47256354816 (B 1535) 7:=a8 pO a1 sD
lemma vK:H 7518027783 (B 4039) 7:=a8 pP a1 sE
lemma vL:H 54525952050 (B 1023) 7:=Z (M':=7518027783) (A':=(B 4039)) [(30,18),(18,35),(18,0),(30,34),(0,32),(0,20),(18,2),(20,29),(0,28),(18,25),(2,31),(0,19),(2,5),(0,4)] (a3 (b3 u2)) vK
lemma jB:H 715825152 F 5:=Z (M':=1863687) (A':=F) [(18,20),(19,0),(20,29),(19,1),(18,27),(1,12),(0,14),(14,25),(12,23),(2,21),(1,17),(0,15)] (a2 (b4 p3)) h5
lemma A6:H 238608384 F 5:=Z (M':=1863687) (A':=F) [(20,18),(19,2),(20,0),(19,1),(18,27),(0,14),(14,12),(12,26),(2,25),(1,21),(0,15)] (a3 (b4 p3)) h5
lemma jC:H 783999022 F 7:=a8 bT (G jB (G E2 (G E3 (G A6 a1)))) fD
lemma jD:H 920346678 F 7:=Z (M':=783999022) (A':=F) [(27,28),(21,22),(15,16),(3,4)] (a2 (b6 p3)) jC
lemma jE:H 58902405174 F 8:=a8 bU (G jD (G Eb (G I6 a1))) fE
lemma jF:H 67628433470 (B 2047) 8:=a8 bV (G Em (G El a1)) fF
lemma Pd:Y 67628687422 (B 2046) 11 []:=e0 Ue (G J4 a1) Na
lemma Pe:Y 67628687422 (B 2039) 11 [63]:=e0 Uf (G Dx a1) Nb
lemma Pf:Y 67628687422 (B 1919) 11 [16515072,63]:=e0 Ug (G (b7 (a3 (b6 p3)) E1) a1) Nc
lemma Pg:Y 67628687422 (B 2043) 11 [2181570690,16515072,63]:=e0 Uh (G uW a1) Nd
lemma Ph:Y 67628687422 (B 1759) 11 [258048,2181570690,16515072,63]:=e0 Ui (G (b7 (a2 (b5 p3)) Ea) a1) Nf
lemma Pi:Y 67628687422 (B 2015) 11 [4363141380,258048,2181570690,16515072,63]:=e0 Uj (G (b7 (a3 (b3 l8)) J2) (G (b7 (a2 (b3 l8)) J1) (G En (G (b7 (a2 (b4 m7)) E1) (G uZ (G (a7 2015 (a6 Ee)) a1)))))) Ng
lemma Pj:Y 67628687422 (B 2015) 11 [258048,2181570690,16515072,63]:=e3 4363141380 (a3 (b5 p3)) Ph Pi
lemma Pk:Y 67628687422 (B 2031) 11 [67645734912,258048,2181570690,16515072,63]:=e0 Uk (G vI a1) Nh
lemma Pl:Y 67628687422 (B 1535) 11 [1056964608,67645734912,258048,2181570690,16515072,63]:=e0 Ul (G vJ a1) Ni
lemma Pm:Y 67628687422 (B 1791) 11 [8726282760,1056964608,67645734912,258048,2181570690,16515072,63]:=e0 Um (G Ea a1) Nj
lemma Ji:Y 67628687422 (B 1023) 11 [4363141380,8726282760,1056964608,67645734912,258048,2181570690,16515072,63]:=e0 Lq (G vL a1) Iz
lemma Jj:Y 67628687422 (B 2047) 11 [17452565520,4363141380,8726282760,1056964608,67645734912,258048,2181570690,16515072,63]:=e0 Lr (G E1 (G J2 (G J1 (G (a7 2047 (a6 jE)) (G jF a1))))) Ja
lemma Jk:Y 67628687422 (B 2047) 11 [4363141380,8726282760,1056964608,67645734912,258048,2181570690,16515072,63]:=e3 17452565520 (a2 (b3 p3)) Ji Jj
lemma Jl:Y 67628687422 (B 2047) 11 [8726282760,1056964608,67645734912,258048,2181570690,16515072,63]:=e3 4363141380 (a3 (b3 p3)) Pm Jk
lemma Jm:Y 67628687422 (B 2047) 11 [1056964608,67645734912,258048,2181570690,16515072,63]:=e3 8726282760 (a2 (b4 p4)) Pl Jl
lemma Jn:Y 67628687422 (B 2047) 11 [67645734912,258048,2181570690,16515072,63]:=e3 1056964608 (a3 (b4 p4)) Pk Jm
lemma Jo:Y 67628687422 (B 2047) 11 [258048,2181570690,16515072,63]:=e3 67645734912 (a2 (b6 p4)) Pj Jn
lemma Jp:Y 67628687422 (B 2047) 11 [2181570690,16515072,63]:=e3 258048 (a3 (b6 p4)) Pg Jo
lemma Jq:Y 67628687422 (B 2047) 11 [16515072,63]:=e3 2181570690 (a2 (b5 p4)) Pf Jp
lemma Jr:Y 67628687422 (B 2047) 11 [63]:=e3 16515072 (a3 (b5 p4)) Pe Jq
lemma Js:Y 67628687422 (B 2047) 11 []:=e3 63 (a2 (b3 p4)) Pd Jr
lemma jG:H 67628687422 (B 2047) 11:=y2 Js
lemma D3:H 11998593024 F 5:=Z (M':=1863687) (A':=F) [(19,20),(18,13),(19,14),(18,12),(18,1),(20,33),(19,2),(18,0),(14,31),(13,30),(12,27),(2,25),(1,24),(0,21)] (a3 (b3 p4)) h5
lemma Bj:H 11995754496 F 5:=Z (M':=1863687) (A':=F) [(19,18),(18,20),(13,14),(20,33),(19,31),(18,30),(13,1),(14,27),(13,0),(12,2),(2,25),(1,24),(0,15)] (a2 (b4 p5)) h5
lemma jH:H 10905231360 F 3:=Z (M':=143395) (A':=F) [(5,13),(17,33),(13,12),(13,0),(12,31),(5,27),(1,25),(0,15)] (a3 (b4 p5)) l4
lemma jI:H 9817030656 F 3:=Z (M':=143395) (A':=F) [(5,13),(5,1),(1,12),(17,33),(13,30),(12,27),(5,24),(1,21),(0,18)] (a2 (b6 p5)) l4
lemma Bk:H 11998638080 (B 3039) 7:=a8 bW (G (a7 3039 (a6 D3)) (G (a7 3039 (a6 Bj)) (G (a7 3039 (a6 jH)) (G (a7 3039 (a6 jI)) a1)))) fG
lemma jJ:H 184595147 (B 4093) 7:=Z (M':=11998638080) (A':=(B 3039)) [(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] (a3 (b6 p5)) Bk
lemma jK:H 117469632 F 4:=Z (M':=29127) (A':=F) [(13,12),(13,14),(14,1),(13,0),(12,2),(7,6),(6,8),(2,26),(1,25),(0,24)] (a2 (b5 p5)) s1
lemma A7:H 117469639 F 6:=a8 bX (G v9 (G jK (G f5 (G s1 a1)))) fH
lemma H2:H 184595136 F 5:=Z (M':=1863687) (A':=F) [(13,27),(12,25),(14,24),(14,1),(14,15),(13,0),(12,2),(2,19),(1,18),(0,20),(2,9),(1,7),(0,6)] (a3 (b5 p5)) h5
lemma x7:H 251720655 (B 4093) 9:=a8 bY (G jJ (G (a7 4093 (a6 A7)) (G (a7 4093 (a6 J6)) (G (a7 4093 (a6 B7)) (G (a7 4093 (a6 E0)) (G (a7 4093 (a6 H2)) (G (a7 4093 (a6 h8)) a1))))))) fI
lemma jL:H 29451202560 (B 4063) 9:=Z (M':=251720655) (A':=(B 4093)) [(8,9),(9,7),(8,6),(7,26),(26,34),(6,2),(2,1),(1,0),(0,14),(14,33),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] (a2 (b3 p5)) x7
lemma Bl:H 255652815 (B 4093) 10:=a8 bZ (G x7 a1) fJ
lemma jM:H 392000983 (B 4093) 10:=Z (M':=255652815) (A':=(B 4093)) [(27,28),(21,22),(15,16),(9,10),(3,4)] (a3 (b3 p5)) Bl
lemma H3:H 25088062935 (B 4093) 11:=a8 cA (G jM a1) fK
lemma A8:H 221511693 F 5:=Z (M':=218104653) (A':=F) [(9,21),(8,20),(6,18)] (a2 (b4 p6)) h8
lemma m0:H 255590415 F 6:=a8 cB (G A8 a1) fL
lemma Bm:H 234939278 F 6:=Z (M':=255590415) (A':=F) [(0,18),(24,15),(18,13),(18,8),(15,3),(14,21),(13,27),(9,2),(8,20),(0,26),(3,1),(2,19),(1,25),(0,7)] (a3 (b4 p6)) m0
lemma H4:H 187478016 F 5:=Z (M':=117469191) (A':=F) [(26,27),(24,25),(12,13),(13,2),(14,21),(13,0),(12,1),(2,19),(1,18),(0,15)] (a2 (b6 p6)) v9
lemma jN:H 426086400 F 4:=Z (M':=2928651) (A':=F) [(18,0),(0,19),(0,1),(19,28),(18,13),(0,21),(12,3),(13,27),(12,15),(3,24),(1,22),(0,16)] (a3 (b6 p6)) E5
lemma jO:H 436314112 F 3:=Z (M':=143395) (A':=F) [(5,1),(1,28),(1,17),(0,12),(12,27),(5,25),(1,16),(0,15)] (a2 (b5 p6)) l4
lemma jP:H 460173312 (B 4091) 6:=a8 cC (G (a7 4091 (a6 H4)) (G (a7 4091 (a6 E4)) (G (a7 4091 (a6 jN)) (G (a7 4091 (a6 jO)) a1)))) fM
lemma jQ:H 251719695 (B 4094) 6:=Z (M':=460173312) (A':=(B 4091)) [(26,28),(26,27),(24,25),(14,3),(3,2),(3,1),(3,0),(2,22),(14,21),(0,18),(1,19),(3,16),(2,15),(1,12),(0,13)] (a3 (b5 p6)) jP
lemma H5:H 184594443 F 5:=Z (M':=117469191) (A':=F) [(26,27),(14,15),(2,3)] (a2 (b3 p6)) v9
lemma jR:H 45771 (B 4094) 5:=Z (M':=28360310784) (A':=(B 3583)) [(13,12),(12,9),(15,7),(12,6),(9,3),(3,1),(15,0),(15,19),(13,31),(12,25),(9,22),(7,34),(6,28),(3,21),(1,33),(0,27)] (a3 (b3 p6)) B5
lemma jS:H 117440967 (B 4094) 5:=Z (M':=20719939584) (A':=(B 4091)) [(26,8),(26,6),(26,28),(24,25),(1,0),(8,34),(7,30),(6,31),(2,16),(1,12),(0,13)] (a2 (b4 p7)) J3
lemma jT:H 29127 (B 4094) 5:=Z (M':=20719939584) (A':=(B 4091)) [(14,8),(8,7),(14,6),(14,1),(1,0),(14,24),(0,28),(2,25),(8,30),(7,34),(6,31),(2,12),(1,16),(0,13)] (a3 (b4 p7)) J3
lemma v7:H 251720655 (B 4094) 9:=a8 cD (G (a7 4094 (a6 Bm)) (G jQ (G (a7 4094 (a6 H5)) (G jR (G (a7 4094 (a6 v9)) (G (a7 4094 (a6 h8)) (G jS (G (a7 4094 (a6 E0)) (G jT a1))))))))) fN
lemma jU:H 385971671 (B 4094) 9:=Z (M':=251720655) (A':=(B 4094)) [(27,28),(15,16),(9,10),(3,4)] (a2 (b6 p7)) v7
lemma Bn:H 33806219231 (B 4094) 11:=a8 cE (G jU (G v7 a1)) fO
lemma D4:H 33814345695 (B 4094) 12:=a8 cF (G Bn a1) fP
lemma jV:H 318846163 (B 3071) 8:=Z (M':=323826880) (A':=(B 3071)) [(4,22),(1,19),(0,18)] (a3 (b6 p7)) u5
lemma Bo:H 11995754507 (B 3583) 8:=Z (M':=323826880) (A':=(B 3071)) [(10,7),(7,6),(6,33),(6,28),(10,31),(7,30),(6,27),(15,16),(10,3),(7,1),(6,0),(3,22),(1,19),(0,18)] (a2 (b5 p7)) u5
lemma D5:H 11998638080 (B 3583) 8:=Z (M':=323826880) (A':=(B 3071)) [(10,33),(10,28),(7,31),(7,22),(6,30),(6,16),(10,27),(7,21),(6,15)] (a3 (b5 p7)) u5
lemma jW:H 704817792 F 5:=Z (M':=218104653) (A':=F) [(26,29),(24,25),(3,0),(2,8),(8,17),(0,6),(6,15),(3,13),(2,11),(0,7)] (a2 (b3 p7)) h8
lemma jX:H 771943342 F 7:=a8 cG (G B7 (G E2 (G E3 (G jW a1)))) fQ
lemma jY:H 255591375 F 7:=Z (M':=771943342) (A':=F) [(13,7),(24,1),(24,25),(1,8),(14,2),(13,26),(2,21),(1,20),(14,19),(13,18),(8,6),(2,17),(8,11),(7,5),(6,29),(5,0),(1,15),(2,9),(1,3),(0,27)] (a3 (b3 p7)) jX
lemma H6:H 255651840 (B 4091) 8:=Z (M':=323826880) (A':=(B 3071)) [(27,13),(7,26),(7,12),(19,24),(7,21),(7,16),(6,10),(13,28),(12,22),(10,20),(7,15),(6,14)] (a2 (b4 p8)) u5
lemma jZ:H 5857280 F 3:=Z (M':=28679) (A':=F) [(14,12),(13,2),(14,1),(13,0),(12,22),(2,20),(1,19),(0,16)] (a3 (b4 p8)) s0
lemma kA:H 23628177408 (B 3711) 7:=a8 cH (G (a7 3711 (a6 jZ)) a1) fR
lemma kB:H 117440967 (B 3775) 7:=Z (M':=23628177408) (A':=(B 3711)) [(26,20),(25,22),(24,19),(22,8),(20,7),(19,6),(2,1),(8,32),(7,34),(6,31),(2,14),(1,16),(0,13)] (a2 (b6 p8)) kA
lemma kC:H 187433664 F 5:=Z (M':=1863687) (A':=F) [(13,12),(12,1),(1,27),(14,25),(13,24),(12,21),(2,19),(1,20),(0,18),(2,9),(1,7),(0,6)] (a3 (b6 p8)) h5
lemma kD:H 187478720 (B 3965) 7:=a8 cI (G (a7 3965 (a6 H2)) (G (a7 3965 (a6 kC)) a1)) fS
lemma kE:H 119304199 (B 3831) 7:=Z (M':=187478720) (A':=(B 3965)) [(26,13),(20,7),(15,14),(14,25),(13,27),(12,24),(9,2),(7,1),(6,0),(2,19),(1,21),(0,18)] (a2 (b5 p8)) kD
lemma Bp:H 255651840 (B 3839) 7:=Z (M':=11998638080) (A':=(B 3039)) [(26,20),(20,14),(26,31),(20,30),(19,24),(14,33),(13,27),(12,21)] (a3 (b5 p8)) Bk
lemma H7:H 119304192 F 5:=Z (M':=1863687) (A':=F) [(0,2),(18,20),(12,14),(2,26),(1,25),(0,24)] (a2 (b3 p8)) h5
lemma kF:H 3727360 F 3:=Z (M':=28679) (A':=F) [(14,12),(13,2),(14,1),(13,0),(12,21),(2,20),(1,19),(0,15)] (a3 (b3 p8)) s0
lemma Bq:H 3727374 (B 3839) 5:=a8 cJ (G (a7 3839 (a6 kF)) a1) fT
lemma kG:H 255651855 (B 3831) 9:=a8 cK (G kE (G (b7 (a2 (b4 p9)) Bp) (G (a7 3831 (a6 A6)) (G (a7 3831 (a6 H7)) (G (a7 3831 (a6 A8)) (G (b7 (a3 (b4 p9)) Bq) (G (a7 3831 (a6 h5)) a1))))))) fU
lemma kH:H 1864135 (B 3965) 7:=a8 cL (G (a7 3965 (a6 s0)) a1) fV
lemma kI:H 255591360 (B 3823) 7:=Z (M':=1864135) (A':=(B 3965)) [(13,7),(7,1),(1,14),(19,2),(8,20),(14,27),(13,26),(7,25),(7,12),(8,6),(7,0),(6,18),(2,24),(1,21),(0,9)] (a2 (b6 p9)) kH
lemma kJ:H 302064768 F 3:=Z (M':=143395) (A':=F) [(13,28),(13,17),(13,5),(1,25),(1,12),(5,16),(1,10),(0,7)] (a3 (b6 p9)) l4
lemma Br:H 369190272 (B 3965) 6:=a8 cM (G (a7 3965 (a6 kJ)) a1) fW
lemma kK:H 374957440 (B 3965) 7:=a8 cN (G Br a1) fX
lemma kL:H 251659215 (B 3823) 7:=Z (M':=374957440) (A':=(B 3965)) [(27,13),(13,7),(13,19),(13,25),(13,24),(7,9),(19,6),(9,2),(13,1),(2,0),(9,14),(7,20),(6,26),(3,16),(2,10),(1,22),(0,28)] (a2 (b5 p9)) kK
lemma kM:H 117440967 (B 4030) 5:=a8 cO (G (a7 4030 (a6 Dv)) a1) fY
lemma kN:H 119275975 (B 4030) 6:=a8 cP (G kM a1) fZ
lemma kO:H 119275975 (B 3823) 6:=Z (M':=119275975) (A':=(B 4030)) [(18,20),(6,8),(2,24),(1,25),(0,26)] (a3 (b5 p9)) kN
lemma Bs:H 221511693 (B 4079) 6:=Z (M':=28353496704) (A':=(B 3967)) [(26,24),(26,21),(24,20),(26,31),(24,18),(24,25),(21,10),(20,34),(18,28),(10,3),(3,2),(7,0),(3,9),(2,33),(0,27)] (a2 (b3 p9)) u4
lemma kP:H 255591375 (B 3823) 9:=a8 cQ (G kI (G kL (G kO (G (b7 (a3 (b3 p9)) Bs) a1)))) gA
lemma kQ:H 9814671369 F 3:=Z (M':=143395) (A':=F) [(5,13),(5,1),(17,33),(13,30),(1,27),(5,24),(1,12),(1,3)] (a2 (b4 m5)) l4
lemma kR:H 27262976025 (B 2559) 7:=a8 cR (G (a7 2559 (a6 kQ)) a1) gB
lemma kS:H 234939264 (B 3327) 7:=Z (M':=27262976025) (A':=(B 2559)) [(26,25),(25,15),(26,14),(26,28),(25,24),(24,13),(15,3),(14,4),(13,0),(4,33),(3,34),(0,30),(4,9),(3,8),(0,7)] (a3 (b4 m5)) kR
lemma kT:H 218157901 F 6:=Z (M':=255590415) (A':=F) [(18,15),(18,12),(14,9),(18,8),(15,1),(14,19),(12,25),(9,2),(8,20),(1,26),(2,21),(1,6),(0,27)] (a2 (b6 m5)) m0
lemma kU:H 218157069 F 4:=Z (M':=2928651) (A':=F) [(18,12),(12,27),(0,26),(18,24),(12,21),(0,3),(0,14),(12,15),(3,19),(1,2),(0,13)] (a3 (b6 m5)) E5
lemma D6:H 251720655 F 8:=a8 cS (G kT (G A7 (G Bm (G H5 (G J6 (G v9 (G h8 (G H2 (G E0 (G B7 (G kU a1))))))))))) gC
lemma Bt:H 221564941 F 6:=Z (M':=255590415) (A':=F) [(18,26),(15,1),(14,19),(1,25),(2,21),(1,12),(0,27)] (a2 (b5 m5)) m0
lemma Pn:Y 255652815 (B 3711) 10 []:=e0 Un (G (a7 3711 (a6 jY)) a1) Nk
lemma Po:Y 255652815 (B 3835) 10 [2181570690]:=e0 Uo (G (b7 (a3 (b5 m5)) H6) a1) Nl
lemma Pp:Y 255652815 (B 3837) 10 [258048,2181570690]:=e0 Up (G (b7 (a2 (b3 m5)) x7) a1) Nm
lemma Pq:Y 255652815 (B 3838) 10 [4032,258048,2181570690]:=e0 Uq (G (b7 (a3 (b3 m5)) v7) a1) Nn
lemma Pr:Y 255652815 (B 3775) 10 [63,4032,258048,2181570690]:=e0 Ur (G kB a1) No
lemma Ps:Y 255652815 (B 3831) 10 [1090785345,63,4032,258048,2181570690]:=e0 Us (G kG a1) Np
lemma Pt:Y 255652815 (B 3823) 10 [16515072,1090785345,63,4032,258048,2181570690]:=e0 Ut (G kP a1) Nq
lemma Pu:Y 255652815 (B 3327) 10 [1056964608,16515072,1090785345,63,4032,258048,2181570690]:=e0 Uu (G kS a1) Nr
lemma Pv:Y 255652815 (B 3839) 10 [8726282760,1056964608,16515072,1090785345,63,4032,258048,2181570690]:=e0 Uv (G Bp (G (a7 3839 (a6 D6)) (G (a7 3839 (a6 B7)) (G (a7 3839 (a6 h5)) (G (a7 3839 (a6 h8)) (G (a7 3839 (a6 A6)) (G (a7 3839 (a6 H7)) (G (a7 3839 (a6 Bt)) (G Bq a1))))))))) Ns
lemma Pw:Y 255652815 (B 3839) 10 [1056964608,16515072,1090785345,63,4032,258048,2181570690]:=e3 8726282760 (a2 (b4 q0)) Pu Pv
lemma Jt:Y 255652815 (B 3839) 10 [16515072,1090785345,63,4032,258048,2181570690]:=e3 1056964608 (a3 (b4 q0)) Pt Pw
lemma Ju:Y 255652815 (B 3839) 10 [1090785345,63,4032,258048,2181570690]:=e3 16515072 (a2 (b6 q0)) Ps Jt
lemma Jv:Y 255652815 (B 3839) 10 [63,4032,258048,2181570690]:=e3 1090785345 (a3 (b6 q0)) Pr Ju
lemma Jw:Y 255652815 (B 3839) 10 [4032,258048,2181570690]:=e3 63 (a2 (b5 q0)) Pq Jv
lemma Jx:Y 255652815 (B 3839) 10 [258048,2181570690]:=e3 4032 (a3 (b5 q0)) Pp Jw
lemma Jy:Y 255652815 (B 3839) 10 [2181570690]:=e3 258048 (a2 (b3 q0)) Po Jx
lemma Jz:Y 255652815 (B 3839) 10 []:=e3 2181570690 (a3 (b3 q0)) Pn Jy
lemma H8:H 255652815 (B 3839) 10:=y2 Jz
lemma H9:H 16361779215 (B 3839) 10:=Z (M':=255652815) (A':=(B 3839)) [(9,33),(8,32),(7,31),(6,30)] (a2 (b4 q1)) H8
lemma kV:H 392000983 (B 3839) 10:=Z (M':=255652815) (A':=(B 3839)) [(27,28),(21,22),(15,16),(9,10),(3,4)] (a3 (b4 q1)) H8
lemma Bu:H 1073741823 (B 3839) 12:=a8 cT (G H8 a1) gD
lemma kW:H 28360310784 (B 3967) 5:=Z (M':=28360310784) (A':=(B 3583)) [(28,34),(27,31),(25,33),(19,21)] (a2 (b6 q1)) B5
lemma kX:H 170394240 F 3:=Z (M':=28679) (A':=F) [(13,1),(1,14),(14,27),(13,25),(1,21),(1,12),(2,19),(1,9),(0,7)] (a3 (b6 q1)) s0
lemma Bv:H 443025024 (B 3967) 5:=a8 cU (G (a7 3967 (a6 kX)) a1) gE
lemma kY:H 28360312448 (B 3967) 7:=a8 cV (G u4 (G kW (G Bv a1))) gF
lemma kZ:H 28360417280 (B 3967) 7:=Z (M':=28360312448) (A':=(B 3967)) [(10,16),(9,15),(7,13)] (a2 (b5 q1)) kY
lemma Bw:H 20724920320 F 6:=Z (M':=117469639) (A':=F) [(8,7),(8,6),(7,26),(26,34),(6,2),(2,1),(1,0),(0,14),(14,31),(8,30),(7,28),(6,22),(2,19),(1,18),(0,16)] (a3 (b5 q1)) A7
lemma lA:H 28353601536 (B 3967) 6:=Z (M':=28353496704) (A':=(B 3967)) [(10,16),(9,15),(7,13)] (a2 (b3 q1)) u4
lemma lB:H 443129856 (B 3967) 5:=Z (M':=443025024) (A':=(B 3967)) [(10,16),(9,15),(7,13)] (a3 (b3 q1)) Bv
lemma A9:H 29451202560 (B 3967) 9:=a8 cW (G kZ (G (a7 3967 (a6 Bw)) (G lA (G (a7 3967 (a6 D3)) (G (a7 3967 (a6 E4)) (G (a7 3967 (a6 Bj)) (G (a7 3967 (a6 H4)) (G lB a1)))))))) gG
lemma lC:H 374956032 (B 3967) 6:=Z (M':=323749056) (A':=(B 3071)) [(7,6),(7,26),(19,22),(18,20),(10,25),(7,24),(6,28),(10,16),(7,14),(6,13)] (a2 (b4 q2)) B6
lemma lD:H 119304192 (B 3967) 6:=Z (M':=323749056) (A':=(B 3071)) [(26,18),(22,20),(20,6),(19,10),(18,7),(10,24),(7,28),(6,25),(10,14),(7,13),(6,12)] (a3 (b4 q2)) B6
lemma x8:H 391999488 (B 3967) 8:=a8 cX (G lC (G lD (G (a7 3967 (a6 E4)) a1))) gH
lemma lE:H 119304199 (B 3967) 8:=Z (M':=323826880) (A':=(B 3071)) [(26,13),(20,7),(16,14),(14,25),(13,28),(12,24),(10,2),(7,1),(6,0),(2,19),(1,22),(0,18)] (a2 (b6 q2)) u5
lemma lF:H 721596459 (B 3967) 8:=Z (M':=391999488) (A':=(B 3967)) [(26,29),(26,28),(26,27),(15,5),(17,3),(17,14),(15,1),(15,16),(14,0),(5,20),(3,22),(1,19),(0,18)] (a3 (b6 q2)) x8
lemma B0:H 29451202560 (B 4031) 9:=Z (M':=29451202560) (A':=(B 3967)) [(30,31),(24,25),(16,22),(15,21),(13,18),(12,19)] (a2 (b5 q2)) A9
lemma lG:H 385971671 (B 4031) 9:=Z (M':=29451202560) (A':=(B 3967)) [(14,10),(26,8),(26,27),(27,7),(26,28),(24,25),(14,6),(4,2),(4,1),(2,21),(4,0),(14,22),(0,18),(1,19),(10,33),(8,34),(7,30),(6,31),(4,15),(2,16),(1,12),(0,13)] (a3 (b5 q2)) A9
lemma Bx:H 16357847055 (B 4063) 9:=Z (M':=251720655) (A':=(B 4093)) [(9,33),(8,32),(7,31),(6,30)] (a2 (b3 q2)) x7
lemma By:H 11995754507 (B 4079) 8:=Z (M':=391999488) (A':=(B 3967)) [(14,20),(20,33),(20,13),(26,31),(14,30),(20,27),(19,15),(14,3),(15,1),(15,16),(14,0),(13,28),(3,22),(3,12),(1,24),(0,18)] (a3 (b3 q2)) x8
lemma Bz:H 29451202560 (B 4087) 9:=Z (M':=251720655) (A':=(B 4094)) [(8,9),(9,7),(8,6),(7,26),(26,34),(6,2),(2,1),(1,0),(0,14),(14,33),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] (a2 (b4 q3)) v7
lemma lH:H 29444124699 (B 3967) 9:=Z (M':=29451202560) (A':=(B 3967)) [(4,22),(3,21),(1,19),(0,18)] (a3 (b4 q3)) A9
lemma lI:H 255651840 (B 3967) 8:=Z (M':=391999488) (A':=(B 3967)) [(27,28),(21,22),(15,16)] (a2 (b6 q3)) x8
lemma lJ:H 16357847055 (B 4031) 9:=Z (M':=29451202560) (A':=(B 3967)) [(32,34),(30,31),(26,28),(24,25),(2,1),(2,0),(3,21),(14,22),(0,18),(1,19),(3,15),(2,16),(1,12),(0,13)] (a3 (b6 q3)) A9
lemma lK:H 29444124699 (B 4063) 9:=Z (M':=251720655) (A':=(B 4093)) [(8,9),(9,7),(8,6),(7,26),(26,34),(6,14),(14,33),(9,31),(8,30),(7,28),(6,16),(2,4)] (a2 (b5 q3)) x7
lemma lL:H 29444124699 (B 4094) 9:=Z (M':=251720655) (A':=(B 4094)) [(8,9),(9,7),(8,6),(7,26),(26,34),(6,14),(14,33),(9,31),(8,30),(7,28),(6,16),(2,4)] (a3 (b5 q3)) v7
lemma lM:H 16357847055 (B 4094) 9:=Z (M':=251720655) (A':=(B 4094)) [(9,33),(8,32),(7,31),(6,30)] (a2 (b3 q3)) v7
lemma lN:H 29444124699 (B 4091) 9:=Z (M':=251720655) (A':=(B 4094)) [(9,6),(8,7),(7,26),(26,34),(24,25),(6,2),(2,33),(9,31),(8,30),(7,28),(6,16),(2,14),(3,15),(2,4),(1,12),(0,13)] (a3 (b3 q3)) v7
lemma lO:H 23991510400 (B 3965) 7:=a8 cY (G Br a1) gI
lemma lP:H 31632654336 (B 3055) 7:=Z (M':=23991510400) (A':=(B 3965)) [(14,33),(14,26),(26,31),(14,30),(14,25),(13,10),(10,16),(8,34),(7,28),(16,27),(14,24),(13,22),(10,21),(8,20),(7,18)] (a2 (b4 q4)) lO
lemma Ca:H 357826581 (B 4079) 6:=Z (M':=28353496704) (A':=(B 3967)) [(26,24),(26,22),(24,7),(7,20),(26,31),(24,18),(24,25),(22,10),(20,34),(18,28),(10,4),(4,2),(7,0),(4,9),(2,33),(0,27)] (a3 (b4 q4)) u4
lemma lQ:H 27262976025 (B 4079) 6:=Z (M':=28353496704) (A':=(B 3967)) [(30,28),(28,31),(24,25),(10,4),(7,0),(4,33),(3,9),(0,27)] (a2 (b6 q4)) u4
lemma lR:H 31632654365 (B 3055) 9:=a8 cZ (G lP (G (b7 (a3 (b6 q4)) Ca) (G (b7 (a2 (b5 q4)) lQ) a1))) gJ
lemma lS:H 15267323904 (B 4079) 6:=Z (M':=28353496704) (A':=(B 3967)) [(32,34),(28,26),(26,31),(10,9),(9,33),(7,27),(10,15),(9,14),(7,13)] (a3 (b5 q4)) u4
lemma lT:H 27269529600 (B 4079) 6:=Z (M':=28353496704) (A':=(B 3967)) [(30,28),(28,31),(24,25),(10,33),(7,27),(10,22),(9,21),(7,18)] (a2 (b3 q4)) u4
lemma Cb:H 29451202560 F 8:=Z (M':=251720655) (A':=F) [(9,6),(8,7),(7,26),(26,34),(24,25),(6,14),(12,13),(13,2),(15,3),(14,33),(13,0),(12,1),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] (a3 (b3 q4)) D6
lemma Cc:H 29444124699 F 8:=Z (M':=251720655) (A':=F) [(8,9),(9,7),(8,6),(7,26),(26,34),(6,14),(14,33),(9,31),(8,30),(7,28),(6,16),(2,4)] (a2 (b4 q5)) D6
lemma lU:H 238608398 F 6:=Z (M':=3993615) (A':=F) [(0,18),(0,12),(18,27),(14,19),(12,26),(2,21),(1,15),(0,25)] (a3 (b4 q5)) E6
lemma Cd:H 255651855 F 8:=a8 dA (G m0 (G lU (G Bt (G E6 (G H4 (G H5 (G A6 (G H7 (G h5 (G v9 a1)))))))))) gK
lemma I2:H 391999511 F 8:=Z (M':=255651855) (A':=F) [(27,28),(21,22),(15,16),(3,4)] (a2 (b6 q5)) Cd
lemma lV:H 16361717760 F 6:=Z (M':=721423083) (A':=F) [(9,7),(7,6),(6,33),(6,29),(3,5),(11,32),(9,31),(7,30),(6,26),(5,21),(3,20),(1,19),(0,18)] (a3 (b6 q5)) u3
lemma lW:H 771754926 F 5:=a8 dB (G Du a1) gL
lemma lX:H 7635468295 F 5:=Z (M':=771754926) (A':=F) [(29,32),(5,31),(5,27),(5,26),(3,2),(5,8),(11,30),(9,24),(8,20),(3,19),(5,18),(3,0),(2,25),(0,7)] (a2 (b5 q5)) lW
lemma lY:H 187432971 F 4:=Z (M':=2928651) (A':=F) [(13,15),(19,21),(15,27),(13,25),(12,24),(1,3)] (a3 (b5 q5)) E5
lemma lZ:H 15270936576 F 4:=Z (M':=29127) (A':=F) [(12,0),(6,13),(6,1),(0,14),(1,8),(0,2),(14,33),(13,32),(12,31),(8,27),(7,26),(6,25),(2,21),(1,20),(0,19)] (a2 (b3 q5)) s1
lemma mA:H 16361717775 (B 4087) 8:=a8 dC (G (a7 4087 (a6 m0)) (G (a7 4087 (a6 lV)) (G (a7 4087 (a6 D3)) (G (a7 4087 (a6 A8)) (G (a7 4087 (a6 lX)) (G (a7 4087 (a6 lY)) (G (a7 4087 (a6 lZ)) a1))))))) gM
lemma mB:H 32723558400 (B 3071) 8:=Z (M':=16361717775) (A':=(B 4087)) [(20,26),(26,34),(26,30),(18,24),(24,28),(18,19),(2,1),(20,31),(19,25),(18,22),(2,21),(2,3),(1,33),(0,27),(3,16),(2,15),(1,14),(0,13)] (a3 (b3 q5)) mA
lemma mC:H 27262977600 F 5:=Z (M':=218104653) (A':=F) [(8,9),(9,6),(6,26),(26,34),(6,2),(9,3),(8,33),(6,0),(3,30),(2,28),(0,10)] (a2 (b4 q6)) h8
lemma Ce:H 14176747533 F 5:=Z (M':=218104653) (A':=F) [(9,33),(8,32),(6,30)] (a3 (b4 q6)) h8
lemma mD:H 31625054045 F 7:=a8 dD (G mC (G J0 (G Ce a1))) gN
lemma mE:H 31632654365 F 7:=Z (M':=31625054045) (A':=F) [(10,22),(9,21),(8,20),(6,18)] (a2 (b6 q6)) mD
lemma mF:H 357912576 (B 3071) 5:=Z (M':=28360310784) (A':=(B 3583)) [(26,20),(26,27),(27,18),(26,28),(24,16),(24,25),(16,33),(16,14),(20,34),(18,31),(16,21),(14,22),(12,19)] (a3 (b6 q6)) B5
lemma mG:H 31632773149 (B 3071) 8:=a8 dE (G (a7 3071 (a6 mE)) (G mF a1)) gO
lemma mH:H 28353496730 F 6:=Z (M':=255590415) (A':=F) [(20,2),(2,26),(20,18),(2,0),(26,34),(18,24),(24,33),(0,31),(20,28),(0,10),(18,9),(10,21),(9,3),(2,27),(0,19),(3,1),(2,7),(1,25),(0,4)] (a2 (b5 q6)) m0
lemma mI:H 838864050 F 4:=Z (M':=29127) (A':=F) [(7,29),(13,28),(1,25),(1,6),(6,12),(1,11),(7,0),(6,10),(1,8),(0,14),(1,5),(1,2),(0,4)] (a3 (b5 q6)) s1
lemma Cf:H 754977645 F 5:=a8 dF (G h8 a1) gP
lemma mJ:H 63250108032 F 5:=Z (M':=754977645) (A':=F) [(8,9),(11,26),(26,35),(9,24),(24,34),(11,5),(9,3),(8,33),(6,31),(5,28),(3,25),(2,10),(0,7)] (a2 (b3 q6)) Cf
lemma mK:H 45801799722 F 4:=Z (M':=29127) (A':=F) [(6,12),(12,0),(6,7),(7,13),(6,1),(0,35),(13,33),(12,31),(1,29),(7,27),(6,25),(1,8),(0,14),(1,5),(1,2),(0,3)] (a3 (b3 q6)) s1
lemma mL:H 63250108090 F 7:=a8 dG (G mH (G mI (G mJ (G mK a1)))) gQ
lemma mM:H 25087967255 F 7:=Z (M':=63250108090) (A':=F) [(32,35),(30,5),(30,29),(29,26),(26,31),(24,1),(24,25),(11,10),(10,34),(7,28),(11,22),(10,20),(4,19),(7,18),(5,2),(4,9),(1,0),(2,33),(1,3),(0,27)] (a2 (b4 q7)) mL
lemma mN:H 7633661959 F 6:=Z (M':=117469639) (A':=F) [(8,32),(7,31),(6,30)] (a3 (b4 q7)) A7
lemma mO:H 20719939603 F 6:=Z (M':=117469639) (A':=F) [(8,7),(8,6),(7,26),(26,34),(6,14),(14,31),(8,30),(7,28),(6,16),(2,4)] (a2 (b6 q7)) A7
lemma mP:H 23997276160 F 6:=Z (M':=721423083) (A':=F) [(5,29),(29,34),(11,0),(0,32),(5,24),(24,31),(6,1),(6,7),(5,25),(1,9),(0,27),(11,28),(9,26),(7,22),(6,20),(5,19),(3,16),(1,14),(0,13)] (a3 (b6 q7)) u3
lemma mQ:H 22906404885 F 5:=Z (M':=754977645) (A':=F) [(5,11),(11,29),(29,34),(5,0),(0,32),(5,6),(6,2),(6,8),(5,26),(11,30),(2,28),(8,22),(6,20),(5,18),(3,4),(2,9),(0,27)] (a2 (b5 q7)) Cf
lemma mR:H 25088061463 F 9:=a8 dH (G I2 (G Ed (G mM (G mN (G mO (G Bw (G mP (G Ec (G mQ a1))))))))) gR
lemma mS:H 16357847055 F 8:=Z (M':=251720655) (A':=F) [(9,33),(8,32),(7,31),(6,30)] (a3 (b5 q7)) D6
lemma mT:H 33294250015 F 8:=Z (M':=66588500030) (A':=F) [(30,35),(18,23),(12,17),(0,5)] (a2 (b3 q7)) Ee
lemma mU:H 28353601562 F 6:=Z (M':=255590415) (A':=F) [(20,2),(2,26),(20,18),(2,0),(26,34),(18,24),(24,33),(0,31),(20,28),(0,16),(18,15),(16,21),(15,3),(2,27),(0,19),(3,1),(2,13),(1,25),(0,4)] (a3 (b3 q7)) m0
lemma mV:H 15267323918 F 6:=Z (M':=255590415) (A':=F) [(20,26),(26,18),(2,24),(24,33),(18,32),(20,31),(2,15),(18,14),(15,3),(14,21),(0,27),(3,1),(2,19),(1,25),(0,13)] (a2 (b4 q8)) m0
lemma mW:H 374956032 F 5:=Z (M':=1863687) (A':=F) [(20,18),(19,2),(20,0),(19,1),(18,28),(0,14),(14,12),(12,26),(2,25),(1,22),(0,16)] (a3 (b4 q8)) h5
lemma mX:H 32723558430 F 8:=a8 dI (G mU (G mV (G A6 (G mW a1)))) gS
lemma mY:H 27263078425 F 6:=Z (M':=255590415) (A':=F) [(20,26),(20,18),(26,34),(2,33),(18,30),(20,28),(18,15),(16,19),(15,1),(2,25),(1,21),(2,12),(1,4),(0,27)] (a2 (b6 q8)) m0
lemma mZ:H 14176800781 F 6:=Z (M':=255590415) (A':=F) [(2,20),(20,26),(26,18),(18,33),(2,32),(20,30),(18,15),(18,14),(15,1),(14,19),(1,25),(2,21),(1,12),(0,27)] (a3 (b6 q8)) m0
lemma Cg:H 27269529600 F 5:=Z (M':=218104653) (A':=F) [(8,6),(6,26),(26,34),(2,3),(9,33),(8,30),(6,28),(3,22),(2,21),(0,18)] (a2 (b5 q8)) h8
lemma nA:H 31632773149 F 8:=a8 dJ (G mY (G mZ (G Cg (G A8 a1)))) gT
lemma nB:H 27262976025 F 5:=Z (M':=218104653) (A':=F) [(8,6),(6,26),(26,34),(9,33),(8,30),(6,28),(2,4)] (a3 (b5 q8)) h8
lemma nC:H 11995709451 F 5:=Z (M':=1863687) (A':=F) [(19,20),(13,14),(20,33),(19,31),(18,30),(14,27),(13,25),(12,24),(1,3),(1,2)] (a2 (b3 q8)) h5
lemma nD:H 33814216735 F 8:=a8 dK (G Ce (G nB (G nC (G A8 (G Cg (G D3 a1)))))) gU
lemma Px:Y 33814343711 (B 3967) 11 []:=e0 Uw (G lH (G lI a1)) Nt
lemma Py:Y 33814343711 (B 4031) 11 [2181570690]:=e0 Ux (G B0 (G lJ a1)) Nu
lemma Pz:Y 33814343711 (B 4063) 11 [1090785345,2181570690]:=e0 Uy (G lK (G Bx a1)) Nv
lemma Qa:Y 33814343711 (B 4094) 11 [67645734912,1090785345,2181570690]:=e0 Uz (G lL (G lM a1)) Nw
lemma Qb:Y 33814343711 (B 3583) 11 [63,67645734912,1090785345,2181570690]:=e0 Va (G D5 a1) Nx
lemma Qc:Y 33814343711 (B 4091) 11 [8726282760,63,67645734912,1090785345,2181570690]:=e0 Vb (G H6 (G lN a1)) Ny
lemma Qd:Y 33814343711 (B 3055) 11 [258048,8726282760,63,67645734912,1090785345,2181570690]:=e0 Vc (G lR a1) Nz
lemma Qe:Y 33814343711 (B 4079) 11 [17452565520,258048,8726282760,63,67645734912,1090785345,2181570690]:=e0 Vd (G Bs (G Ca (G By (G lS (G lT a1))))) Oa
lemma Qf:Y 33814343711 (B 4079) 11 [258048,8726282760,63,67645734912,1090785345,2181570690]:=e3 17452565520 (a3 (b3 q8)) Qd Qe
lemma Qg:Y 33814343711 (B 3839) 11 [1056964608,258048,8726282760,63,67645734912,1090785345,2181570690]:=e0 Ve (G H9 a1) Ob
lemma Ka:Y 33814343711 (B 4087) 11 [4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690]:=e0 Ls (G Bz a1) Jb
lemma Kb:Y 33814343711 (B 3071) 11 [16515072,4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690]:=e0 Lt (G (a7 3071 (a6 Cb)) (G (a7 3071 (a6 Cc)) (G (a7 3071 (a6 I2)) (G mB (G mG (G (a7 3071 (a6 mR)) a1)))))) Jc
lemma Kc:Y 33814343711 F 11 [17452565520,16515072,4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690]:=e0 Lu (G Cb (G Cc (G mS (G I2 (G mT (G mX (G nA (G nD (G Cd a1))))))))) Jd
lemma Kd:Y 33814343711 F 11 [16515072,4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690]:=e3 17452565520 (a2 (b4 q9)) Kb Kc
lemma Ke:Y 33814343711 F 11 [4363141380,1056964608,258048,8726282760,63,67645734912,1090785345,2181570690]:=e3 16515072 (a3 (b4 q9)) Ka Kd
lemma Kf:Y 33814343711 F 11 [1056964608,258048,8726282760,63,67645734912,1090785345,2181570690]:=e3 4363141380 (a2 (b6 q9)) Qg Ke
lemma Kg:Y 33814343711 F 11 [258048,8726282760,63,67645734912,1090785345,2181570690]:=e3 1056964608 (a3 (b6 q9)) Qf Kf
lemma Kh:Y 33814343711 F 11 [8726282760,63,67645734912,1090785345,2181570690]:=e3 258048 (a2 (b5 q9)) Qc Kg
lemma Ki:Y 33814343711 F 11 [63,67645734912,1090785345,2181570690]:=e3 8726282760 (a3 (b5 q9)) Qb Kh
lemma Kj:Y 33814343711 F 11 [67645734912,1090785345,2181570690]:=e3 63 (a2 (b3 q9)) Qa Ki
lemma Kk:Y 33814343711 F 11 [1090785345,2181570690]:=e3 67645734912 (a3 (b3 q9)) Pz Kj
lemma Kl:Y 33814343711 F 11 [2181570690]:=e3 1090785345 (a2 (b4 r4)) Py Kk
lemma Km:Y 33814343711 F 11 []:=e3 2181570690 (a3 (b4 r4)) Px Kl
lemma nE:H 33814343711 F 11:=y2 Km
lemma Xz:Y 68719476735 (B 2015) 13 (B 2015):=c5 Sg (G tQ a1) Wb
lemma Ya:Y 68719476735 (B 2031) 13 (B 2031):=c5 Sh (G Dw a1) Wc
lemma Yb:Y 68719476735 (B 2039) 13 (B 2039):=c5 Si (G Dx a1) Wd
lemma Yc:Y 68719476735 (B 2043) 13 (B 2043):=c5 Sj (G (b7 (a2 (b6 r4)) J5) a1) We
lemma Yd:Y 68719476735 (B 2045) 13 (B 2045):=c5 Sk (G uS a1) Wf
lemma Ye:Y 68719476735 (B 2046) 13 (B 2046):=c5 Sl (G J4 a1) Wg
lemma Yf:Y 68719476735 (B 2047) 13 (B 2047):=c5 Sm (G jG a1) Wh
lemma Yg:Y 68719476735 (B 3039) 13 (B 3039):=c5 Sn (G (b7 (a3 (b6 r4)) jL) a1) Wi
lemma Yh:Y 68719476735 (B 3055) 13 (B 3055):=c5 So (G (b7 (a2 (b5 r4)) u5) a1) Wj
lemma Yi:Y 68719476735 (B 3063) 13 (B 3063):=c5 Sp (G (b7 (a3 (b5 r4)) u5) a1) Wk
lemma Yj:Y 68719476735 (B 3067) 13 (B 3067):=c5 Sq (G (b7 (a2 (b3 r4)) J5) a1) Wl
lemma Yk:Y 68719476735 (B 3069) 13 (B 3069):=c5 Sr (G (b7 (a3 (b3 r4)) H3) a1) Wm
lemma Yl:Y 68719476735 (B 3070) 13 (B 3070):=c5 Ss (G (b7 (a2 (b4 r5)) D4) a1) Wn
lemma Ym:Y 68719476735 (B 3071) 13 (B 3071):=c5 Su (G jV a1) Wo
lemma Yn:Y 68719476735 (B 3551) 13 (B 3551):=c5 Sv (G (b7 (a3 (b4 r5)) Bo) a1) Wp
lemma Yo:Y 68719476735 (B 3567) 13 (B 3567):=c5 Sw (G (b7 (a2 (b6 r5)) Bo) a1) Wq
lemma Yp:Y 68719476735 (B 3575) 13 (B 3575):=c5 Sx (G (b7 (a3 (b6 r5)) D5) a1) Wr
lemma Yq:Y 68719476735 (B 3579) 13 (B 3579):=c5 Sy (G (b7 (a2 (b5 r5)) D5) a1) Ws
lemma Yr:Y 68719476735 (B 3581) 13 (B 3581):=c5 Sz (G (b7 (a3 (b5 r5)) x7) a1) Wt
lemma Ys:Y 68719476735 (B 3582) 13 (B 3582):=c5 Ta (G (b7 (a2 (b3 r5)) Bn) a1) Wu
lemma Yt:Y 68719476735 (B 3583) 13 (B 3583):=c5 Tb (G D5 a1) Wv
lemma Yu:Y 68719476735 (B 3807) 13 (B 3807):=c5 Tc (G (b7 (a3 (b3 r5)) H9) a1) Ww
lemma Yv:Y 68719476735 (B 3823) 13 (B 3823):=c5 Td (G (b7 (a2 (b4 r6)) kV) a1) Wx
lemma Yw:Y 68719476735 (B 3831) 13 (B 3831):=c5 Te (G (b7 (a3 (b4 r6)) H9) a1) Wy
lemma Yx:Y 68719476735 (B 3835) 13 (B 3835):=c5 Tf (G (b7 (a3 (b5 m5)) H6) a1) Wz
lemma Yy:Y 68719476735 (B 3837) 13 (B 3837):=c5 Tg (G (b7 (a2 (b6 r6)) Bu) a1) Xa
lemma Yz:Y 68719476735 (B 3838) 13 (B 3838):=c5 Th (G (b7 (a3 (b6 r6)) D4) a1) Xb
lemma Za:Y 68719476735 (B 3839) 13 (B 3839):=c5 Ti (G Bu a1) Xc
lemma Zb:Y 68719476735 (B 3935) 13 (B 3935):=c5 Tj (G (b7 (a2 (b5 r6)) A9) a1) Xd
lemma Zc:Y 68719476735 (B 3951) 13 (B 3951):=c5 Tk (G (b7 (a3 (b5 r6)) x8) a1) Xe
lemma Zd:Y 68719476735 (B 3959) 13 (B 3959):=c5 Tl (G (b7 (a2 (b3 r6)) lE) a1) Xf
lemma Ze:Y 68719476735 (B 3963) 13 (B 3963):=c5 Tm (G (b7 (a3 (b3 r6)) x8) a1) Xg
lemma Zf:Y 68719476735 (B 3965) 13 (B 3965):=c5 Tn (G (b7 (a2 (b4 t0)) H3) a1) Xh
lemma Zg:Y 68719476735 (B 3966) 13 (B 3966):=c5 To (G (b7 (a3 (b4 t0)) lF) a1) Xi
lemma Zh:Y 68719476735 (B 3967) 13 (B 3967):=c5 Tp (G x8 a1) Xj
lemma Zi:Y 68719476735 (B 3999) 13 (B 3999):=c5 Tq (G (b7 (a2 (b6 t0)) B0) a1) Xk
lemma Zj:Y 68719476735 (B 4015) 13 (B 4015):=c5 Tr (G (b7 (a3 (b6 t0)) B0) a1) Xl
lemma Zk:Y 68719476735 (B 4023) 13 (B 4023):=c5 Ts (G (b7 (a2 (b5 t0)) B0) a1) Xm
lemma Zl:Y 68719476735 (B 4027) 13 (B 4027):=c5 Tt (G (b7 (a3 (b5 t0)) B0) a1) Xn
lemma Zm:Y 68719476735 (B 4029) 13 (B 4029):=c5 Tu (G (b7 (a2 (b3 t0)) Bl) a1) Xo
lemma Zn:Y 68719476735 (B 4030) 13 (B 4030):=c5 Tv (G (b7 (a3 (b3 t0)) D4) a1) Xp
lemma Zo:Y 68719476735 (B 4031) 13 (B 4031):=c5 Tw (G lG a1) Xq
lemma Zp:Y 68719476735 (B 4063) 13 (B 4063):=c5 Tx (G Bx a1) Xr
lemma Zq:Y 68719476735 (B 4079) 13 (B 4079):=c5 Ty (G By a1) Xs
lemma Zr:Y 68719476735 (B 4087) 13 (B 4087):=c5 Tz (G Bz a1) Xt
lemma Zs:Y 68719476735 (B 4091) 13 (B 4091):=c5 Ua (G J5 a1) Xu
lemma Zt:Y 68719476735 (B 4093) 13 (B 4093):=c5 Ub (G H3 a1) Xv
lemma Zu:Y 68719476735 (B 4094) 13 (B 4094):=c5 Uc (G D4 a1) Xw
lemma Zv:Y 68719476735 (B 4095) 13 (B 4095):=c5 Ud (G nE a1) Xx
abbrev P3:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Ij:List E:=T 68719476735 8647333406 [] F
abbrev Hn:List (List E):=Ij.sublists.filter (fun l=>d3 68719476735 [] l&&U 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gr:Hn.all (fun l=>P3.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fz:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Fc {m:ℕ} (h:Y 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬i9 (b9 68719476735) (d7 68719476735) 8647333406 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Fz x (M7 F m x hx)
  simpa [Bool.and_eq_true,e7,and_assoc] using hp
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
theorem Hf
  (every:∀ m ∈ P3,Y 68719476735 (B m) 13 (B m)):C5 68719476735 13:=by
 apply a6
 apply y2
 have chk:X 68719476735 8647333406 60072143329 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Gn (F3 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Gr l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Fc (every m hm) zs hz hp
lemma Hc:C5 68719476735 13:=Hf (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Xz (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ya (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yb (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yc (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yd (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ye (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yf (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yg (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yh (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yi (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yj (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yk (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yl (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ym (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yn (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yo (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yp (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yq (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yr (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ys (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yt (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yu (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yv (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yw (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yx (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yy (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Yz (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Za (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zb (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zc (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zd (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ze (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zf (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zg (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zh (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zi (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zj (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zk (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zl (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zm (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zn (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zo (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zp (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zq (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zr (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zs (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zt (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zu (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Zv a1)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,G9 g) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(8647333406:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e4 d5 (I5 d5) (d2 m9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp It i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d2 m9 i=0
      . exact Or.inl hx0
      . by_cases hx1:d2 m9 i=d5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Hd S8 (Nat.le_of_not_lt h))
 have hfin:d2 (A3 C.gates m9) C.output=e5:=by
  rw [← Is,d2,Hk,List.map_map]
  congr 1;unfold m9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=N3 (Ig C.gates hF F2.1 F2.2.1 12 m9 (I5 d5) S8 Vg hinv C.output hfin) hs
 rw [← F2.2.2] at hb
 exact Hc hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aA (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (8647333406:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125370__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def H0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,7]⟩,⟨.or,[4,7]⟩,⟨.or,[2,10]⟩,⟨.not,[5]⟩,⟨.and,[14,15]⟩,⟨.or,[8,13]⟩,⟨.or,[3,4]⟩,⟨.not,[13]⟩,⟨.or,[9,16]⟩,⟨.and,[19,20]⟩,⟨.and,[12,18]⟩,⟨.or,[0,22]⟩,⟨.and,[17,23]⟩,⟨.or,[21,24]⟩],25⟩
theorem Zw:PEqualNP.MetaComplexity.FanInTwo H0:=by
 intro g hg
 simp only [H0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125370__k14_aux
open PEqualNP.Outside.V_meta_125370__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125370__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8647333406 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8647333406 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨H0, Zw, ?_, ?_, ?_⟩, fun C hb hrb hr => aA C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
