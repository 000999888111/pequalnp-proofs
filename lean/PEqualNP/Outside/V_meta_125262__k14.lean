import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125262__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e6:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>e6 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e6 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,e6 k (insert z av))
def e8:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>e8 u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e8 u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,e8 u (insert z av0) av)
def T1 (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def j7 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,T1 bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e4:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',j7 bop uop s z s'/\e4 zs s'
variable {bop uop goal}
theorem I8 {k n:ℕ} {av:Finset α} (h:e6 bop uop goal k av) (hle:k<=n) :
  e6 bop uop goal n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem y5 {k:ℕ} {av1 av2:Finset α} (h:e6 bop uop goal k av1) (hsub:av1 ⊆ av2) :
  e6 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem B4 {u:ℕ} {av0 av1 av2:Finset α}
  (h:e8 bop uop u av0 av1) (hsub:av2 ⊆ av1):e8 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem H4 {u m:ℕ} {av0 av:Finset α}
  (hr:e8 bop uop u av0 av) (hb:e6 bop uop goal m av) :
  e6 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using y5 hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem G1 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av) :
  e8 bop uop (u+1) av0 av:=Or.inl h
theorem G5 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av)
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
theorem G6 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av)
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
theorem Dd {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e8 bop uop u av0 s) (hs:j7 bop uop s z s') :
  e8 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B4 (G5 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B4 (G6 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem G9 {k:ℕ} {av:Finset α} (h:e6 bop uop goal k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e4 bop uop goal zs s:=by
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
theorem Cr {zs:List α} {s:Finset α} (h:e4 bop uop goal zs s) :
  e6 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
  have hb:=ih htl
  have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,y5 hb hsub⟩)
  . exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,y5 hb hsub⟩)
theorem m8 {zs:List α} {s:Finset α} (h:e4 bop uop goal zs s) :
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
theorem Cm (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:e4 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem B7 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e4 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=m8 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def C4 (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,T1 bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i9:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',C4 bop uop ls s z s'/\i9 z zs s'
variable {bop uop goal}
theorem u0 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i9 bop uop goal ls zs s) :
  e4 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Do {s0 s1 f3:Finset ℕ} {z1 z2:ℕ}
  (h1:j7 bop uop s0 z1 s1) (h2:j7 bop uop s1 z2 f3)
  (hnot:¬ C4 bop uop z1 s1 z2 f3) :
  (∃ s' ⊆ s0,j7 bop uop s' z1 f3) \/
  (z2 < z1/\∃ sm,j7 bop uop s0 z2 sm/\j7 bop uop sm z1 f3):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,q7,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,q7,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ q7:=by
  have hm:z1 ∈ A2 ∪ q7:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=q7.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 q7
 have hr2_eq:q7=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
def u9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u9 xs ys)
 | _,_=>False
lemma Cl (pfx:List ℕ) {xs ys:List ℕ} (h:u9 xs ys) :
  u9 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Ds:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u9 ys xs:=by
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
def g5 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,j7 bop uop s0 z sm/\g5 bop uop zs sm s
lemma Db {p q:List ℕ} {s0 s1 f3:Finset ℕ}
  (h1:g5 bop uop p s0 s1) (h2:g5 bop uop q s1 f3) :
  g5 bop uop (p++q) s0 f3:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Dp {p:List ℕ} {s0 s1 f3:Finset ℕ} {z:ℕ}
  (h1:g5 bop uop p s0 s1) (h2:j7 bop uop s1 z f3) :
  g5 bop uop (p++[z]) s0 f3 :=
 Db h1 ⟨f3,h2,rfl⟩
lemma Cc {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:g5 bop uop p s0 s1) (h2:e4 bop uop goal q s1) :
  e4 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Cw {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:g5 bop uop p s0 s) :
  e8 bop uop p.length av0 s:=by
 have h0:e8 bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 f3:Finset ℕ),
   e8 bop uop u av0 s1->g5 bop uop p s1 f3->e8 bop uop (u+p.length) av0 f3:=by
  intro p;induction p with
  | nil=>intro u s1 f3 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 f3 hr ⟨sm,hst,htr⟩
   have hr':=Dd hr hst
   have res:=ih (u+1) sm f3 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Da {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e4 bop uop goal ys s')->¬ u9 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   g5 bop uop pfx s0 s ->
   e4 bop uop goal sfx s ->
   i9 bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next,hst2,htr_tl⟩
  have hpor2:C4 bop uop (pfx.getLastD 0) s z2 s_next:=by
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
    have hsplit:∃ s_prev,g5 bop uop prev_rev.reverse s0 s_prev/\j7 bop uop s_prev z1 s:=by
     rw [hp] at hreach
     have go:∀ L s_cur,g5 bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,g5 bop uop L s_cur s_prev/\j7 bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold g5 at hr
       rcases hr with ⟨sm,hs1,hsm⟩
       unfold g5 at hsm;subst hsm
       exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm,j7 bop uop s_cur u sm/\g5 bop uop (us++[z1]) sm s at hr
       rcases hr with ⟨sm,hsu,htr_u⟩
       obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
       exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
    rcases Do hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:e8 bop uop prev_rev.reverse.length av0 s' :=
       B4 (Cw hs0 hr_prev) hs'sub
      have htr_short:e4 bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:e6 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Cr htr_short
      have hb_all:e6 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       H4 hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=G9 hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:e4 bop uop goal ys s0 :=
       Cc hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:u9 ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact Cl prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':g5 bop uop (pfx++[z2]) s0 s_next:=Dp hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem Dt {k:ℕ} {av0:Finset ℕ} (h:e6 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,i9 bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=G9 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Ds t (fun xs=>∃ s ⊆ av0,e4 bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Da hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem j5 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem D3 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Fm {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem y2 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma J9 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e5 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d7 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma t5 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y7 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma i0 (x:ℕ):a7 x 0=x % 64:=by rw [y7];simp
lemma h9 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [y7,y7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m9 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w5 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma F7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 x l+a7 y l < 64) ->
  x+y < 64^L/\∀ l < L,a7 (x+y) l=a7 x l+a7 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [i0] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [h9] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [i0,i0,i0,hmod]
    | succ l=>rw [h9,h9,h9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 y l<=a7 x l) ->
  x - y < 64^L/\∀ l < L,a7 (x - y) l=a7 x l - a7 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [i0] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [h9] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a7 b l<=a7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [i0] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [h9] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [i0,i0,i0,hmod]
  | succ l=>rw [h9,h9,h9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g4:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g4 L
def k4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k4 K rest
lemma t9:∀ (L x:ℕ),x < 64^L ->
  (x&&&g4 L=g4 L<->∀ l < L,32<=a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g4]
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
  unfold g4
  have hm:(32+64*g4 L) % 64=32:=by omega
  have hd:(32+64*g4 L)/64=g4 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [i0];exact h0
    | succ l=>rw [h9];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [i0] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [h9] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma G0 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  k4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (k4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [i0];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [h9]
     have hdiv:((32+K - p.2)+64*k4 K rest)/64=k4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma v9 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma D5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma C9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Dv {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dc {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dw {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Eb {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e1 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma J6 (M a b:ℕ):b4 M a b=b4 M b a:=by
 simp [b4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma i1 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma i5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w4 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma n0 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma G2 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e1 M' av (a&&&M')) (hb:e1 M' av (b&&&M'))
  (hz:z ∈ b4 M a b) :
  e1 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b4 M' a' b'):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [i1] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,i1];simpa [Nat.and_self] using hb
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
       . rw [ha1,Nat.or_comm,n0 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,n0 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma G3 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e1 M' av (a&&&M')) (hz:z ∈ d4 M a) :
  e1 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d4 M' a'):=by
 simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w4 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d1 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma j4 (M' w:ℕ):d1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d1;simp
theorem Ce {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e4 (b4 M) (d4 M) target zs s ->
   (∀ w ∈ s,e1 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d1 M' w=true)).card<=zs.length /\
    e6 (b4 M') (d4 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d1 M' target=false:=by
   cases h:d1 M' target
   . rfl
   . rcases (j4 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d1 M' w=true)=∅:=by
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
  have hinv_rest:∀ w ∈ rest,e1 M' av (w&&&M'):=fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d1 M' w=true)).card <=
      (rest.filter (fun w=>d1 M' w=true)).card +
      (if d1 M' a=true then 1 else 0)+(if d1 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d1 M' w=true))
      (rest.filter (fun w=>d1 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d1 M' w=true)).card <=
       (if d1 M' a=true then 1 else 0)+(if d1 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d1 M' w=true)).card =
      (rest.filter (fun w=>d1 M' w=true)).card+(if d1 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d1 M' a=true->d1 M' b=true->d1 M' z=true:=by
     intro hfa hfb
     rw [j4] at hfa hfb ⊢
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [i1]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [i5]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d1 M' a=true\/d1 M' b=true\/d1 M' z=true
    . have hz_in:e1 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (j4 M' a).mp hfa with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i1,h0];left;simp
           . rw [i5,h0,Nat.zero_or];exact hb_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i1,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [i5,h1,Nat.or_comm,n0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j4 M' b).mp hfb with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i1,h0];left;simp
           . rw [i5,h0,Nat.or_zero];exact ha_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i1,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [i5,h1,n0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j4 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e1 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d1 M' a <;> cases hfb:d1 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d1 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d1 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d1 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases G2 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e1 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e1 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hflat_eq:d1 M' z=d1 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,j4,j4,w4 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d1 M' w=true)).card <=
      (rest.filter (fun w=>d1 M' w=true)).card+(if d1 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d1 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d1 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d1 M' w=true)).card =
      (rest.filter (fun w=>d1 M' w=true)).card+(if d1 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d1 M' a=true
    . have hz_in:e1 M' av (z&&&M'):=by
       rcases (j4 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e1 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases G3 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e1 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
      . have hinv':∀ w ∈ insert z rest,e1 M' (insert (z&&&M') av) (w&&&M'):=by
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
def m6:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m6 l
theorem C5 (l:List Bool) (i:ℕ):(m6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m6]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m6,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m6];cases b
   . simp
   . simp;omega
def j2 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m6 (pairs.map fun pq=>w.testBit pq.1)
def j1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m6 (pairs.map fun pq=>w.testBit pq.2)
lemma H2 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (j2 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [j2,C5,H2]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (j1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [j1,C5,H2]
lemma Gp (pairs:List (ℕ×ℕ)) (a b:ℕ):j2 pairs (a&&&b)=j2 pairs a&&&j2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i4,i4,i4]
 split_ifs <;> simp
lemma In (pairs:List (ℕ×ℕ)) (a b:ℕ):j2 pairs (a|||b)=j2 pairs a|||j2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i4,i4,i4]
 split_ifs <;> simp
lemma Gn (pairs:List (ℕ×ℕ)) (a b:ℕ):j1 pairs (a&&&b)=j1 pairs a&&&j1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Ii (pairs:List (ℕ×ℕ)) (a b:ℕ):j1 pairs (a|||b)=j1 pairs a|||j1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Gq {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  j2 pairs (M^^^a)=(2^pairs.length - 1)^^^j2 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Go {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  j1 pairs (M^^^a)=(2^pairs.length - 1)^^^j1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def w6 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def D0 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def l4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>D0 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!D0 (p,q)).map fun q=>(p,q))
lemma B8 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ l4 M target cells<->pq ∈ w6 M target cells:=by
 simp only [l4,w6,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:D0 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma H6 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ l4 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [B8] at hpq
 simp only [w6,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
def g2 (w:E):Prop :=
 w.lo0=w.lo&&&a9/\w.hi0=w.hi&&&a9/\w.s00=w.s0&&&a9
lemma k6 (x y:ℕ):(x&&&a9)&&&(y&&&a9)=(x&&&y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
lemma k0 (x y:ℕ):(x&&&a9)|||(y&&&a9)=(x|||y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
lemma m2 (x y:ℕ):(x&&&a9)^^^(y&&&a9)=(x^^^y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
structure J where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def b3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def v7 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k9 (n:ℕ) (f:ℕ->Bool):b3 n f=f n:=by cases n <;> rfl
theorem t4 {α:Type} (n:ℕ) (f:ℕ->α):v7 n f=f n:=by cases n <;> rfl
def d9 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h7 (x y:Bool):d9 x y=(x||y):=by cases x <;> rfl
def i2 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def t1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Gv (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i2 ls a b s=true:=by
 unfold i2;simp only [d5]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Gc (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):t1 ls a s=true:=by
 unfold t1;simp only [d5]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c8 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c8 d w) ih) ws
theorem r6 (d:Bool):a8 d []=0:=rfl
theorem k5 (d:Bool) (w:E) (ws:List E):a8 d (w::ws)=(c8 d w)|||a8 d ws:=rfl
theorem H9 (d:Bool) (l1 l2:List E):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [r6]
 | cons x xs ih=>simp [k5,ih,Nat.or_assoc]
theorem C2 (d:Bool) (ws:List E) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(c8 d w).testBit r):=by
 induction ws with
 | nil=>simp [r6]
 | cons w ws ih=>simp [k5,ih]
def u6 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b6 sA=>Nat.beq (Nat.lor b6 sA) m60)
  (fun w tl ih =>
   v7 (Nat.land w.hi w.s1) (fun wA =>
   v7 (a8 true tl) (fun suf =>
   fun b6 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.lor b6 w.s0) (fun r1 =>
      b3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (d9
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) m60))
        (Nat.beq r1 b6))))
     true (Nat.beq (Nat.lor b6 sA) m60))))
  ws
def u7 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (u6 m60 ws 0 0) true (Nat.beq (a8 false ws) m60)
def D9 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Io (z:ℕ) (ws:List E):D9 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (D9 z xs) true (Nat.beq z x.tt)=_
  rw [d5,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def f8 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (D9 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem H3 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  f8 cell z ws=true:=by
 unfold f8;simp only [d5,Io]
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
def m5 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem x2 (xs:List E):∀ acc k,m5 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change m5 xs (x::acc) k=_;rw [ih];simp
def g7 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem J2 (target:ℕ) (ws:List E):g7 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g7];rfl
  | cons _ _=>simp [g7]
def k8 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d9 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d9 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def t0 (cell target ngoal:ℕ) (ws:List E):Bool :=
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
def v5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem N6 (ws:List E):v5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v5 _+1=_+1;rw [ih]
def p5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (u7 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a8 false c) m60))
  chkT
def b5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def z9 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def c6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem n4 (ws:List E):b5 ws=a8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (b5 ws)=Nat.lor w.s0 (a8 false ws);rw [ih]
theorem J8 (ws:List E):z9 ws=a8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (z9 ws)=Nat.lor w.s1 (a8 true ws);rw [ih]
theorem C8 {ws:List E} (h:∀ w ∈ ws,g2 w) :
  c6 ws=b5 ws&&&a9:=by
 induction ws with
 | nil=>simp [c6,b5]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||c6 ws)=(w.s0|||b5 ws)&&&a9
  rw [hw.2.2,htl,k0]
def C6 (m60 m63:ℕ) (next:ℕ->ℕ->List E->Bool)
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
      (m5 mid post fun m=>m5 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (b5 pre) (b5 mid)) (b5 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (c6 post)) zs00) m63)
def C7 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (C6 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (f8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def l3 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (C7 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i2 ls a.tt b.tt tt)
def n3 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (l3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (l3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def u5 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (n3 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def G7 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     m5 mid post fun m=>m5 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (b5 post)) zs0) m60)
def G8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (G7 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (f8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (G8 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i2 ls a.tt b.tt tt)
def y3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (u3 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (u3 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def B5 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (y3 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def N3 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.lor (Nat.lor pmCut (z9 post)) zs1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b3 (Nat.land zlo zs1) fun zs0 =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m5 mid post fun m=>m5 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  d9
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>p5 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (d9
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (d9
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>p5 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def N4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (N3 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (f8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (N4 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i2 ls a.tt b.tt tt)
def z7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def D4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (z7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def T2 (m60 m63 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a:E) (preCut:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 b3 (Nat.lor (Nat.lor preCut (z9 post)) a.s1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b3 (Nat.xor m60 a.lo) fun zlo =>
   b3 (Nat.xor m60 a.hi) fun zhi =>
   b3 (Nat.land a.hi a.s1) fun zs0 =>
   b3 (Nat.xor m63 a.lo0) fun zlo0 =>
   b3 (Nat.xor m63 a.hi0) fun zhi0 =>
   b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m5 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  d9
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>p5 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pza (nw::a::r))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))
def T3 (cell m60 m63 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 b3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (T2 m60 m63 guard maxNext sz next a preCut pre post tt pz0)
    (f8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def A9 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E):Bool :=
 b3 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (T3 cell m60 m63 guard maxNext sz pz next ws a preCut pre post tt)
   (t1 ls a.tt tt)
def E5 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (A9 cell m60 m63 guard maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def w7:ℕ:=1267650600228229401496703205375
def Bu {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma A0 {α:Type} (b:Bool) (f:Bool->α):Bu b f=f b:=by
 cases b <;> rfl
def t6 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b3 (v5 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   d9 (g7 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (d9 (D4 cell m60 guard maxNext sz ls pz next ws ws [] 0)
        (E5 cell m60 m63 guard maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (u5 cell m60 m63 guard ls pz next ws ws [] 0)
       (B5 cell m60 guard ls pz next ws ws [] 0)
       isSmall)
      (Nat.beq (b5 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def T (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 v7 (Nat.land m60 a9) fun m63 =>
  Bu (Nat.ble m60 w7) fun isSmall =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
    (fun _ _ ws=>g7 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
      (fun _ _ ws=>k8 target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
        (fun _ _ ws=>t0 cell target ngoal ws)
        (fun k2 _=>t6 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih)
        k1)
      k)
def g0 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def i8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List J :=
 if chkT then (if Nat.beq (a8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if u7 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem J0 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  p5 m60 chkT chkS next ls pz c=(i8 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold p5 i8;simp only [d5]
 cases chkT <;> cases chkS <;> cases Nat.beq (a8 false c) m60 <;> cases u7 m60 c <;> simp
def f5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List J :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i2 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f8 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a8 d post)) (if d then zs1 else zs0)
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
def g6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List J
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c8 d b
  let r:=g0 pre mid post
  f5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  f5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  g6 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c8 d a
  g6 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g1 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def r8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r post:List E):List J :=
 let tt:=Nat.xor cell a.tt
 if !t1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f8 cell tt ws then [] else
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
  then i8 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then i8 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def m4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::post,pre,preCut =>
  r8 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  m4 cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (c8 d a))
def g8 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=v5 st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a8 false st0.ws) m60 then g1 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  g1 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  m4 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma C3 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem J5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g0 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold v0 N4 N3 f5 g0
 simp only [k9,d5,x2,h7,J0,J8,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i2 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f8 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C3,hd,Bool.and_assoc]
 . cases i2 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f8 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C3,hd,Bool.and_assoc]
theorem Ep (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   z7 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (z7 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d5,d5,ih,J5,J5]
  simp only [g6,c8,d5,List.any_append]
  cases (f5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g0 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g0 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem I1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   D4 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g1 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (D4 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (z7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d5,ih,Ep]
  simp only [g1,c8,d5,List.any_append]
  cases (g6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Kv (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut:ℕ) (pre post:List E) :
  A9 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws a preCut pre post =
   (r8 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold A9 T3 T2 r8
 simp only [k9,d5,x2,h7,J0,J8,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases t1 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases f8 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,C3,hd,Bool.and_assoc]
theorem O0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   E5 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws rem pre preCut =
    (m4 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (E5 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut a.s1)) true
   (A9 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws a preCut pre post)=_
  rw [d5,ih,Kv]
  simp only [m4,c8,d5,List.any_append]
  cases (r8 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem H1 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) :
  l3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (f5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (b5 pre) (b5 mid)) (g0 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold l3 C7 C6 f5 g0
 simp only [k9,d5,x2,n4,i8,Bool.false_and]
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
theorem Dj (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut0,
   n3 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (b5 pre) (b5 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [n3] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (n3 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (l3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (l3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [d5,d5] at h
  simp only [g6,c8,d5,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact H1 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact H1 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (b5 pre) (b5 mid)) b.s0=Nat.lor (b5 pre) (b5 (b::mid)):=by
     change ((b5 pre|||b5 mid)|||b.s0)=(b5 pre|||(b.s0|||b5 mid))
     rw [Nat.or_assoc,Nat.or_comm (b5 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Dk (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   u5 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (b5 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [u5] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (u5 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (n3 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [d5] at h
  simp only [g1,c8,d5,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (b5 pre) (b5 [])=b5 pre:=by
     change b5 pre|||0=b5 pre;simp
    rw [← h0]
    exact Dj cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (b5 pre) a.s0=b5 (a::pre):=by
     change b5 pre|||a.s0=a.s0|||b5 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem F9 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pre mid post:List E) (isOr:Bool)
  (ha:g2 a) (hb:g2 b) (hpre:∀ w ∈ pre,g2 w) (hmid:∀ w ∈ mid,g2 w)
  (hpost:∀ w ∈ post,g2 w) :
  (f5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (b5 pre) (b5 mid)) (g0 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  l3 cell m60 (Nat.land m60 a9) guard ls pz next ws a b
   (Nat.lor (c6 pre) (c6 mid)) pre mid post isOr=true:=by
 unfold l3 C7 C6 f5 g0
 simp only [k9,d5,x2,n4,i8,Bool.false_and]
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
 have hpm0:Nat.lor (c6 pre) (c6 mid)=(Nat.lor (a8 false pre) (a8 false mid))&&&a9:=by
  change c6 pre|||c6 mid=(a8 false pre|||a8 false mid)&&&a9
  rw [C8 hpre,C8 hmid,n4,n4,k0]
 have hpost0:c6 post=a8 false post&&&a9:=by
  rw [C8 hpost,n4]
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
      rw [ha.1,hb.1,ha.2.1,hb.2.1,k6,k6,m2,k6]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (c6 pre) (c6 mid)) (c6 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 a9)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a8 false pre|||a8 false mid)&&&a9)|||(a8 false post&&&a9)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&a9)=m60&&&a9
      rw [k0,k0];exact congrArg (·&&&a9) hm60'
     have hp':i2 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':f8 cell (Nat.land a.tt b.tt) ws=true:=by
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
      rw [ha.1,hb.1,ha.2.1,hb.2.1,k0,k0,m2,k6]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (c6 pre) (c6 mid)) (c6 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 a9)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a8 false pre|||a8 false mid)&&&a9)|||(a8 false post&&&a9)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&a9)=m60&&&a9
      rw [k0,k0];exact congrArg (·&&&a9) hm60'
     have hp':i2 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':f8 cell (Nat.lor a.tt b.tt) ws=true:=by
      simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Ch (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) (ha:g2 a) (hpre:∀ w ∈ pre,g2 w) :
  ∀ rem mid,(∀ w ∈ rem,g2 w)->(∀ w ∈ mid,g2 w) ->
   (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (b5 pre) (b5 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   n3 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre rem mid
    (Nat.lor (c6 pre) (c6 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g6] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:g2 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,g2 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g6,c8,d5,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (n3 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (c6 pre) (c6 mid)) b.s00)) true
    (l3 cell m60 (Nat.land m60 a9) guard ls pz next ws a b (Nat.lor (c6 pre) (c6 mid)) pre mid post true))
   true
   (l3 cell m60 (Nat.land m60 a9) guard ls pz next ws a b (Nat.lor (c6 pre) (c6 mid)) pre mid post false)=true
  rw [d5,d5]
  rcases h with (hf | ht) | hr
  . rw [F9 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [F9 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (b5 pre) (b5 mid)) b.s0=Nat.lor (b5 pre) (b5 (b::mid)):=by
     change ((b5 pre|||b5 mid)|||b.s0)=(b5 pre|||(b.s0|||b5 mid))
     rw [Nat.or_assoc,Nat.or_comm (b5 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (c6 pre) (c6 mid)) b.s00=Nat.lor (c6 pre) (c6 (b::mid)):=by
     change ((c6 pre|||c6 mid)|||b.s00)=(c6 pre|||(b.s00|||c6 mid))
     rw [Nat.or_assoc,Nat.or_comm (c6 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Ci (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre,(∀ w ∈ rem,g2 w)->(∀ w ∈ pre,g2 w) ->
   (g1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (b5 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   u5 cell m60 (Nat.land m60 a9) guard ls pz next ws rem pre (c6 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g1] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:g2 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,g2 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g1,c8,d5,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (u5 cell m60 (Nat.land m60 a9) guard ls pz next ws rest (a::pre) (Nat.lor (c6 pre) a.s00)) true
   (n3 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre rest [] (c6 pre))=true
  rw [d5]
  rcases h with hi | hr
  . have h0:Nat.lor (b5 pre) (b5 [])=b5 pre:=by change b5 pre|||0=b5 pre;simp
    have h00:Nat.lor (c6 pre) (c6 [])=c6 pre:=by change c6 pre|||0=c6 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Ch cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (b5 pre) a.s0=b5 (a::pre):=by
     change b5 pre|||a.s0=a.s0|||b5 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (c6 pre) a.s00=c6 (a::pre):=by
     change c6 pre|||a.s00=a.s00|||c6 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem F8 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u3 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (f5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g0 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u3 G8 G7 f5 g0
 simp only [k9,d5,x2,n4,i8,Bool.false_and]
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
 . cases i2 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f8 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i2 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f8 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Cg (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   y3 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (y3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (u3 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (u3 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [d5,d5,ih,F8 cell m60 guard maxNext,F8 cell m60 guard maxNext]
  simp only [g6,c8,d5,List.any_append]
  cases (f5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g0 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g0 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem F5 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   B5 cell m60 guard ls pz next ws rem pre preCut =
    (g1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (B5 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (y3 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [d5,ih,Cg cell m60 guard maxNext]
  simp only [g1,c8,d5,List.any_append]
  cases (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gd (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J) :
  t6 cell target m60 (Nat.land m60 a9) isSmall guard nk next st0.ls st0.pz st0.ws=true ->
   (g7 target st0.ws||(g8 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true:=by
 unfold t6 g8
 simp only [k9,h7,d5,I1,O0,n4,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (v5 st0.ws) (Nat.succ (Nat.succ nk))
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
         exact Dk cell m60 (Nat.land m60 a9) guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] 0 hrest
       . simp only [↓reduceIte] at hrest
         rw [F5 cell m60 guard (Nat.succ nk)] at hrest
         exact hrest
theorem Ea (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J)
  (hlow:∀ w ∈ st0.ws,g2 w) :
  (g7 target st0.ws||(g8 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true ->
   t6 cell target m60 (Nat.land m60 a9) isSmall guard nk next st0.ls st0.pz st0.ws=true:=by
 unfold t6 g8
 simp only [k9,h7,d5,I1,O0,n4,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (v5 st0.ws) (Nat.succ (Nat.succ nk))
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
         exact Ci cell m60 guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
       . simp only [↓reduceIte]
         rw [F5 cell m60 guard (Nat.succ nk)]
         exact hrest
theorem I6 (cell target ngoal m60 guard k:ℕ) (ls pz:ℕ) (ws:List E) :
  T cell target ngoal m60 guard (k+3) ls pz ws =
   t6 cell target m60 (Nat.land m60 a9) (Nat.ble m60 w7) guard (k+2)
    (T cell target ngoal m60 guard (k+2)) ls pz ws:=by
 unfold T;rw [t4,A0]
theorem q9 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g7 target s.ws)=true)
  (h2:(L.flatMap (g8 cell m60 guard (k+2))).all
   (fun s=>!T cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!T cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [I6]
 have hng:g7 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [Bool.not_eq_true']
 cases h:t6 cell target m60 (Nat.land m60 a9) (Nat.ble m60 w7) guard (k+2)
   (T cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws
 . rfl
 . exfalso
   have himp:=Gd cell target m60 (Nat.ble m60 w7) guard (k+2)
    (T cell target ngoal m60 guard (k+2)) s h
   rw [hng,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨c,hc,hnc⟩:=himp
   have hm:c ∈ L.flatMap (g8 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def N (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def X (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (N l)) guard) guard &&
 Nat.beq (a8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then u7 m60 l else true)
end FastEval
section Soundness
def w9 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure c5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=j2 pairs w.tt
 hhi:w.hi=j1 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&a9
 hhi0:w.hi0=w.hi&&&a9
 hs00:w.s00=w.s0&&&a9
 ha:w9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Fk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w):g2 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) :
  w9 w.c lanes.length (fun l=>d1 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w5]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=D5 ha1 hb1
 refine ⟨h1,fun he=>(j4 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma u2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Hr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [i1,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gp]
 . rw [ha.hhi,hb.hhi,Gn]
 . dsimp only;rw [ha.hlo0,hb.hlo0,k6]
 . dsimp only;rw [ha.hhi0,hb.hhi0,k6]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,k6,k6,m2,k6]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w5]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i1]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨v9 ha.hb.1,fun l hl=>?_⟩
   rw [m9]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i1,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Mt {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [ha.hlo,hb.hlo,In]
 . rw [ha.hhi,hb.hhi,Ii]
 . dsimp only;rw [ha.hlo0,hb.hlo0,k0]
 . dsimp only;rw [ha.hhi0,hb.hhi0,k0]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,k0,k0,m2,k6]
 . refine ⟨v9 ha.ha.1,fun l hl=>?_⟩
   rw [m9]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w5]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,n0 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,n0 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Hs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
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
 . rw [ha.hlo,Gq (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Go (fun pq h=>(hM_p pq h).2)]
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
 . dsimp only;rw [ha.hlo0,m2]
 . dsimp only;rw [ha.hhi0,m2]
 . dsimp only;rw [ha.hlo0,ha.hhi0,m2,m2,m2,k6]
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
   dsimp only;rw [w4 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w4 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Co {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l<=a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m9,w5]
 . exact Dc h1 h2 h3 h4
 . exact Dl h1 h2 h3 h4
lemma Gh (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Hc (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma w8 (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Fn (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma q8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (h:e4 (b4 M) (d4 M) target zs (ws.map E.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [C2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Cm (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Gh M pairs[r].1 pairs[r].2) (Hc M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w2 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w2 (hwf w hw)] at hwr;simp [hr] at hwr
lemma u4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (h:e4 (b4 M) (d4 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=m8 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [C2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=B7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (w8 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u2 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u2 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Cd {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),e4 (b4 M) (d4 M) target zs s->s.card=zs.length ->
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
  have htcard:=m8 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=B7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (w8 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases w8 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases w8 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Fn M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=B7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (w8 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c5 M pairs lanes w)
  (R S:Finset ℕ) (b6 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b6.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b6.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b6 sA) (a8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d7,d7]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,C2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w2 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w2 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c8 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c8 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w2 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Cj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c5 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b6 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b6.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b6.testBit r=false/\sA.testBit r=false) ->
   u6 (2^pairs.length - 1) ws b6 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b6 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b6 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d7];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S b6 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (v7 (Nat.land w.hi w.s1) (fun wA=>v7 (a8 true rest) (fun suf =>
   fun b6 sA=>Bool.rec (b3 (Nat.lor b6 w.s0) (fun r1=>b3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (d9
     (Bool.rec false (u6 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (u6 (2^pairs.length - 1) rest b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (u6 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (u6 (2^pairs.length - 1) rest b6 s1) (Nat.beq (Nat.lor (Nat.lor b6 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b6))))
    true (Nat.beq (Nat.lor b6 sA) (2^pairs.length - 1))))) b6 sA=true
  simp only [t4,k9,d5]
  by_cases hdone:Nat.beq (Nat.lor b6 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b6 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,u2 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b6.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,e5,y4 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b6 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d7,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d7,Nat.testBit_lor,u2 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b6.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d7,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d7,Nat.testBit_lor,e5,y4 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b6 w.s0) b6=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b6 w.s0=b6:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b6.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d7,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d7,Nat.testBit_lor,u2 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d7,Nat.testBit_lor,e5,y4 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b6 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d7,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d7,Nat.testBit_lor,u2 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d7,Nat.testBit_lor,e5,y4 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b6 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b6 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h7,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y8 rest hwf_r R (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b6 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y8 rest hwf_r (R.erase w.tt) S (Nat.lor b6 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b6 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma B6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (h:e4 (b4 M) (d4 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  u7 (2^pairs.length - 1) ws=true:=by
 unfold u7;rw [d5]
 by_cases h0:Nat.beq (a8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=m8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=u4 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Cd hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Cj ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma G4 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e4 (b4 M) (d4 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k8 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=y2 hnd h
  simp [k8,h7,ha]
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
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k8,h7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k8,h7,Bool.or_eq_true,Nat.beq_eq,e5];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k8,h7,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=y2 hnd hs'
    simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k8,h7,hx,hae]
lemma Dh {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e4 (b4 M) (d4 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  t0 M target (M^^^target) ws=true:=by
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
 . have hr1:=G4 hnd h h1
   cases ws with
   | nil=>simp [k8] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [t0,k8] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k8,h7,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [t0,k9,h7,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k8] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=m8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨f3,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [t0,h7,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [t0,k9,h7,Bool.or_eq_true,Nat.beq_eq,e5,d7,t5]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [t0,k9,h7,Bool.or_eq_true,Nat.beq_eq,e5,d7]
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
def d3 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Cv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d3 ws l<=((ws.map E.tt).toFinset.filter (fun t=>d1 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d3]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l5 hwf_w).2 l hl
  simp only [d3,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>d1 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d1 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d3 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e8 (b4 M_l) (d4 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,e1 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d3 ws l=32+u+k
lemma w3 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b4 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (hinv:j9 avM_fn lanes k pz ws)
  (htr:e4 (b4 M) (d4 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g4 lanes.length=g4 lanes.length:=by
 rw [t9 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e1 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Ce hsub_l ht0_l ht1_l zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=H4 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (I8 hb_all (by omega))
 have hfc:=Cv hnd hwf hl
 omega
lemma Cs {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   (c ∈ f5 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (a8 d l1)) (g0 pre (l1.reverse++acc) post) post false \/
    c ∈ f5 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (a8 d l1)) (g0 pre (l1.reverse++acc) post) post true) ->
   c ∈ g6 cell m60 guard d maxNext sz ls pz ws a (c8 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,g6,List.mem_append,List.reverse_nil,r6,d7,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,g6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k5,d7,Nat.or_assoc] using hc
lemma Ct {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:J),
   (c ∈ f5 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (g0 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ f5 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (g0 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g1 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g1,List.mem_append,List.reverse_nil,r6,d7,Nat.or_zero] at hc ⊢
  left;exact Cs l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g1,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,k5,d7,Nat.or_assoc] using hc
lemma Dz {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   c ∈ r8 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (a8 d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ m4 cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m4,List.mem_append,List.reverse_nil,r6,d7,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k5,d7,Nat.or_assoc] using hc
lemma H5 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d3 l1 l=d3 l2 l :=
 (hp.map _).sum_eq
lemma Ck {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c5 M pairs lanes a) (hwf_b:c5 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b4 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j9 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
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
  j9 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=l5 hwf_a
 have hbc_bl:=l5 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=v9 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact r3 (r3 hwf_a.ha.1 hwf_b.ha.1) (v9 hwf_a.hb.1)
  . exact r3 (v9 hwf_a.ha.1) (r3 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m9,w5]
  . exact Dw h1 h2 h3 h4
  . exact Eb h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m9]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (C9 h1 h2).1
 have hadd:=F7 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h8 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Co hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a7 ((pz+(a.c&&&b.c)) - nw.c) l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:a7 (a.c&&&b.c) l<=a7 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e8 (b4 M_l) (d4 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e1 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a7 a.c l+a7 b.c l+d3 r l:=by
   rw [H5 hperm l];simp only [d3,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d3 (nw::r) l=a7 nw.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases G2 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,G1 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m9,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,G5 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m9,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:e1 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (j4 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i1,h0];left;simp
         . rw [i5,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i1,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [i5,h1,Nat.or_comm,n0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (j4 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i1,h0];left;simp
         . rw [i5,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i1,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [i5,h1,n0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Dv hca1 hcb1).2 hone
      rw [m9] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::b::r) l=a7 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::a::r) l=a7 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h8 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Cq {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c5 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d4 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j9 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j9 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=l5 hwf_a
 have hsub0:=h8 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e8 (b4 M_l) (d4 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e1 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a7 a.c l+d3 r l:=by
   rw [H5 hperm l];simp only [d3,List.map_cons,List.sum_cons]
  have hsum_nwr:d3 (nw::r) l=a7 a.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases G3 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,G1 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,G6 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a7 a.c l=1:=by omega
    have hz_in:e1 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w4 (hL_sub _ hmem)]
     rcases (j4 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=h8 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::r) l=a7 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Fh {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b4 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c5 M pairs lanes w)
  (hinv:j9 avM_fn lanes (k+3) pz ws)
  (hpor:i9 (b4 M) (d4 M) target ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g8 M (2^pairs.length - 1) (g4 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c5 M pairs lanes w) /\
    j9 avM_fn lanes (k+2) c.pz c.ws /\
    i9 (b4 M) (d4 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=u0 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=y2 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=u0 htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=m8 htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (t9 lanes.length pz hinv.1).mp (w3 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g4 lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ i8 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold i8;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=B6 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=u4 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
      z ∈ b4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ g1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c5 M pairs lanes w) /\
        j9 avM_fn lanes (k+2) c.pz c.ws /\
        i9 (b4 M) (d4 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hfr:f8 M z ws=true :=
      H3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i2 ls a.tt b.tt z=true:=Gv ls a.tt b.tt z hpor_ab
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
      . subst hz_eq;exact Hr hwf_a hwf_b
      . subst hz_eq;exact Mt hwf_a hwf_b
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
     have hli:=Ck (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
     have hstep_inv':j9 avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w3 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t9 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t9 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a7 cpz l<=a7 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=l5 hwf_a;have hbc_bl:=l5 hwf_b
       have h31:∀ j < lanes.length,31<=a7 pz0 j:=by
        intro j hj
        have hq:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(l5 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(h8 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(h8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=h8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=h8 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:a8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)=a8 d r:=by
      simp [r,H9,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ f5 M m60 gd d (k+3) ws.length ls pz ws a b (c8 d a) (c8 d b)
       (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) r post isOr:=by
      unfold f5
      have hpor':i2 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e5,d7,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,e5,d7,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':f8 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e5,d7,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)) (if d then zs1 else zs0) =
        c8 d nw|||a8 d r:=by
       rw [hbase_cut,d7,Nat.or_comm];cases d <;> rfl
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
        c8 d nw|||a8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e5,d7,t5] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c8 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,k5] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||a8 d r) (c8 d b)) m60=true:=by
         rw [Nat.beq_eq,d7,← hcut,k5,k5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (c8 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||a8 d r) (c8 d a)) m60=true:=by
         rw [Nat.beq_eq,d7,← hcut,k5,k5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (c8 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g1 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Ct l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g0 (l0.reverse++[]) l1.reverse post=r:=by simp [g0,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold g8;simp only [N6]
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
       exact u4 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
      have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=J9 hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (J6 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
    . exfalso
      have h0:=u4 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      simp [h0] at hcut0
    . have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=J9 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>q8 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (J6 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>q8 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:f8 M z ws=true :=
     H3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:t1 ls a.tt z=true:=Gc ls a.tt z (by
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
     exact Hs (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Cq (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hcpz_gd:cpz&&&gd=gd:=w3 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [t9 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(t9 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l5 hwf_a
       have hsa:=h8 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:a8 true cws=m60:=q8 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)=a8 true r:=by
     simp [r,H9]
    have hun:⟨z,cpz,cws⟩ ∈ r8 M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (a8 true l0)) r post:=by
     unfold r8
     have hpor':t1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [t5,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':f8 M (Nat.xor M a.tt) ws=true:=by simpa [t5,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
       Nat.xor (Nat.land m60 a9) a.lo0,Nat.xor (Nat.land m60 a9) a.hi0,
       Nat.land (Nat.xor (Nat.land m60 a9) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 a9) a.lo0) (Nat.xor (Nat.land m60 a9) a.hi0)),
       a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq,m63,zlo0,zhi0]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)) a.s1=c8 true nw|||a8 true r:=by
      rw [hbase_cut,d7,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c8 true nw|||a8 true r) m60=true:=by simpa [Nat.beq_eq,k5] using hcut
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
    have hmem_un:⟨z,cpz,cws⟩ ∈ m4 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ m4 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Dz l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g8;simp only [N6]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Du {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b4 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c5 M pairs lanes w) ->
   j9 avM_fn lanes k pz ws ->
   i9 (b4 M) (d4 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   T M target (M^^^target) (2^pairs.length - 1) (g4 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=y2 hnd hpor
  simp [T,t4,A0,J2,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   unfold T;rw [t4,A0]
   exact G4 hnd (u0 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    unfold T;rw [t4,A0]
    exact Dh hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (u0 hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    rw [I6]
    apply Ea M target (2^pairs.length - 1) (Nat.ble (2^pairs.length - 1) w7) (g4 lanes.length) (k+2)
     (T M target (M^^^target) (2^pairs.length - 1) (g4 lanes.length) (k+2)) ⟨ls,pz,ws⟩
     (fun w hw=>Fk (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [J2,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Fh hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def l7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*l7 tt rest
def l8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*l8 tt rest
lemma Cx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w9 (l7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [l7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold l7
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [i0];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*l7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [h9]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*l7 tt rest)/64 =
       l7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Cy (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w9 (l8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [l8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold l8
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [i0];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [h9]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l8 tt rest)/64 =
       l8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma J4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c5 M pairs lanes w) (hlen:ws.length<=63) :
  N ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (N ws) l=d3 ws l/\d3 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [N,d3,y7],by simp [d3]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c5 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l5 hwf_w
  have hadd:=F7 lanes.length w.c (N rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+N rest) l=a7 w.c l+d3 rest l /\
   a7 w.c l+d3 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def d6:ℕ:=36
def d2:ℕ:=68719476735
def e3:ℕ:=1876247781
lemma Ft:d2=2^d6 - 1:=by decide +kernel
lemma n2 (r:ℕ):d2.testBit r=decide (r < d6):=by
 rw [Ft,Nat.testBit_two_pow_sub_one]
def K2:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Rk (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def m3:List (List Bool):=K2.map Rk
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def E6 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def z6 (M k:ℕ):Prop:=¬ e6 (b4 M) (d4 M) (e3&&&M) k (E6 M)
def v2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (j2 pairs w.tt)&&Nat.beq w.hi (j1 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo a9)&&Nat.beq w.hi0 (Nat.land w.hi a9) &&
 Nat.beq w.s00 (Nat.land w.s0 a9) &&
 Nat.beq w.a (l7 w.tt lanes)&&Nat.beq w.b (l8 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def t7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=j2 pairs w
 let hi:=j1 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo a9
 let hi0:=Nat.land hi a9
 let s00:=Nat.land s0 a9
 let a:=l7 w lanes
 let b:=l8 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def j6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j6 xs acc else j6 xs (x::acc)
lemma J1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:v2 M pairs lanes w=true):c5 M pairs lanes w:=by
 unfold v2 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e5,d7,t5] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Cx w.tt lanes
 . rw [hb];exact Cy w.tt lanes
def g3 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d0 (E:List (List Bool)) (i:ℕ):ℕ:=m6 (E.map fun w=>w.getD i false)
theorem Ed (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem k3 (E:List (List Bool)) (i r:ℕ) :
  (d0 E i).testBit r=(E.getD r []).getD i false:=by
 rw [d0,C5,Ed]
theorem D2 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem D1 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ef {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g3 w g).getD i false=w.getD i false:=by
 simp only [g3,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Ee {w:List Bool} {g:Gate} :
  (g3 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g3,List.getD_eq_getElem?_getD]
theorem I3 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g3 w g)).getD r []=if r < E.length then g3 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem D6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d0 (E.map (fun w=>g3 w g)) i=d0 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k3,k3,I3]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Ef (by rw [hl _ (D2 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [D1 (Nat.le_of_not_lt h)]
theorem Es {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):d0 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k3,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (D2 h)];exact hi)
 . rw [D1 (Nat.le_of_not_lt h)];rfl
theorem Gg {E:List (List Bool)} (hN:E.length=d6) (i r:ℕ) (hr:d6<=r) :
  (d0 E i).testBit r=false:=by
 rw [k3,D1 (by omega)];rfl
lemma J7 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x&&&d2=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,n2]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma K4 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x|||d2=d2:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,n2]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def D7 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem m1 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d6<=r->z.testBit r=false)) :
  d0 (E.map (fun w=>g3 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k3,I3]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Ee (w:=E.getD r []) (g:=g)
   rw [hl _ (D2 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Ew {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (av:Finset ℕ) (hinv:∀ i,e1 d2 av (d0 E i))
  (g:Gate) (hg:D7 g) :
  ∃ z,(e1 d2 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b4 d2 a b) \/
    (∃ a ∈ av,z ∈ d4 d2 a)) /\
   d0 (E.map (fun w=>g3 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Gg hN
 have hmk:∀ r,d6<=r->d2.testBit r=false:=fun r hr=>by rw [n2];simp;omega
 have hmk':∀ r,r < d6->d2.testBit r=true:=fun r hr=>by rw [n2];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d2,Or.inl (Or.inr (Or.inl rfl)),m1 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),m1 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d2,Or.inl (Or.inr (Or.inl rfl)),m1 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d0 E i,Or.inl (hinv i),m1 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],hi i r⟩
  . refine ⟨d0 E i,Or.inl (hinv i),m1 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],hi i r⟩
  . refine ⟨d2^^^d0 E i,?_,m1 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d2^^^d0 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d2^^^d0 E i=d2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d0 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,k3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d0 E i&&&d0 E j,?_,m1 hl hN _ _ ?_⟩
    . by_cases hz0:d0 E i&&&d0 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d0 E i&&&d0 E j=d2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,J7 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,J7 (hi i)];exact hinv i
            . by_cases he:d0 E i=d0 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d0 E i|||d0 E j,?_,m1 hl hN _ _ ?_⟩
    . by_cases hz0:d0 E i|||d0 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d0 E i|||d0 E j=d2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,K4 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,K4 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d0 E i=d0 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [k3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d2^^^d0 E i,?_,m1 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d2^^^d0 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d2^^^d0 E i=d2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d0 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,k3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def x3 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g3 w g)) E
theorem Fg (gs:List Gate) :
  ∀ E,x3 gs E=E.map (fun w=>gs.foldl g3 w):=by
 induction gs with
 | nil=>intro E;simp [x3]
 | cons g gs ih=>intro E;show x3 gs (E.map (fun w=>g3 w g))=_;rw [ih,List.map_map];rfl
theorem Ge (gs:List Gate) (hg:∀ g ∈ gs,D7 g)
  (ht0:e3≠0) (ht1:e3≠d2) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=d6 ->
   (∀ i,e1 d2 av (d0 E i))->∀ o,d0 (x3 gs E) o=e3 ->
   e6 (b4 d2) (d4 d2) e3 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Ew hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g3 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g3,hl w0 hw0]
  have hN':(E.map (fun w=>g3 w g)).length=d6:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,e1 d2 av (d0 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [D6 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,e1 d2 (insert z av) (d0 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,e1 d2 (insert z av) (d0 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Pk:m3.length=d6:=by decide +kernel
lemma N5:∀ w ∈ m3,w.length=12:=by decide +kernel
lemma B9:e3≠0/\e3≠d2/\e3&&&d2=e3:=by decide +kernel
lemma Gm:(List.range 12).all (fun i =>
  let x:=d0 m3 i
  Nat.beq x 0||Nat.beq x d2||(F.map (fun u=>Nat.land u d2)).contains x)=true:=by decide +kernel
lemma Gl:m6 (K2.map (fun p=>(1876247781:ℕ).testBit (6*p.1.val+p.2.val)))=e3:=by decide +kernel
def n1 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Di (i j w k:Nat) :
  (n1 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [n1]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [n1,if_pos h] using h
   . simp only [n1,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [n1,if_pos h] using h.symm
   . simp only [n1,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold n1
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e7:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>n1 i j (e7 xs w)
def C1:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (C1 xs)
theorem w1 (xs:List (Nat×Nat)) (w k:Nat) :
  (e7 xs w).testBit k=w.testBit (C1 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Di i j _ k).trans (ih _)
theorem Df (xs:List (Nat×Nat)):Function.Injective (e7 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(C1 xs).surjective k
 simpa only [w1] using congrArg (fun z:Nat=>z.testBit j) eq
theorem De (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a&&&b)=e7 xs a&&&e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w1,Nat.testBit_land]
theorem Dn (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a|||b)=e7 xs a|||e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w1,Nat.testBit_lor]
theorem Dg (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a^^^b)=e7 xs a^^^e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w1,Nat.testBit_xor]
theorem Cz (xs:List (Nat×Nat)):e7 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [w1]
theorem Cu (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  e6 (b4 m) (d4 m) g k s ->
  e6 (b4 (e7 xs m)) (d4 (e7 xs m))
   (e7 xs g) k (s.image (e7 xs)):=by
 let f:=e7 xs
 have fi:Function.Injective f:=Df xs
 have z0:f 0=0:=Cz xs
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
      . exact Finset.mem_insert.mpr (Or.inl (De xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Dn xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Dg xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def e9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e6 (b4 M) (d4 M) (e3&&&M) k (e9 M A)
def u8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u8 xs (am/2) else u8 xs (am/2)
def B (am:ℕ):List ℕ:=u8 F am
theorem a2 {M k:ℕ} (h:H M F k):z6 M k:=h
theorem Fl {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e9 M A ⊆ e9 M A':=by
 intro x hx
 simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem F6 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (y5 hb (Fl h))
theorem e2 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 F6 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem H8 (L:List ℕ):∀ (am a:ℕ),a ∈ u8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u8] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u8] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem a3 (am:ℕ) {M k:ℕ} (h:z6 M k):H M (B am) k :=
 F6 (fun a ha=>H8 F am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i9 (b4 M) (d4 M) (e3&&&M) 0 zs S
theorem v8 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Dt hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem h5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
def d8 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def V (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=l4 M target (List.range d6)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j6 raw []).map (t7 pairs lanes)
def l6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=l4 M target (List.range d6)
 Nat.beq (Nat.land M d2) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g4 lanes.length) &&
 Nat.beq binit (k4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (v2 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem H0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d8 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 unfold l6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,t5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l4 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=H6 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b4 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e3&&&p.1:=by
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
  J1 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':i9 (b4 M) (d4 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=u0 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=m8 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=J4 hwf_l (by omega)
 have hsub_bi:=h8 lanes.length (k4 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j9 (fun M'=>e9 M' A) lanes K (binit - N l) l:=by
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
 have hgd_l:(binit - N l)&&&guard=guard:=by
  rw [hguard]
  exact w3 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q8 hpairs hwf_l htr'
    rw [hl,r6] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,n2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d6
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
         rw [Nat.testBit_land,n2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,B8,w6,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q8 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u4 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B6 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d8 M req l=true:=by
  simp only [d8,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d8 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Du (avM_fn:=fun M'=>e9 M' A) ht0 ht1 hpairs hL_props K 0
  (binit - N l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (N l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !T M target ngoal m60 guard K 0 (binit - N l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Fi (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e7 xs M=M')
  (hT:e7 xs (e3&&&M)=e3&&&M')
  (hA:(e9 M A).image (e7 xs)=e9 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Cu xs M (e3&&&M) k (e9 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
def Y (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=l4 M target (List.range d6)
 Nat.beq (Nat.land M d2) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g4 lanes.length) &&
 Nat.beq binit (k4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Dq (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l6 M target ngoal m60 guard binit K lanes inpw A =
   (Y M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (v2 M (l4 M target (List.range d6)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem H7:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j6 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [j6]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [j6,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [j6,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Dr:∀ (xs acc:List ℕ),acc.Nodup->(j6 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j6,if_pos hc];exact ih acc h
  . rw [j6,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem T0 (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(t7 pairs lanes w).tt=w:=by simp [t7,t4]
theorem Fb (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (t7 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,T0]
theorem J3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (V M target lanes A).map E.tt =
   j6 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Fb _ _ _
theorem Et {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  v2 M pairs lanes (t7 pairs lanes y)=true:=by
 unfold v2 t7
 simp only [t4,hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem I5 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ V M target lanes A) :
  ∃ x ∈ A,w=t7 (l4 M target (List.range d6)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [V,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(H7 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem C0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Y M target ngoal m60 guard binit K lanes=true) :
  l6 M target ngoal m60 guard binit K lanes (V M target lanes A) A=true:=by
 rw [Dq,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [J3];exact Dr _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=I5 hw
   exact Et (by rw [e5,e5,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((V M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [J3]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (H7 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=I5 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,(T0 _ _ _).symm⟩)
def m0:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::m0 ws (m/2) else m0 ws (m/2)
theorem r5 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a6 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a6 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Cn {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a6 M req I:=by
 induction hsub with
 | slnil=>simp [a6]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a6,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a6 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a6]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem f6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M req (V M target lanes A)).filter
   (fun l=>d8 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchkA:=C0 (A:=A) hchk
 apply H0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (V M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d8,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a6 M req (V M target lanes A):=Cn hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem b2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M [] (V M target lanes A)).filter
   (X m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (N l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine v8 (f6 (req:=[]) hchk hL ?_)
 simpa [d8] using hRoots
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Fm ha hl
theorem Ec {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d8 M req l&&X m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ i9 (b4 M) (d4 M) target 0 zs (l.map E.tt).toFinset) :
  Z M A K req:=by
 unfold l6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,t5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l4 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=H6 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b4 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e3&&&p.1:=by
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
  J1 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':i9 (b4 M) (d4 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=u0 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=m8 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=J4 hwf_l (by omega)
 have hsub_bi:=h8 lanes.length (k4 K lanes) (N l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j9 (fun M'=>e9 M' A) lanes K (binit - N l) l:=by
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
 have hgd_l:(binit - N l)&&&guard=guard:=by
  rw [hguard]
  exact w3 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q8 hpairs hwf_l htr'
    rw [hl,r6] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,n2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d6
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
         rw [Nat.testBit_land,n2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,B8,w6,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q8 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u4 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B6 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d8 M req l=true:=by
  simp only [d8,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d8 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem a5 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a4 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a5 (a5 h)
theorem c1 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a4 (a5 h)
theorem c3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a5 (a4 h)
theorem b8 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a4 (a4 h)
def z8 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e7 xs M) M' &&
 Nat.beq (e7 xs (Nat.land e3 M)) (Nat.land e3 M') &&
 let L1:=(z8 M A).map (e7 xs)
 let y1:=z8 M' A'
 L1.all (fun x=>y1.contains x)&&y1.all (fun x=>L1.contains x)
theorem Cb {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ z8 M A<->x ∈ e9 M A:=by
 simp only [z8,e9,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e5]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem U (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:O xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold O at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e5,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Fi xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Cb]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cf {l inpw:List E}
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
theorem b7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=V M target lanes A
       if X m60 guard binit K inpw then
        !T M target ngoal m60 guard K 0 (Nat.sub binit (N inpw)) inpw
       else true)=true) :
  Z M A K A:=by
 have hchkA:=C0 (A:=A) hchk
 apply H0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ V M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d8,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ V M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=V M target lanes A:=Cf hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
abbrev Bv:List (ℕ×ℕ):=[]
abbrev mH:List E:=V 455 197 Bv F
abbrev mR (k:ℕ) (s:J):Bool:=!T 455 197 258 0xff 0 k s.ls s.pz s.ws
abbrev b6:List J:=((a6 455 [] mH).filter (X 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev y1:List (ℕ×ℕ):=[(306709632,4)]
abbrev mI:List E:=V 54539062400 583009408 y1 (B 2015)
abbrev mS (k:ℕ) (s:J):Bool:=!T 54539062400 583009408 53956052992 0xfffffffff 32 k s.ls s.pz s.ws
abbrev q7:List J:=((a6 54539062400 [] mI).filter (X 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev Bw:List (ℕ×ℕ):=[(13110400,4)]
abbrev mJ:List E:=V 53700201650 12584096 Bw (B 2015)
abbrev mT (k:ℕ) (s:J):Bool:=!T 53700201650 12584096 53687617554 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev nB:List J:=((a6 53700201650 [] mJ).filter (X 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev Bx:List (ℕ×ℕ):=[(20805,4)]
abbrev mK:List E:=V 54093 16453 Bx F
abbrev mU (k:ℕ) (s:J):Bool:=!T 54093 16453 37640 0xfffff 32 k s.ls s.pz s.ws
abbrev nC:List J:=((a6 54093 [] mK).filter (X 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev By:List (ℕ×ℕ):=[(53700201600,5)]
abbrev mL:List E:=V 53700406400 12649600 By (B 4063)
abbrev mV (k:ℕ) (s:J):Bool:=!T 53700406400 12649600 53687756800 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev nD:List J:=((a6 53700406400 [] mL).filter (X 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(54539062400,8),(54525955250,8),(53700201650,8),(54539059250,7)]
abbrev eX:List E:=V 54539062450 583009440 Ab (B 2015)
abbrev gX (k:ℕ) (s:J):Bool:=!T 54539062450 583009440 53956053010 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev jI:List J:=((a6 54539062450 [] eX).filter (X 0xffffffffffffff 8521760 9050209 9)).map (fun l=>⟨0,Nat.sub 9050209 (N l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[]
abbrev eY:List E:=V 1430 1156 Ac F
abbrev gY (k:ℕ) (s:J):Bool:=!T 1430 1156 274 0x1ff 0 k s.ls s.pz s.ws
abbrev jJ:List J:=((a6 1430 [] eY).filter (X 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(18253680657,4)]
abbrev eZ:List E:=V 22548664341 1073823749 Ad (B 4031)
abbrev gZ (k:ℕ) (s:J):Bool:=!T 22548664341 1073823749 21474840592 0xfffff 32 k s.ls s.pz s.ws
abbrev jK:List J:=((a6 22548664341 [] eZ).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(1365,4)]
abbrev fA:List E:=V 87381 83013 Ae F
abbrev hB (k:ℕ) (s:J):Bool:=!T 87381 83013 4368 0x3ffff 32 k s.ls s.pz s.ws
abbrev jL:List J:=((a6 87381 [] fA).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(1430,4)]
abbrev fB:List E:=V 1495 1221 Af F
abbrev hC (k:ℕ) (s:J):Bool:=!T 1495 1221 274 0x7fff 32 k s.ls s.pz s.ws
abbrev jM:List J:=((a6 1495 [] fB).filter (X 0x7fff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(22548664341,7),(22548665664,7),(87381,6),(5368729925,5),(18253681745,5)]
abbrev fC:List E:=V 22548665685 1073824837 Ag (B 4031)
abbrev hE (k:ℕ) (s:J):Bool:=!T 22548665685 1073824837 21474840848 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev jN:List J:=((a6 22548665685 [] fC).filter (X 0x7ffffffff 545392672 596519009 8)).map (fun l=>⟨0,Nat.sub 596519009 (N l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[]
abbrev fD:List E:=V 738377772 738213924 Ah (B 1535)
abbrev hG (k:ℕ) (s:J):Bool:=!T 738377772 738213924 163848 0x3ffff 0 k s.ls s.pz s.ws
abbrev jO:List J:=((a6 738377772 [] fD).filter (X 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(2470,4)]
abbrev fE:List E:=V 158118 16548 Ai F
abbrev hH (k:ℕ) (s:J):Bool:=!T 158118 16548 141570 0xfffff 32 k s.ls s.pz s.ws
abbrev jP:List J:=((a6 158118 [] fE).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(249660,8),(939527736,6),(939753528,6),(469763868,6)]
abbrev fF:List E:=V 1006882620 738280484 Aj (B 3582)
abbrev hI (k:ℕ) (s:J):Bool:=!T 1006882620 738280484 268602136 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev jQ:List J:=((a6 1006882620 [] fF).filter (X 0xffffffffffffffff 8521760 9320673 9)).map (fun l=>⟨0,Nat.sub 9320673 (N l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(29120,4)]
abbrev fG:List E:=V 29127 16581 Ak F
abbrev hJ (k:ℕ) (s:J):Bool:=!T 29127 16581 12546 0xfffff 32 k s.ls s.pz s.ws
abbrev jR:List J:=((a6 29127 [] fG).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(22548664341,6),(22548665664,6),(18253680657,4),(5368729920,4)]
abbrev fH:List E:=V 22548665685 1073824837 Al (B 4063)
abbrev hO (k:ℕ) (s:J):Bool:=!T 22548665685 1073824837 21474840848 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev jS:List J:=((a6 22548665685 [] fH).filter (X 0x7ffffffff 8521760 9320545 7)).map (fun l=>⟨0,Nat.sub 9320545 (N l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(29127,6),(54093,5)]
abbrev fI:List E:=V 62415 16581 Am F
abbrev hQ (k:ℕ) (s:J):Bool:=!T 62415 16581 45834 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev jT:List J:=((a6 62415 [] fI).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (N l),l⟩)
abbrev An:List (ℕ×ℕ):=[(208050,6),(158118,6),(216372,6),(91542,6),(3380,4),(3250,4),(2470,4),(1430,4)]
abbrev fJ:List E:=V 224694 83108 An F
abbrev hU (k:ℕ) (s:J):Bool:=!T 224694 83108 141586 0xfffffffff 142971416741920 k s.ls s.pz s.ws
abbrev jU:List J:=((a6 224694 [] fJ).filter (X 0xfffffffff 142971416741920 156374986528865 7)).map (fun l=>⟨0,Nat.sub 156374986528865 (N l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(939527736,6),(939753528,6),(805506048,4),(199728,4),(402753024,4)]
abbrev fK:List E:=V 939757112 671155232 Ao F
abbrev hV (k:ℕ) (s:J):Bool:=!T 939757112 671155232 268601880 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev jV:List J:=((a6 939757112 [] fK).filter (X 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨0,Nat.sub 579479584 (N l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(839068850,8),(939757112,7),(436315802,7),(939753528,6),(939527736,6),(436315776,6),(402753024,4)]
abbrev fL:List E:=V 973319866 704709792 Ap F
abbrev hW (k:ℕ) (s:J):Bool:=!T 973319866 704709792 268610074 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev jW:List J:=((a6 973319866 [] fL).filter (X 0x7fffffffffffffff 2233928386592 2510987860064 8)).map (fun l=>⟨0,Nat.sub 2510987860064 (N l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(1573254,4)]
abbrev fM:List E:=V 1835463 1310917 Aq F
abbrev hX (k:ℕ) (s:J):Bool:=!T 1835463 1310917 524546 0x3ffff 32 k s.ls s.pz s.ws
abbrev jX:List J:=((a6 1835463 [] fM).filter (X 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev Ar:List (ℕ×ℕ):=[(13110450,6),(5768598,6),(13634868,5),(9963904,4),(2470,4)]
abbrev fN:List E:=V 14159286 13632676 Ar F
abbrev hY (k:ℕ) (s:J):Bool:=!T 14159286 13632676 526610 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev jY:List J:=((a6 14159286 [] fN).filter (X 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨0,Nat.sub 579475488 (N l),l⟩)
abbrev As:List (ℕ×ℕ):=[(10119552,6)]
abbrev fO:List E:=V 14380416 13714560 As F
abbrev hZ (k:ℕ) (s:J):Bool:=!T 14380416 13714560 665856 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev jZ:List J:=((a6 14380416 [] fO).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev At:List (ℕ×ℕ):=[(939757112,7),(822287473,7),(956305017,7),(237177,7),(939753528,6),(822287424,6),(419532825,6),(939527736,6),(419534400,6),(822086769,5)]
abbrev fP:List E:=V 956538489 687932513 At F
abbrev iA (k:ℕ) (s:J):Bool:=!T 956538489 687932513 268605976 0xffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev kA:List J:=((a6 956538489 [] fP).filter (X 0xffffffffffffffff 585610922974906400 640226004170053729 8)).map (fun l=>⟨0,Nat.sub 640226004170053729 (N l),l⟩)
abbrev Au:List (ℕ×ℕ):=[(29127,6),(158118,6)]
abbrev fQ:List E:=V 162279 16613 Au F
abbrev iB (k:ℕ) (s:J):Bool:=!T 162279 16613 145666 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev kB:List J:=((a6 162279 [] fQ).filter (X 0xfffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (N l),l⟩)
abbrev Av:List (ℕ×ℕ):=[(22548665685,8),(23622411670,7),(24696156183,7),(7516221888,6)]
abbrev fR:List E:=V 24696157655 1073824965 Av (B 4063)
abbrev iC (k:ℕ) (s:J):Bool:=!T 24696157655 1073824965 23622332690 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev kC:List J:=((a6 24696157655 [] fR).filter (X 0xffffffffffffffff 8521760 9050208 8)).map (fun l=>⟨0,Nat.sub 9050208 (N l),l⟩)
abbrev Aw:List (ℕ×ℕ):=[(24966,4)]
abbrev fS:List E:=V 158118 16548 Aw (B 3959)
abbrev iD (k:ℕ) (s:J):Bool:=!T 158118 16548 141570 0xfffff 32 k s.ls s.pz s.ws
abbrev kD:List J:=((a6 158118 [] fS).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev Ax:List (ℕ×ℕ):=[(5370040320,4)]
abbrev fT:List E:=V 22554169344 1079328768 Ax (B 4031)
abbrev iE (k:ℕ) (s:J):Bool:=!T 22554169344 1079328768 21474840576 0x3ffff 32 k s.ls s.pz s.ws
abbrev kE:List J:=((a6 22554169344 [] fT).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Ay:List (ℕ×ℕ):=[(13110400,4)]
abbrev fU:List E:=V 13315200 12649600 Ay (B 4087)
abbrev iF (k:ℕ) (s:J):Bool:=!T 13315200 12649600 665600 0xfffff 32 k s.ls s.pz s.ws
abbrev kF:List J:=((a6 13315200 [] fU).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev Az:List (ℕ×ℕ):=[(158118,7),(637536678,6),(637692288,6)]
abbrev fV:List E:=V 637692326 637550756 Az (B 3967)
abbrev iG (k:ℕ) (s:J):Bool:=!T 637692326 637550756 141570 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev kG:List J:=((a6 637692326 [] fV).filter (X 0x7ffffffff 133152 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (N l),l⟩)
abbrev Ba:List (ℕ×ℕ):=[(637692326,8),(839068850,8),(158118,7),(637692288,6),(369190272,6),(369100182,6),(208050,6),(91542,6),(839065650,6)]
abbrev fW:List E:=V 906194358 637617316 Ba (B 3967)
abbrev iH (k:ℕ) (s:J):Bool:=!T 906194358 637617316 268577042 0x7fffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev kH:List J:=((a6 906194358 [] fW).filter (X 0x7fffffffffffffff 9150170671482912 10007999171930209 9)).map (fun l=>⟨0,Nat.sub 10007999171930209 (N l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(906194304,8),(838864050,7),(872631604,7),(637692326,7),(208050,7),(872631552,6),(839068800,6),(216372,6),(158118,6),(839065650,6)]
abbrev T4:List E:=V 906194358 637617316 T7 (B 2047)
abbrev x4 (k:ℕ) (s:J):Bool:=!T 906194358 637617316 268577042 0x7fffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev X7:List J:=((a6 906194358 [] T4).filter (X 0x7fffffffffffffff 585610922974906400 640511946986760353 9)).map (fun l=>⟨0,Nat.sub 640511946986760353 (N l),l⟩)
abbrev x5:List J:=[126,125,123,119,127].map (fun m=>let l:=m0 T4 m;⟨0,Nat.sub 640511946986760353 (N l),l⟩)
abbrev L3:List (ℕ×ℕ):=[(503441280,9)]
abbrev Hd:List E:=V 1040445374 771835044 L3 (B 3567)
abbrev Hu (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jg:List J:=((a6 1040445374 [] Hd).filter (fun l=>d8 1040445374 [] l&&X 0xfffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev L5:List (ℕ×ℕ):=[(738377772,8)]
abbrev He:List E:=V 1040445374 771835044 L5 (B 1535)
abbrev Hv (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jh:List J:=((a6 1040445374 [1056964608] He).filter (fun l=>d8 1040445374 [1056964608] l&&X 0xfffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev L6:List (ℕ×ℕ):=[(1006882620,10)]
abbrev Hf:List E:=V 1040445374 771835044 L6 (B 3582)
abbrev Hw (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ji:List J:=((a6 1040445374 [34905131040,1056964608] Hf).filter (fun l=>d8 1040445374 [34905131040,1056964608] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev L8:List (ℕ×ℕ):=[(503441280,8),(124830,7),(973319866,9),(1006882620,9),(503318430,7),(1006878780,7),(637692326,7),(503441310,9)]
abbrev K7:List E:=V 1040445374 771835044 L8 (B 3583)
abbrev h6 (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev N7:List J:=((a6 1040445374 [63,34905131040,1056964608] K7).filter (fun l=>d8 1040445374 [63,34905131040,1056964608] l&&X 0xfffffffffffffffffffffffff 142971416741920 147578893506786 10 l)).map (fun l=>⟨0,Nat.sub 147578893506786 (N l),l⟩)
abbrev j0:List J:=[253,251,255].map (fun m=>let l:=m0 K7 m;⟨0,Nat.sub 147578893506786 (N l),l⟩)
abbrev y9:List J:=((j0.drop 1).take 1).flatMap (g8 1040445374 0xfffffffffffffffffffffffff 142971416741920 9)
abbrev z3:List J:=(j0.drop 2).flatMap (g8 1040445374 0xfffffffffffffffffffffffff 142971416741920 9)
abbrev M0:List (ℕ×ℕ):=[(369190294,9)]
abbrev Hg:List E:=V 1040445374 771835044 M0 (B 3839)
abbrev Hx (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jj:List J:=((a6 1040445374 [8726282760] Hg).filter (fun l=>d8 1040445374 [8726282760] l&&X 0xfffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev M1:List (ℕ×ℕ):=[(906194358,10)]
abbrev Hh:List E:=V 1040445374 771835044 M1 (B 3967)
abbrev Hy (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jk:List J:=((a6 1040445374 [4363141380,8726282760] Hh).filter (fun l=>d8 1040445374 [4363141380,8726282760] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev M2:List (ℕ×ℕ):=[(906194358,10)]
abbrev Hi:List E:=V 1040445374 771835044 M2 (B 2047)
abbrev Hz (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jl:List J:=((a6 1040445374 [2181570690,4363141380,8726282760] Hi).filter (fun l=>d8 1040445374 [2181570690,4363141380,8726282760] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev K1:List (ℕ×ℕ):=[(839068850,8),(1006882620,9),(224694,8),(469878556,7),(839065650,6),(469763868,6),(839068800,6),(637692326,7)]
abbrev K0:List E:=V 1040445374 771835044 K1 F
abbrev i6 (k:ℕ) (s:J):Bool:=!T 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev K6:List J:=((a6 1040445374 [34905131040,2181570690,4363141380,8726282760] K0).filter (fun l=>d8 1040445374 [34905131040,2181570690,4363141380,8726282760] l&&X 0xfffffffffffffffffffffffff 142971416741920 156444797053026 10 l)).map (fun l=>⟨0,Nat.sub 156444797053026 (N l),l⟩)
abbrev j8:List J:=[382,510,381,509,379,507,375,503,383,511].map (fun m=>let l:=m0 K0 m;⟨0,Nat.sub 156444797053026 (N l),l⟩)
abbrev y6:List J:=(j8.drop 9).flatMap (g8 1040445374 0xfffffffffffffffffffffffff 142971416741920 9)
abbrev T8:List (ℕ×ℕ):=[(335627520,4)]
abbrev Tt:List E:=V 352408896 83969088 T8 (B 4015)
abbrev Ws (k:ℕ) (s:J):Bool:=!T 352408896 83969088 268439808 0x3ffff 32 k s.ls s.pz s.ws
abbrev Zt:List J:=((a6 352408896 [] Tt).filter (X 0x3ffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(306709632,4)]
abbrev Tu:List E:=V 323749056 54789312 T9 (B 4015)
abbrev Wt (k:ℕ) (s:J):Bool:=!T 323749056 54789312 268959744 0x3fff 32 k s.ls s.pz s.ws
abbrev Zu:List J:=((a6 323749056 [] Tu).filter (X 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(1835456,4)]
abbrev Tv:List E:=V 119275968 118751424 U0 (B 4087)
abbrev Wu (k:ℕ) (s:J):Bool:=!T 119275968 118751424 524544 0x3fff 32 k s.ls s.pz s.ws
abbrev Zv:List J:=((a6 119275968 [] Tv).filter (X 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(374867328,7),(357827904,6),(119275968,6)]
abbrev Tw:List E:=V 391906752 122946752 U1 (B 3831)
abbrev Wv (k:ℕ) (s:J):Bool:=!T 391906752 122946752 268960000 0x7ffffff 133152 k s.ls s.pz s.ws
abbrev Zw:List J:=((a6 391906752 [] Tw).filter (X 0x7ffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (N l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(5368729920,4)]
abbrev Tx:List E:=V 7516221888 1073758400 U2 (B 3807)
abbrev Ww (k:ℕ) (s:J):Bool:=!T 7516221888 1073758400 6442463488 0xfffff 32 k s.ls s.pz s.ws
abbrev Zx:List J:=((a6 7516221888 [] Tx).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(22548665664,7),(7516221888,6),(20401173696,6)]
abbrev Ty:List E:=V 24696157632 1073824960 U3 (B 3999)
abbrev Wx (k:ℕ) (s:J):Bool:=!T 24696157632 1073824960 23622332672 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev Zy:List J:=((a6 24696157632 [] Ty).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (N l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(87381,6),(116508,5),(54093,5),(104025,5)]
abbrev Tz:List E:=V 120669 83013 U4 F
abbrev Wy (k:ℕ) (s:J):Bool:=!T 120669 83013 37656 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev Zz:List J:=((a6 120669 [] Tz).filter (X 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨0,Nat.sub 8788064 (N l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(9320640,5)]
abbrev Ua:List E:=V 13581504 12911808 U5 F
abbrev Wz (k:ℕ) (s:J):Bool:=!T 13581504 12911808 669696 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev aA:List J:=((a6 13581504 [] Ua).filter (X 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev M3:List (ℕ×ℕ):=[(23991510400,8),(22900987200,8),(20719939584,7),(22548665664,6)]
abbrev Hj:List E:=V 25082033600 1191265472 M3 (B 3039)
abbrev Ia (k:ℕ) (s:J):Bool:=!T 25082033600 1191265472 23890768128 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Jm:List J:=((a6 25082033600 [] Hj).filter (fun l=>d8 25082033600 [] l&&X 0x7fffffffffffffff 8521760 9316449 9 l)).map (fun l=>⟨0,Nat.sub 9316449 (N l),l⟩)
abbrev M4:List (ℕ×ℕ):=[(23991510400,8),(22900987200,8),(7516221888,7),(25082032128,7)]
abbrev Hk:List E:=V 25082033600 1191265472 M4 (B 3807)
abbrev Ib (k:ℕ) (s:J):Bool:=!T 25082033600 1191265472 23890768128 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Jn:List J:=((a6 25082033600 [17452565520] Hk).filter (fun l=>d8 25082033600 [17452565520] l&&X 0x7fffffffffffffff 8521760 9054305 9 l)).map (fun l=>⟨0,Nat.sub 9054305 (N l),l⟩)
abbrev M5:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Hl:List E:=V 25082033600 1191265472 M5 (B 3999)
abbrev Ic (k:ℕ) (s:J):Bool:=!T 25082033600 1191265472 23890768128 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jo:List J:=((a6 25082033600 [4363141380,17452565520] Hl).filter (fun l=>d8 25082033600 [4363141380,17452565520] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev M6:List (ℕ×ℕ):=[(22900987200,8),(23991510400,7),(20719939584,6),(7516221888,6),(25081939392,6),(25082032128,7),(24696157632,7)]
abbrev K8:List E:=V 25082033600 1191265472 M6 (B 4063)
abbrev x0 (k:ℕ) (s:J):Bool:=!T 25082033600 1191265472 23890768128 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev N8:List J:=((a6 25082033600 [1090785345,4363141380,17452565520] K8).filter (fun l=>d8 25082033600 [1090785345,4363141380,17452565520] l&&X 0x7fffffffffffffff 2233928386592 2373565954209 9 l)).map (fun l=>⟨0,Nat.sub 2373565954209 (N l),l⟩)
abbrev x1:List J:=[111,127].map (fun m=>let l:=m0 K8 m;⟨0,Nat.sub 2373565954209 (N l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(5368729605,4)]
abbrev Ub:List E:=V 48318566445 1073758245 U6 (B 3551)
abbrev Xa (k:ℕ) (s:J):Bool:=!T 48318566445 1073758245 47244808200 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev aB:List J:=((a6 48318566445 [] Ub).filter (X 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(61218459648,7),(48330362880,7),(31138631709,7)]
abbrev Uc:List E:=V 65514491965 1087717413 U7 (B 3551)
abbrev Xb (k:ℕ) (s:J):Bool:=!T 65514491965 1087717413 64426774552 0xfffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev aC:List J:=((a6 65514491965 [] Uc).filter (X 0xfffffffffffffffffffffffff 133152 141474 9)).map (fun l=>⟨0,Nat.sub 141474 (N l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(48330362880,7)]
abbrev Ud:List E:=V 49085337645 1838432293 U8 (B 3551)
abbrev Xc (k:ℕ) (s:J):Bool:=!T 49085337645 1838432293 47246905352 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev aD:List J:=((a6 49085337645 [] Ud).filter (X 0xffffffffffffffffffffffff 32 33 8)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(28991141568,7),(28353603200,7),(27263078400,6)]
abbrev Ue:List E:=V 29444126400 1258357952 U9 (B 3551)
abbrev Xd (k:ℕ) (s:J):Bool:=!T 29444126400 1258357952 28185768448 0xffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev aE:List J:=((a6 29444126400 [] Ue).filter (X 0xffffffffffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (N l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(23991509014,7),(24696156183,7),(20719939584,6),(22900985856,6),(23991508992,5)]
abbrev Uf:List E:=V 25082032151 1191264261 V0 (B 4063)
abbrev Xe (k:ℕ) (s:J):Bool:=!T 25082032151 1191264261 23890767890 0xffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev aF:List J:=((a6 25082032151 [] Uf).filter (X 0xffffffffffffffff 545392672 596256865 8)).map (fun l=>⟨0,Nat.sub 596256865 (N l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(65447116860,10),(65514491965,10),(49085337645,9),(66537652285,9),(62174760960,9),(31625170973,9)]
abbrev T5:List E:=V 66537902141 1842692133 V1 (B 3551)
abbrev v3 (k:ℕ) (s:J):Bool:=!T 66537902141 1842692133 64695210008 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev X8:List J:=((a6 66537902141 [] T5).filter (X 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 37086701665 11)).map (fun l=>⟨0,Nat.sub 37086701665 (N l),l⟩)
abbrev x6:List J:=[255].map (fun m=>let l:=m0 T5 m;⟨0,Nat.sub 37086701665 (N l),l⟩)
abbrev A3:List J:=x6.flatMap (g8 66537902141 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 10)
abbrev V2:List (ℕ×ℕ):=[(3461952,5)]
abbrev Ug:List E:=V 11983680 9715776 V2 (B 3575)
abbrev Xf (k:ℕ) (s:J):Bool:=!T 11983680 9715776 2267904 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev aG:List J:=((a6 11983680 [] Ug).filter (X 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(9177280,4)]
abbrev Uh:List E:=V 9320640 8650944 V3 (B 4087)
abbrev Xg (k:ℕ) (s:J):Bool:=!T 9320640 8650944 669696 0xfffff 32 k s.ls s.pz s.ws
abbrev aH:List J:=((a6 9320640 [] Uh).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(61218459648,7),(61083746304,6),(426086400,6),(954433536,6),(27269529600,6)]
abbrev T6:List E:=V 62174760960 1774518272 V4 (B 3575)
abbrev v4 (k:ℕ) (s:J):Bool:=!T 62174760960 1774518272 60400242688 0xffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev X9:List J:=((a6 62174760960 [] T6).filter (X 0xffffffffffffffff 545392672 596523234 9)).map (fun l=>⟨0,Nat.sub 596523234 (N l),l⟩)
abbrev x7:List J:=[63].map (fun m=>let l:=m0 T6 m;⟨0,Nat.sub 596523234 (N l),l⟩)
abbrev A4:List J:=x7.flatMap (g8 62174760960 0xffffffffffffffff 545392672 8)
abbrev V5:List (ℕ×ℕ):=[(1597824,4)]
abbrev Ui:List E:=V 10119552 9453696 V5 (B 3959)
abbrev Xh (k:ℕ) (s:J):Bool:=!T 10119552 9453696 665856 0xfffff 32 k s.ls s.pz s.ws
abbrev aI:List J:=((a6 10119552 [] Ui).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(10119552,7),(9320640,6),(1864128,6)]
abbrev Uj:List E:=V 10385856 9715904 V6 (B 3959)
abbrev Xi (k:ℕ) (s:J):Bool:=!T 10385856 9715904 669952 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev aJ:List J:=((a6 10385856 [] Uj).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (N l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(419532800,4)]
abbrev Uk:List E:=V 419534400 151061568 V7 (B 4015)
abbrev Xj (k:ℕ) (s:J):Bool:=!T 419534400 151061568 268472832 0xfffff 32 k s.ls s.pz s.ws
abbrev aK:List J:=((a6 419534400 [] Uk).filter (X 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(352408896,7),(419534400,7),(218157888,6),(486658048,5)]
abbrev Ul:List E:=V 486659904 218186816 V8 (B 4015)
abbrev Xk (k:ℕ) (s:J):Bool:=!T 486659904 218186816 268473088 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev aL:List J:=((a6 486659904 [] Ul).filter (X 0x7ffffffff 8521760 9316449 8)).map (fun l=>⟨0,Nat.sub 9316449 (N l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(5591061,6),(22554169344,6)]
abbrev Um:List E:=V 22554169365 1079328773 V9 (B 4023)
abbrev Xl (k:ℕ) (s:J):Bool:=!T 22554169365 1079328773 21474840592 0xffffffff 2080 k s.ls s.pz s.ws
abbrev aM:List J:=((a6 22554169365 [] Um).filter (X 0xffffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(323749056,6),(119275968,6)]
abbrev Un:List E:=V 391906752 122946752 W0 (B 4023)
abbrev Xm (k:ℕ) (s:J):Bool:=!T 391906752 122946752 268960000 0x7ffffff 2080 k s.ls s.pz s.ws
abbrev aN:List J:=((a6 391906752 [] Un).filter (X 0x7ffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (N l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(22554170688,8),(22554169365,8),(5592405,8)]
abbrev Uo:List E:=V 22554170709 1079329861 W1 (B 4023)
abbrev Xn (k:ℕ) (s:J):Bool:=!T 22554170709 1079329861 21474840848 0x3ffffffffffff 133152 k s.ls s.pz s.ws
abbrev aO:List J:=((a6 22554170709 [] Uo).filter (X 0x3ffffffffffff 133152 137313 9)).map (fun l=>⟨0,Nat.sub 137313 (N l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(954204160,4)]
abbrev Up:List E:=V 61083746304 683671552 W2 (B 4055)
abbrev Xo (k:ℕ) (s:J):Bool:=!T 61083746304 683671552 60400074752 0xfffff 32 k s.ls s.pz s.ws
abbrev aP:List J:=((a6 61083746304 [] Up).filter (X 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev W3:List (ℕ×ℕ):=[]
abbrev Uq:List E:=V 10918464 8650816 W3 (B 3061)
abbrev Xp (k:ℕ) (s:J):Bool:=!T 10918464 8650816 2267648 0x3ffff 0 k s.ls s.pz s.ws
abbrev aQ:List J:=((a6 10918464 [] Uq).filter (X 0x3ffff 0 0 8)).map (fun l=>⟨0,Nat.sub 0 (N l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(18253681728,4)]
abbrev Ur:List E:=V 52626398272 1086653504 W4 (B 4087)
abbrev Xq (k:ℕ) (s:J):Bool:=!T 52626398272 1086653504 51539744768 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev aR:List J:=((a6 52626398272 [] Ur).filter (X 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(5768598,6),(1835463,5)]
abbrev Us:List E:=V 6030807 5506245 W5 F
abbrev Xr (k:ℕ) (s:J):Bool:=!T 6030807 5506245 524562 0xffffffff 2080 k s.ls s.pz s.ws
abbrev aS:List J:=((a6 6030807 [] Us).filter (X 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (N l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(52626398272,7),(13048945,7),(52626395185,7)]
abbrev Ut:List E:=V 52626398321 1086653537 W6 (B 4087)
abbrev Xs (k:ℕ) (s:J):Bool:=!T 52626398321 1086653537 51539744784 0x3fffffffffffff 133152 k s.ls s.pz s.ws
abbrev aT:List J:=((a6 52626398321 [] Ut).filter (X 0x3fffffffffffff 133152 137313 8)).map (fun l=>⟨0,Nat.sub 137313 (N l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(419432000,4)]
abbrev Uu:List E:=V 419432025 150996033 W7 (B 4015)
abbrev Xt (k:ℕ) (s:J):Bool:=!T 419432025 150996033 268435992 0xfffff 32 k s.ls s.pz s.ws
abbrev aU:List J:=((a6 419432025 [] Uu).filter (X 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(9853248,6)]
abbrev Uv:List E:=V 11983680 9715776 W8 (B 3831)
abbrev Xu (k:ℕ) (s:J):Bool:=!T 11983680 9715776 2267904 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev aV:List J:=((a6 11983680 [] Uv).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(323749056,6),(425985600,5)]
abbrev Uw:List E:=V 460064448 189007040 W9 (B 4023)
abbrev Xv (k:ℕ) (s:J):Bool:=!T 460064448 189007040 271057408 0xffffffff 2080 k s.ls s.pz s.ws
abbrev aW:List J:=((a6 460064448 [] Uw).filter (X 0xffffffff 2080 2209 7)).map (fun l=>⟨0,Nat.sub 2209 (N l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(18253681728,4)]
abbrev Ux:List E:=V 52626398272 1086653504 X0 (B 2039)
abbrev Xw (k:ℕ) (s:J):Bool:=!T 52626398272 1086653504 51539744768 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev aX:List J:=((a6 52626398272 [] Ux).filter (X 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (N l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(835132480,8),(52626398272,8),(53448478720,7),(834931776,6)]
abbrev Uy:List E:=V 53448481856 1640301632 X1 (B 2039)
abbrev Xx (k:ℕ) (s:J):Bool:=!T 53448481856 1640301632 51808180224 0x3fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev aY:List J:=((a6 53448481856 [] Uy).filter (X 0x3fffffffffffff 8521760 9316449 9)).map (fun l=>⟨0,Nat.sub 9316449 (N l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(954207744,6),(477103872,6),(886050048,5)]
abbrev Uz:List E:=V 1022365440 751830016 X2 (B 4087)
abbrev Xy (k:ℕ) (s:J):Bool:=!T 1022365440 751830016 270535424 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev aZ:List J:=((a6 1022365440 [] Uz).filter (X 0x7ffffffff 133152 137248 6)).map (fun l=>⟨0,Nat.sub 137248 (N l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(971476992,7),(971247168,7),(835132480,7),(426086400,6),(954433536,6),(835129344,5)]
abbrev Va:List E:=V 971480640 700777536 X3 (B 4087)
abbrev Xz (k:ℕ) (s:J):Bool:=!T 971480640 700777536 270703104 0x7fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev bA:List J:=((a6 971480640 [] Va).filter (X 0x7fffffffffffffff 34905131040 38160439393 8)).map (fun l=>⟨0,Nat.sub 38160439393 (N l),l⟩)
abbrev X4:List (ℕ×ℕ):=[(104025,5)]
abbrev Vb:List E:=V 112347 66753 X4 F
abbrev Ya (k:ℕ) (s:J):Bool:=!T 112347 66753 45594 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev bB:List J:=((a6 112347 [] Vb).filter (X 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(53448478720,7),(54774411264,6),(54539059200,6),(323825664,6),(852172800,6),(20724842496,6),(835129344,5),(20406153216,5)]
abbrev Vc:List E:=V 55630049280 1673854976 X5 (B 4087)
abbrev Yb (k:ℕ) (s:J):Bool:=!T 55630049280 1673854976 53956194304 0xffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev bC:List J:=((a6 55630049280 [] Vc).filter (X 0xffffffffffffffff 142971416741920 156373896276129 8)).map (fun l=>⟨0,Nat.sub 156373896276129 (N l),l⟩)
abbrev X6:List (ℕ×ℕ):=[(117469639,7),(62415,7),(218157901,6)]
abbrev Vd:List E:=V 251720655 251674821 X6 F
abbrev Yc (k:ℕ) (s:J):Bool:=!T 251720655 251674821 45834 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev bD:List J:=((a6 251720655 [] Vd).filter (X 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨0,Nat.sub 137248 (N l),l⟩)
abbrev M7:List (ℕ×ℕ):=[(61083746304,8)]
abbrev Hm:List E:=V 62174764608 1774519360 M7 (B 3031)
abbrev Id (k:ℕ) (s:J):Bool:=!T 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jp:List J:=((a6 62174764608 [] Hm).filter (fun l=>d8 62174764608 [] l&&X 0xfffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (N l),l⟩)
abbrev M8:List (ℕ×ℕ):=[(10918464,9)]
abbrev Hn:List E:=V 62174764608 1774519360 M8 (B 3061)
abbrev Ie (k:ℕ) (s:J):Bool:=!T 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jq:List J:=((a6 62174764608 [67645734912] Hn).filter (fun l=>d8 62174764608 [67645734912] l&&X 0xfffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (N l),l⟩)
abbrev M9:List (ℕ×ℕ):=[(954433536,7),(426086400,7),(53448481856,9),(954207744,7),(61218459648,7),(822287424,7)]
abbrev Ho:List E:=V 62174764608 1774519360 M9 (B 3063)
abbrev If (k:ℕ) (s:J):Bool:=!T 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Jr:List J:=((a6 62174764608 [4032,67645734912] Ho).filter (fun l=>d8 62174764608 [4032,67645734912] l&&X 0xfffffffffffffffffffffffff 34905131040 38177478883 10 l)).map (fun l=>⟨0,Nat.sub 38177478883 (N l),l⟩)
abbrev N0:List (ℕ×ℕ):=[(62174760960,10)]
abbrev Hp:List E:=V 62174764608 1774519360 N0 (B 3575)
abbrev Ig (k:ℕ) (s:J):Bool:=!T 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Js:List J:=((a6 62174764608 [17452565520] Hp).filter (fun l=>d8 62174764608 [17452565520] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev N1:List (ℕ×ℕ):=[(53448481856,10)]
abbrev Hq:List E:=V 62174764608 1774519360 N1 (B 2039)
abbrev Ih (k:ℕ) (s:J):Bool:=!T 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Jt:List J:=((a6 62174764608 [8726282760,17452565520] Hq).filter (fun l=>d8 62174764608 [8726282760,17452565520] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (N l),l⟩)
abbrev N2:List (ℕ×ℕ):=[(53448481856,9),(971480640,9),(62174760960,9),(52626398272,7),(27269632000,7),(62174531136,8),(53448478720,7),(835132480,7)]
abbrev K9:List E:=V 62174764608 1774519360 N2 (B 4087)
abbrev i7 (k:ℕ) (s:J):Bool:=!T 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev N9:List J:=((a6 62174764608 [34905131040,8726282760,17452565520] K9).filter (fun l=>d8 62174764608 [34905131040,8726282760,17452565520] l&&X 0xfffffffffffffffffffffffff 142971416741920 156373913311329 10 l)).map (fun l=>⟨0,Nat.sub 156373913311329 (N l),l⟩)
abbrev k7:List J:=[239,255].map (fun m=>let l:=m0 K9 m;⟨0,Nat.sub 156373913311329 (N l),l⟩)
abbrev z4:List J:=(k7.take 1).flatMap (g8 62174764608 0xfffffffffffffffffffffffff 142971416741920 9)
abbrev z5:List J:=(k7.drop 1).flatMap (g8 62174764608 0xfffffffffffffffffffffffff 142971416741920 9)
abbrev O1:List (ℕ×ℕ):=[(54539062450,10)]
abbrev Kw:List E:=V 68719476735 1876247781 O1 (B 2015)
abbrev O2:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Kx:List E:=V 68719476735 1876247781 O2 (B 2031)
abbrev O3:List (ℕ×ℕ):=[(869010624,9)]
abbrev Ky:List E:=V 68719476735 1876247781 O3 (B 2039)
abbrev O4:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Kz:List E:=V 68719476735 1876247781 O4 (B 2043)
abbrev O5:List (ℕ×ℕ):=[(1040445374,11)]
abbrev La:List E:=V 68719476735 1876247781 O5 (B 2045)
abbrev O6:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lb:List E:=V 68719476735 1876247781 O6 (B 2046)
abbrev O7:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lc:List E:=V 68719476735 1876247781 O7 (B 2047)
abbrev O8:List (ℕ×ℕ):=[(25082033600,10)]
abbrev Ld:List E:=V 68719476735 1876247781 O8 (B 3039)
abbrev O9:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Le:List E:=V 68719476735 1876247781 O9 (B 3055)
abbrev P0:List (ℕ×ℕ):=[(391906752,9)]
abbrev Lf:List E:=V 68719476735 1876247781 P0 (B 3063)
abbrev P1:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lg:List E:=V 68719476735 1876247781 P1 (B 3067)
abbrev P2:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lh:List E:=V 68719476735 1876247781 P2 (B 3069)
abbrev P3:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Li:List E:=V 68719476735 1876247781 P3 (B 3070)
abbrev P4:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lj:List E:=V 68719476735 1876247781 P4 (B 3071)
abbrev P5:List (ℕ×ℕ):=[(66537902141,12)]
abbrev Lk:List E:=V 68719476735 1876247781 P5 (B 3551)
abbrev P6:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Ll:List E:=V 68719476735 1876247781 P6 (B 3567)
abbrev P7:List (ℕ×ℕ):=[(62174760960,10)]
abbrev Lm:List E:=V 68719476735 1876247781 P7 (B 3575)
abbrev P8:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Ln:List E:=V 68719476735 1876247781 P8 (B 3579)
abbrev P9:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lo:List E:=V 68719476735 1876247781 P9 (B 3581)
abbrev Q0:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lp:List E:=V 68719476735 1876247781 Q0 (B 3582)
abbrev Q1:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lq:List E:=V 68719476735 1876247781 Q1 (B 3583)
abbrev Q2:List (ℕ×ℕ):=[(25082033600,10)]
abbrev Lr:List E:=V 68719476735 1876247781 Q2 (B 3807)
abbrev Q3:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Ls:List E:=V 68719476735 1876247781 Q3 (B 3823)
abbrev Q4:List (ℕ×ℕ):=[(391906752,9)]
abbrev Lt:List E:=V 68719476735 1876247781 Q4 (B 3831)
abbrev Q5:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lu:List E:=V 68719476735 1876247781 Q5 (B 3835)
abbrev Q6:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lv:List E:=V 68719476735 1876247781 Q6 (B 3837)
abbrev Q7:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lw:List E:=V 68719476735 1876247781 Q7 (B 3838)
abbrev Q8:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lx:List E:=V 68719476735 1876247781 Q8 (B 3839)
abbrev Q9:List (ℕ×ℕ):=[(25082033600,10)]
abbrev Ly:List E:=V 68719476735 1876247781 Q9 (B 3935)
abbrev R0:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Lz:List E:=V 68719476735 1876247781 R0 (B 3951)
abbrev R1:List (ℕ×ℕ):=[(10385856,9)]
abbrev Ma:List E:=V 68719476735 1876247781 R1 (B 3959)
abbrev R2:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Mb:List E:=V 68719476735 1876247781 R2 (B 3963)
abbrev R3:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Mc:List E:=V 68719476735 1876247781 R3 (B 3965)
abbrev R4:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Md:List E:=V 68719476735 1876247781 R4 (B 3966)
abbrev R5:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Me:List E:=V 68719476735 1876247781 R5 (B 3967)
abbrev R6:List (ℕ×ℕ):=[(22548665685,9)]
abbrev Mf:List E:=V 68719476735 1876247781 R6 (B 3999)
abbrev R7:List (ℕ×ℕ):=[(486659904,9)]
abbrev Mg:List E:=V 68719476735 1876247781 R7 (B 4015)
abbrev R8:List (ℕ×ℕ):=[(22554170709,10)]
abbrev Mh:List E:=V 68719476735 1876247781 R8 (B 4023)
abbrev R9:List (ℕ×ℕ):=[(22548665685,9)]
abbrev Mi:List E:=V 68719476735 1876247781 R9 (B 4027)
abbrev S0:List (ℕ×ℕ):=[(22548665685,9)]
abbrev Mj:List E:=V 68719476735 1876247781 S0 (B 4029)
abbrev S1:List (ℕ×ℕ):=[(22548665685,9)]
abbrev Mk:List E:=V 68719476735 1876247781 S1 (B 4030)
abbrev S2:List (ℕ×ℕ):=[(22548665685,9)]
abbrev Ml:List E:=V 68719476735 1876247781 S2 (B 4031)
abbrev S3:List (ℕ×ℕ):=[(25082033600,10)]
abbrev Mm:List E:=V 68719476735 1876247781 S3 (B 4063)
abbrev S4:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Mn:List E:=V 68719476735 1876247781 S4 (B 4079)
abbrev S5:List (ℕ×ℕ):=[(62174764608,11)]
abbrev Mo:List E:=V 68719476735 1876247781 S5 (B 4087)
abbrev S6:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Mp:List E:=V 68719476735 1876247781 S6 (B 4091)
abbrev S7:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Mq:List E:=V 68719476735 1876247781 S7 (B 4093)
abbrev S8:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Mr:List E:=V 68719476735 1876247781 S8 (B 4094)
abbrev S9:List (ℕ×ℕ):=[(1040445374,11)]
abbrev Ms:List E:=V 68719476735 1876247781 S9 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mM:Y 455 197 258 0xff 0 0 3 Bv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mN:Y 54539062400 583009408 53956052992 0xfffffffff 32 35 7 y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mO:Y 53700201650 12584096 53687617554 0x7ffffffff 32 35 7 Bw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mP:Y 54093 16453 37640 0xfffff 32 32 4 Bx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mQ:Y 53700406400 12649600 53687756800 0x7ffffffff 32 33 6 By=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fX:Y 54539062450 583009440 53956053010 0xffffffffffffff 8521760 9050209 9 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fY:Y 1430 1156 274 0x1ff 0 0 3 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:Y 22548664341 1073823749 21474840592 0xfffff 32 34 6 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:Y 87381 83013 4368 0x3ffff 32 33 5 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:Y 1495 1221 274 0x7fff 32 32 4 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:Y 22548665685 1073824837 21474840848 0x7ffffffff 545392672 596519009 8 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gD:Y 738377772 738213924 163848 0x3ffff 0 0 7 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gE:Y 158118 16548 141570 0xfffff 32 33 5 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gF:Y 1006882620 738280484 268602136 0xffffffffffffffff 8521760 9320673 9 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gG:Y 29127 16581 12546 0xfffff 32 33 5 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gH:Y 22548665685 1073824837 21474840848 0x7ffffffff 8521760 9320545 7 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gI:Y 62415 16581 45834 0x7ffffffff 2080 2144 6 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:Y 224694 83108 141586 0xfffffffff 142971416741920 156374986528865 7 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gK:Y 939757112 671155232 268601880 0x7ffffffff 545392672 579479584 6 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gL:Y 973319866 704709792 268610074 0x7fffffffffffffff 2233928386592 2510987860064 8 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM:Y 1835463 1310917 524546 0x3ffff 32 32 4 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:Y 14159286 13632676 526610 0x7ffffffff 545392672 579475488 6 Ar=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gO:Y 14380416 13714560 665856 0x7ffffffff 32 32 6 As=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gP:Y 956538489 687932513 268605976 0xffffffffffffffff 585610922974906400 640226004170053729 8 At=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gQ:Y 162279 16613 145666 0xfffffffff 2080 2080 6 Au=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gR:Y 24696157655 1073824965 23622332690 0xffffffffffffffff 8521760 9050208 8 Av=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:Y 158118 16548 141570 0xfffff 32 34 6 Aw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:Y 22554169344 1079328768 21474840576 0x3ffff 32 33 5 Ax=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:Y 13315200 12649600 665600 0xfffff 32 33 5 Ay=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gV:Y 637692326 637550756 141570 0x7ffffffff 133152 137312 7 Az=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gW:Y 906194358 637617316 268577042 0x7fffffffffffffff 9150170671482912 10007999171930209 9 Ba=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:Y 906194358 637617316 268577042 0x7fffffffffffffff 585610922974906400 640511946986760353 9 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 33 10 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 34 10 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 32 10 L6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 142971416741920 147578893506786 10 L8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 33 10 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 32 10 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 32 32 10 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:Y 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 142971416741920 156444797053026 10 K1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:Y 352408896 83969088 268439808 0x3ffff 32 34 6 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:Y 323749056 54789312 268959744 0x3fff 32 33 5 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:Y 119275968 118751424 524544 0x3fff 32 33 5 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:Y 391906752 122946752 268960000 0x7ffffff 133152 141473 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:Y 7516221888 1073758400 6442463488 0xfffff 32 34 6 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vk:Y 24696157632 1073824960 23622332672 0xfffffffff 133152 141473 8 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vl:Y 120669 83013 37656 0xfffffffff 8521760 8788064 6 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vm:Y 13581504 12911808 669696 0x7ffffffff 32 32 5 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:Y 25082033600 1191265472 23890768128 0x7fffffffffffffff 8521760 9316449 9 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:Y 25082033600 1191265472 23890768128 0x7fffffffffffffff 8521760 9054305 9 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:Y 25082033600 1191265472 23890768128 0x7fffffffffffffff 32 32 9 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:Y 25082033600 1191265472 23890768128 0x7fffffffffffffff 2233928386592 2373565954209 9 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:Y 48318566445 1073758245 47244808200 0x7ffffffff 32 34 6 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:Y 65514491965 1087717413 64426774552 0xfffffffffffffffffffffffff 133152 141474 9 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:Y 49085337645 1838432293 47246905352 0xffffffffffffffffffffffff 32 33 8 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vq:Y 29444126400 1258357952 28185768448 0xffffffffffffffff 133152 141409 8 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vr:Y 25082032151 1191264261 23890767890 0xffffffffffffffff 545392672 596256865 8 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:Y 66537902141 1842692133 64695210008 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 37086701665 11 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:Y 11983680 9715776 2267904 0x7ffffffff 32 33 6 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:Y 9320640 8650944 669696 0xfffff 32 33 5 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:Y 62174760960 1774518272 60400242688 0xffffffffffffffff 545392672 596523234 9 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:Y 10119552 9453696 665856 0xfffff 32 34 6 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vx:Y 10385856 9715904 669952 0xfffffffff 133152 141473 8 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vy:Y 419534400 151061568 268472832 0xfffff 32 34 6 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vz:Y 486659904 218186816 268473088 0x7ffffffff 8521760 9316449 8 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wa:Y 22554169365 1079328773 21474840592 0xffffffff 2080 2145 7 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:Y 391906752 122946752 268960000 0x7ffffff 2080 2145 7 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:Y 22554170709 1079329861 21474840848 0x3ffffffffffff 133152 137313 9 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:Y 61083746304 683671552 60400074752 0xfffff 32 35 7 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:Y 10918464 8650816 2267648 0x3ffff 0 0 8 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wf:Y 52626398272 1086653504 51539744768 0x7ffffffff 32 34 6 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wg:Y 6030807 5506245 524562 0xffffffff 2080 2144 6 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:Y 52626398321 1086653537 51539744784 0x3fffffffffffff 133152 137313 8 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:Y 419432025 150996033 268435992 0xfffff 32 33 5 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wj:Y 11983680 9715776 2267904 0x7ffffffff 32 32 6 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:Y 460064448 189007040 271057408 0xffffffff 2080 2209 7 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wl:Y 52626398272 1086653504 51539744768 0x7ffffffff 32 35 7 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:Y 53448481856 1640301632 51808180224 0x3fffffffffffff 8521760 9316449 9 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wn:Y 1022365440 751830016 270535424 0x7ffffffff 133152 137248 6 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:Y 971480640 700777536 270703104 0x7fffffffffffffff 34905131040 38160439393 8 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:Y 112347 66753 45594 0x7ffffffff 32 32 5 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wq:Y 55630049280 1673854976 53956194304 0xffffffffffffffff 142971416741920 156373896276129 8 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wr:Y 251720655 251674821 45834 0x7fffffffffffffff 133152 137248 7 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:Y 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 34 10 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:Y 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 33 10 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:Y 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 34905131040 38177478883 10 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:Y 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 32 10 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:Y 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 32 32 10 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:Y 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 142971416741920 156373913311329 10 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((O [(2,7),(7,6),(8,28),(7,0),(6,25),(2,22),(1,19),(0,10)] 306709632 455 F F&&O [(7,8),(8,23),(7,2),(6,22),(2,19),(1,11),(0,10)] 13110400 455 F F)&&(O [(31,34),(19,22),(23,29),(22,28),(19,25),(7,10),(1,4)] 54525955250 53700201650 (B 2015) (B 2015)&&O [(7,14),(2,6),(1,12)] 20805 455 F F))&&((O [(3,9),(9,14),(2,8),(15,35),(14,34),(3,31),(3,12),(2,0),(9,23),(8,22),(0,6),(6,19),(3,11),(2,10),(0,7)] 53700201600 54093 F F&&O [(34,35),(22,23),(10,29),(11,28),(7,25),(11,5),(10,4),(7,1),(5,16),(4,17),(1,13)] 54539059250 53700406400 (B 4063) (B 4063))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&O [(4,10),(4,2),(2,8),(10,34),(8,30),(4,16),(4,1),(2,12),(1,0),(0,7)] 18253680657 1430 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((O [(32,34),(14,16),(2,4),(4,10),(2,8),(0,6)] 22548665664 22548664341 (B 4031) (B 4031)&&O [(7,10),(1,4)] 1365 455 F F)&&(O [(4,10),(4,2),(10,32),(8,1),(2,30),(2,7),(4,14),(2,0),(1,12),(0,6)] 5368729925 1495 F F&&O [(4,8),(10,0),(8,34),(0,30),(4,1),(2,16),(1,12),(0,7)] 18253681745 1495 F F))&&((O [(28,27),(27,26),(28,12),(27,30),(26,6),(12,0),(6,34),(12,25),(10,14),(0,32),(0,2),(6,15),(4,13),(2,9),(0,7)] 503441280 22548665685 (B 4079) (B 4031)&&O [(17,16),(17,15),(17,14),(14,9),(17,4),(16,10),(15,34),(14,22),(4,1),(10,7),(9,31),(8,19),(7,3),(4,11),(3,35),(1,23),(1,2)] 249660 53700201650 (B 3582) (B 2015))&&(O [(4,11),(4,10),(4,5),(2,7),(1,8)] 2470 1430 F F&&O [(2,1),(2,5),(1,29),(5,28),(2,27),(8,7),(7,11),(8,10),(7,9),(5,14),(2,13),(1,17),(2,4),(1,3)] 939527736 158118 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((O [(2,1),(1,5),(1,8),(8,7),(7,11),(5,29),(2,28),(11,27),(8,16),(7,15),(5,14),(2,13),(1,17),(2,4),(1,3)] 939753528 158118 F F&&O [(5,2),(1,28),(2,27),(5,26),(10,7),(7,11),(7,9),(5,4),(4,13),(1,17),(2,14),(1,3)] 469763868 158118 F F)&&(O [(2,1),(1,14),(1,10),(1,7),(4,13),(2,12),(1,6)] 29120 1430 F F&&O [(14,7),(14,6),(13,34),(12,8),(8,32),(7,30),(6,16),(1,4),(0,2)] 22548664341 29127 F F))&&((O [(12,13),(12,14),(12,6),(14,7),(13,34),(12,8),(8,1),(7,32),(6,2),(2,30),(1,16),(0,10)] 22548665664 29127 F F&&O [(4,10),(4,2),(2,8),(10,32),(8,1),(1,30),(1,7),(4,14),(2,12),(1,6)] 5368729920 1430 F F)&&(O [(28,27),(27,26),(28,12),(27,30),(26,6),(12,0),(6,34),(12,25),(10,14),(0,32),(0,2),(6,15),(4,13),(2,9),(0,7)] 503441280 22548665685 (B 3583) (B 4063)&&O [(0,16),(6,10),(0,12),(3,15),(2,14),(1,13),(0,4)] 124830 62415 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((O [(14,16),(13,17),(2,10),(5,7),(2,8),(2,4),(1,11)] 208050 158118 F F&&O [(2,0),(1,17),(0,16),(1,13),(2,14),(0,12),(1,11),(2,10),(1,7),(0,8),(2,6),(1,5),(0,4)] 216372 29127 F F)&&(O [(0,16),(6,10),(0,12),(2,14),(1,13),(0,4)] 91542 29127 F F&&O [(4,2),(4,1),(2,11),(1,10),(4,8),(2,7),(1,5)] 3380 1430 F F))&&((O [(8,11),(2,5)] 3250 1430 F F&&O [(10,16),(4,11),(16,5),(5,29),(4,17),(11,8),(10,2),(8,28),(5,14),(5,7),(4,1),(2,25),(1,13)] 839068850 224694 F F)&&(O [(2,8),(2,10),(10,7),(8,29),(7,28),(4,17),(2,16),(1,11)] 805506048 1430 F F&&O [(10,7),(4,17),(7,16),(1,2),(4,8),(2,11),(1,5)] 199728 1430 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((O [(2,10),(2,4),(10,7),(8,28),(7,27),(4,16),(2,15),(1,9)] 402753024 1430 F F&&O [(8,14),(8,2),(2,7),(14,28),(13,1),(7,27),(2,6),(7,12),(8,25),(7,0),(6,16),(0,9),(1,15),(2,10),(1,3),(0,4)] 436315802 62415 F F)&&(O [(8,6),(6,14),(7,13),(14,28),(13,12),(12,27),(7,2),(7,1),(8,25),(7,0),(6,16),(2,15),(1,10),(0,9)] 436315776 29127 F F&&O [(0,1),(2,23),(1,22),(0,19),(8,11),(6,10),(2,14),(0,12),(2,5),(1,13),(0,4)] 13110450 29127 F F))&&((O [(0,2),(0,1),(2,22),(1,20),(0,19),(6,10),(0,12),(2,14),(1,13),(0,4)] 5768598 29127 F F&&O [(10,20),(4,19),(2,7)] 1573254 1430 F F)&&(O [(18,6),(6,23),(18,22),(6,19),(6,7),(0,1),(7,11),(6,10),(1,20),(0,8),(1,5),(0,4)] 13634868 1835463 F F&&O [(7,8),(8,4),(10,23),(8,1),(7,2),(4,20),(2,19),(1,11)] 9963904 1430 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((O [(5,11),(11,23),(23,29),(5,28),(11,24),(11,17),(17,1),(11,7),(7,19),(11,4),(4,16),(7,12),(5,22),(5,2),(4,8),(2,6),(1,0),(0,20)] 822287473 14159286 F F&&O [(5,23),(2,20),(1,19)] 10119552 158118 F F)&&(O [(20,23),(19,22),(23,29),(22,28),(20,27),(19,24),(9,8),(6,7),(9,11),(8,3),(7,0),(6,10),(5,14),(4,13),(3,17),(0,16)] 956305017 14380416 F F&&O [(13,14),(14,17),(13,16),(1,11),(2,10),(2,7),(1,8),(3,9),(2,5),(1,4),(0,6)] 237177 62415 F F))&&((O [(7,8),(8,6),(7,13),(6,14),(14,29),(13,28),(6,2),(8,24),(7,17),(6,0),(2,16),(1,11),(0,10)] 822287424 29127 F F&&O [(1,5),(5,2),(2,28),(7,11),(1,27),(5,24),(7,8),(11,16),(8,15),(7,12),(5,4),(4,13),(2,17),(2,3),(1,0),(0,14)] 419532825 158118 F F)&&(O [(8,7),(8,6),(7,14),(6,13),(14,28),(13,27),(6,2),(6,1),(8,24),(7,16),(6,0),(2,15),(1,10),(0,9)] 419534400 29127 F F&&O [(20,29),(19,28),(18,24),(8,11),(7,10),(2,5),(1,4)] 822086769 1835463 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((O [(24,26),(6,14),(11,17),(10,16),(9,15),(6,12),(6,8),(0,2)] 1006882620 956538489 F F&&O [(5,2),(1,0),(0,28),(2,27),(5,26),(1,25),(10,7),(7,11),(7,6),(6,9),(5,4),(4,13),(0,17),(2,14),(1,12),(0,3)] 503318430 162279 F F)&&(O [(20,23),(19,22),(23,29),(22,28),(20,27),(19,26),(11,10),(10,15),(11,5),(10,4),(8,3),(7,2),(5,14),(4,13),(3,17),(2,16)] 1006878780 14380416 F F&&O [(16,10),(10,29),(22,26),(16,25),(10,5),(16,2),(5,23),(11,13),(10,1),(1,19),(5,14),(2,20),(1,8)] 637692326 14380416 F F))&&((O [(3,9),(9,15),(3,0),(15,34),(3,6),(0,12),(12,32),(3,2),(9,31),(2,14),(6,16),(0,1),(3,10),(2,7),(1,13),(0,4)] 23622411670 62415 F F&&O [(13,12),(12,15),(14,7),(15,34),(14,6),(13,9),(12,8),(9,32),(8,31),(7,30),(6,16),(1,4),(1,3),(0,2)] 24696156183 62415 F F)&&(O [(13,17),(17,32),(14,7),(13,11),(11,31),(8,1),(7,5),(1,2),(5,30),(2,12),(1,6)] 7516221888 158118 F F&&O [(27,26),(27,25),(28,12),(27,30),(26,6),(25,0),(12,34),(12,15),(10,14),(6,32),(6,9),(4,13),(0,31),(2,7),(0,3)] 503441310 24696157655 (B 3583) (B 4063))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((O [(28,4),(26,0),(25,2),(8,13),(10,16),(8,12),(6,14),(6,7),(4,34),(2,30),(0,32),(0,1)] 369190294 22548665685 (B 3839) (B 4031)&&O [(10,14),(4,13),(2,7)] 24966 1430 F F)&&(O [] 158118 158118 (B 3967) (B 3959)&&O [(2,0),(0,7),(0,1),(8,32),(7,30),(6,20),(2,18),(1,14),(0,12)] 5370040320 455 F F))&&((O [(29,22),(26,20),(25,18),(22,11),(20,8),(18,7),(11,34),(8,32),(7,30),(5,16),(2,14),(1,12)] 637536678 22554169344 (B 3967) (B 4031)&&O [(10,22),(16,29),(22,26),(10,25),(10,13),(16,14),(14,7),(13,19),(10,17),(10,8),(8,11),(7,23)] 637692288 13315200 (B 3967) (B 4087))&&(O [(16,6),(14,10),(10,8),(12,28),(10,0),(8,4),(0,2),(6,26),(4,25),(2,13),(0,7)] 369190272 87381 F F&&O [(1,2),(1,0),(2,28),(0,26),(1,25),(7,6),(6,10),(0,13),(2,14),(1,12),(0,4)] 369100182 29127 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((O [(2,1),(1,5),(1,8),(5,29),(2,11),(11,28),(8,25),(7,16),(5,14),(2,13),(2,4),(1,17)] 839065650 158118 F F&&O [(29,26),(29,30),(28,12),(26,6),(12,0),(6,34),(12,25),(0,32),(10,14),(0,2),(6,17),(4,13),(2,11),(0,7)] 906194304 22548665685 (B 2047) (B 4063))&&(O [(29,28),(29,0),(28,4),(25,2),(11,10),(11,7),(11,12),(10,16),(7,14),(2,30),(4,34),(2,5),(0,32),(0,1)] 838864050 22548664341 (B 2047) (B 4031)&&O [(5,23),(23,29),(11,28),(5,26),(17,4),(11,22),(11,1),(10,7),(4,19),(7,16),(5,2),(4,8),(2,20),(1,14)] 872631604 14159286 F F))&&((O [(14,16),(13,17),(2,10),(5,7),(2,8),(2,4),(1,11)] 208050 158118 (B 2047) (B 3959)&&O [(7,6),(6,1),(1,29),(8,28),(1,13),(0,14),(8,12),(7,26),(6,17),(2,16),(1,11),(0,10)] 872631552 29127 F F)&&(O [(8,6),(6,13),(7,14),(14,29),(13,12),(12,28),(7,2),(8,25),(7,0),(6,17),(2,16),(1,11),(0,10)] 839068800 29127 F F&&O [(8,14),(8,2),(14,28),(8,6),(6,12),(14,0),(2,27),(12,26),(8,16),(6,7),(2,13),(8,1),(7,15),(6,10),(2,9),(1,11),(0,17),(2,5),(1,4),(0,3)] 469878556 162279 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((((B 3567)).all (fun a=>((B 4079)).contains a)&&((B 3583)).all (fun a=>a==63||((B 3582)).contains a))&&(((B 3583)).all (fun a=>a==34905131040||((B 1535)).contains a)&&((B 3583)).all (fun a=>a==1056964608||((B 3567)).contains a)))&&(((F).all (fun a=>a==34905131040||((B 2047)).contains a)&&(F).all (fun a=>a==2181570690||((B 3967)).contains a))&&((F).all (fun a=>a==4363141380||((B 3839)).contains a)&&(F).all (fun a=>a==8726282760||((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((O [(2,6),(8,0),(0,7),(8,1),(7,28),(6,26),(2,16),(1,14),(0,10)] 335627520 455 F F&&O [(10,25),(6,26),(10,24),(8,28),(6,22),(10,20),(8,19),(10,14),(8,12),(6,16),(6,7)] 374867328 352408896 (B 3831) (B 4015))&&(O [(25,26),(19,7),(19,24),(19,20),(18,6),(6,22),(7,28),(7,8),(6,10)] 357827904 323749056 (B 3831) (B 4015)&&O [(8,1),(7,2),(6,0),(2,20),(1,19),(0,18)] 1835456 455 F F))&&((((B 3831)).all (fun a=>((B 4087)).contains a)&&O [(26,29),(20,23),(8,11)] 869010624 391906752 (B 2039) (B 3831))&&(O [(32,35),(32,34),(26,10),(16,23),(14,22),(13,19),(11,8),(10,29),(8,28),(7,25)] 23991510400 54539062400 (B 3039) (B 2015)&&O [(4,28),(2,26),(0,24)] 22900987200 22548665685 (B 4063) (B 4063))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((O [(32,34),(8,7),(7,6),(6,14),(14,28),(8,25),(7,24),(6,16)] 20719939584 7516221888 (B 3039) (B 3807)&&O [(32,35),(26,29),(16,14),(16,22),(14,23),(13,19),(8,11)] 23991510400 54539062400 (B 3807) (B 2015))&&(O [(13,12),(12,17),(14,1),(1,0),(1,5),(1,2),(17,34),(0,7),(14,6),(13,11),(12,8),(11,32),(8,31),(7,30),(6,28),(5,26),(2,25),(1,24),(0,16)] 25082032128 162279 F F&&O [(11,17),(17,23),(23,34),(11,31),(17,30),(17,12),(12,19),(11,6),(7,16),(6,22)] 20401173696 13315200 (B 4031) (B 4087)))&&((((B 3999)).all (fun a=>((B 4031)).contains a)&&((B 3999)).all (fun a=>((B 4031)).contains a))&&(O [(2,0),(0,16),(2,14),(3,15),(0,12),(2,10),(0,8),(3,9),(2,6),(0,4)] 116508 54093 F F&&O [(14,16),(2,10),(2,8),(3,9),(2,4),(0,6)] 104025 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((O [(9,3),(3,12),(3,6),(3,0),(15,34),(0,4),(12,32),(10,14),(9,31),(0,2),(6,28),(4,26),(3,25),(2,13),(0,7)] 23991510400 120669 F F&&O [(13,17),(13,14),(5,2),(17,34),(2,7),(14,31),(13,11),(1,8),(11,30),(8,28),(7,25),(5,24),(2,16),(1,12)] 20719939584 158118 F F)&&(O [(14,8),(8,15),(15,23),(14,19),(2,9),(2,3),(2,12),(9,18),(8,17),(6,0),(3,13),(2,11),(0,7)] 9320640 54093 F F&&O [(17,12),(13,16),(17,19),(16,23),(13,18),(12,22),(23,34),(22,32),(19,31),(18,30),(17,28),(16,26),(13,25),(12,24),(8,11),(7,6),(6,10)] 25081939392 13581504 F F))&&((O [(12,17),(12,14),(17,34),(12,6),(14,7),(13,11),(12,8),(11,32),(8,1),(7,5),(6,2),(5,31),(2,30),(1,16),(0,10)] 24696157632 162279 F F&&((B 3039)).all (fun a=>((B 4063)).contains a))&&(((B 3807)).all (fun a=>((B 4063)).contains a)&&((B 4063)).all (fun a=>a==1090785345||((B 3999)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((((B 4063)).all (fun a=>a==4363141380||((B 3807)).contains a)&&((B 4063)).all (fun a=>a==17452565520||((B 3039)).contains a))&&(O [(20,22),(10,26),(8,28),(7,25),(6,24)] 391906752 391906752 (B 3063) (B 3831)&&O [(2,7),(8,32),(7,30),(2,14),(2,6),(1,12)] 5368729605 455 F F))&&((O [(32,34),(5,2),(2,0),(0,14),(14,23),(5,22),(3,21),(2,18),(0,16)] 61218459648 48318566445 (B 3551) (B 3551)&&O [(5,23),(3,21),(2,20),(0,18)] 48330362880 48318566445 (B 3551) (B 3551))&&(O [(14,7),(15,9),(14,6),(13,34),(12,8),(9,33),(8,32),(7,30),(6,16),(1,4),(0,2)] 31138631709 62415 F F&&O [(29,0),(0,12),(12,30),(0,18),(21,32),(18,28),(15,34),(14,22),(12,27),(4,17),(3,35),(2,23),(0,26)] 65447116860 65514491965 (B 3551) (B 3551))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((O [(21,3),(15,12),(27,30),(18,0),(21,32),(20,2),(18,26),(12,34),(15,28),(14,22),(12,4),(2,23),(4,17),(3,35),(2,5),(0,29)] 66537652285 49085337645 (B 3551) (B 3551)&&O [(34,32),(32,31),(31,35),(16,14),(14,13),(13,17),(2,5),(5,10),(3,9),(2,7),(0,6)] 28991141568 48318566445 (B 3551) (B 3551))&&(O [(9,15),(15,3),(15,8),(3,14),(15,7),(15,13),(14,34),(13,1),(9,33),(7,6),(9,12),(8,31),(7,0),(6,28),(3,27),(2,25),(1,16),(0,10)] 28353603200 62415 F F&&O [(13,17),(13,14),(1,5),(5,2),(17,34),(5,7),(2,11),(14,33),(13,30),(1,8),(11,28),(8,27),(7,24),(5,16),(2,15),(1,12)] 27263078400 158118 F F))&&((O [(31,35),(25,29),(7,6),(6,13),(13,23),(10,22),(9,21),(7,18),(6,17)] 62174760960 29444126400 (B 3551) (B 3551)&&O [(32,35),(32,34),(11,10),(10,28),(11,26),(7,25),(11,14),(10,23),(14,22),(7,19),(11,4),(10,2),(7,1),(4,17),(2,16),(1,13)] 23991509014 53700406400 (B 4063) (B 4063))&&(O [(14,1),(1,0),(1,2),(0,7),(14,6),(13,34),(12,8),(8,32),(7,30),(6,28),(2,26),(1,24),(0,16)] 22900985856 29127 F F&&O [(9,15),(3,14),(2,6),(15,34),(14,0),(0,12),(12,32),(9,31),(8,28),(6,26),(3,25),(2,16),(0,13)] 23991508992 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((O [(31,33),(25,27),(13,15),(1,3)] 31625170973 25082032151 (B 4063) (B 4063)&&((B 3551)).all (fun a=>((B 4063)).contains a))&&(O [(3,21),(2,20),(0,18)] 3461952 54093 F F&&O [(17,12),(17,15),(15,14),(12,18),(18,35),(18,20),(17,11),(15,9),(14,34),(12,8),(11,33),(9,30),(8,22),(6,16)] 61218459648 11983680 (B 3575) (B 3575)))&&((O [(7,8),(6,1),(8,23),(7,2),(6,0),(2,19),(1,18),(0,11)] 9177280 455 F F&&O [(12,17),(17,13),(13,6),(12,11),(11,7),(7,18),(7,23),(6,19),(19,35),(18,34),(17,33),(13,29),(12,28),(11,27),(7,22),(6,21)] 61083746304 9320640 (B 4087) (B 4087))&&(O [(8,6),(7,2),(6,1),(2,0),(1,14),(0,13),(14,28),(13,27),(8,24),(7,22),(6,21),(2,18),(1,16),(0,15)] 426086400 29127 F F&&O [(8,0),(7,2),(6,1),(2,12),(1,14),(0,13),(14,29),(13,28),(12,27),(8,23),(7,22),(6,21),(2,17),(1,16),(0,15)] 954433536 29127 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((O [(17,13),(17,16),(16,11),(13,7),(11,10),(7,34),(7,23),(10,19),(19,33),(7,22),(17,30),(16,28),(13,27),(11,24),(10,21),(7,18)] 27269529600 13315200 (B 4087) (B 4087)&&((B 3575)).all (fun a=>((B 4087)).contains a))&&(((B 3575)).all (fun a=>((B 4087)).contains a)&&O [(10,20),(7,2),(4,19),(2,14),(1,13)] 1597824 1430 F F))&&((O [(2,20),(1,19),(0,18)] 1864128 29127 F F&&((B 3959)).all (fun a=>((B 4087)).contains a))&&(O [(8,10),(2,4),(10,28),(8,27),(7,24),(4,16),(2,15),(1,12)] 419532800 1430 F F&&O [(10,22),(16,27),(22,26),(10,24),(10,15),(16,14),(15,13),(14,7),(13,12),(12,19),(10,9),(10,8),(9,17),(8,11),(7,6),(6,23)] 218157888 13315200 (B 4031) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l9:(((O [(8,10),(6,7),(2,4),(0,1),(10,28),(8,27),(7,26),(6,24),(4,16),(2,15),(1,14),(0,12)] 486658048 1495 F F&&((B 4015)).all (fun a=>((B 4031)).contains a))&&(O [(22,16),(22,14),(22,6),(6,24),(16,7),(14,25),(12,19),(7,2),(6,0),(4,8),(2,26),(0,20)] 5591061 119275968 (B 4031) (B 4087)&&((B 4023)).all (fun a=>((B 4031)).contains a)))&&((((B 4023)).all (fun a=>((B 4031)).contains a)&&O [(32,34),(20,22),(14,16),(2,4),(4,10),(2,8),(0,6)] 22554170688 22554169365 (B 4023) (B 4023))&&(O [(8,28),(20,22),(8,26),(8,10),(7,25),(6,24)] 323749056 119275968 (B 4087) (B 4087)&&((B 4023)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((((B 4023)).all (fun a=>((B 4087)).contains a)&&O [(16,14),(16,12),(14,4),(14,24),(12,2),(16,25),(14,7),(12,19),(2,26),(7,0),(6,20),(4,28),(2,10),(0,22)] 5592405 391906752 (B 4023) (B 4023))&&(O [(6,8),(6,7),(0,2),(0,1),(8,29),(7,28),(6,27),(2,23),(1,22),(0,21)] 954204160 455 F F&&O [(10,29),(10,24),(6,12),(6,9),(16,27),(12,23),(10,22),(9,21),(6,17)] 954433536 419534400 (B 3063) (B 4015)))&&((O [(10,24),(16,27),(12,9),(10,22),(9,21),(6,18)] 426086400 419534400 (B 3063) (B 4015)&&O [(2,7),(8,34),(7,30),(6,0),(2,16),(1,12),(0,10)] 18253681728 455 F F)&&(O [(0,23),(17,1),(1,7),(7,19),(1,4),(4,16),(7,12),(6,22),(1,2),(4,8),(2,11),(1,5),(0,20)] 13048945 6030807 F F&&O [(17,23),(23,16),(17,10),(16,35),(11,34),(17,22),(17,13),(16,7),(10,30),(13,18),(11,19),(11,12),(10,5),(7,0),(5,14),(4,8),(0,20)] 52626395185 14380416 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:(((O [(5,29),(4,28),(0,24)] 53448481856 52626398321 (B 4087) (B 4087)&&O [(10,16),(16,29),(16,6),(6,24),(16,23),(6,22),(12,21),(6,9),(10,27),(9,15),(6,11)] 954207744 419534400 (B 3063) (B 4015))&&(O [(6,2),(6,1),(8,28),(7,27),(6,0),(2,24),(1,10),(0,9)] 419432000 455 F F&&O [(20,18),(23,0),(20,24),(18,6),(6,3),(3,27),(3,9),(3,4),(6,17),(9,14),(0,28),(6,10),(4,12),(3,11),(0,8)] 9853248 419432025 (B 3831) (B 4015)))&&((O [(11,8),(11,9),(9,6),(8,20),(20,35),(6,14),(14,34),(11,33),(9,30),(8,22),(6,16)] 61218459648 11983680 (B 3063) (B 3831)&&O [(29,24),(29,16),(28,12),(24,14),(14,34),(16,30),(14,17),(12,32),(0,2),(4,11),(2,10),(0,6)] 822287424 22548664341 (B 3063) (B 4031))&&(O [(8,7),(8,6),(7,20),(6,19),(20,28),(19,27),(6,2),(6,1),(8,24),(7,22),(6,0),(2,21),(1,10),(0,9)] 425985600 1835463 F F&&O [(22,29),(22,23),(22,10),(23,18),(22,24),(18,16),(18,6),(17,21),(16,27),(6,19),(10,25),(9,12),(6,11),(6,7)] 835132480 460064448 (B 2039) (B 4023))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((O [(17,11),(17,23),(17,14),(11,8),(8,20),(23,16),(8,10),(20,35),(16,34),(8,22),(17,13),(16,7),(14,30),(13,29),(7,19),(11,28),(10,24),(8,18),(7,12)] 53448478720 14380416 F F&&O [(25,29),(19,7),(19,24),(19,23),(18,6),(7,28),(6,22),(7,11),(6,10)] 834931776 323749056 (B 2039) (B 4015))&&(O [(8,0),(7,2),(6,1),(1,29),(0,28),(2,27),(2,12),(1,14),(0,13),(8,23),(7,22),(6,21),(2,11),(1,10),(0,9)] 954207744 29127 F F&&O [(8,6),(7,2),(6,1),(2,0),(1,28),(0,27),(8,26),(1,14),(0,13),(8,12),(7,22),(6,21),(2,20),(1,10),(0,9)] 477103872 29127 F F))&&((O [(20,8),(20,2),(2,18),(2,6),(20,0),(8,29),(18,28),(8,19),(0,7),(8,1),(7,26),(6,23),(2,22),(1,11),(0,10)] 886050048 1835463 F F&&O [(24,26),(18,20),(11,17),(10,16),(9,15),(8,12)] 971476992 1022365440 (B 4087) (B 4087))&&(O [(10,8),(8,7),(7,6),(6,22),(22,20),(10,19),(20,29),(19,28),(6,4),(10,2),(6,1),(8,27),(7,24),(6,0),(4,23),(2,21),(1,11),(0,9)] 971247168 6030807 F F&&O [(2,8),(8,20),(2,0),(20,29),(0,28),(0,1),(2,7),(1,19),(0,4),(8,24),(7,23),(6,22),(4,17),(2,16),(1,12),(0,11)] 835132480 6030807 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((O [(8,2),(20,29),(2,28),(18,0),(2,19),(0,7),(0,1),(8,24),(7,23),(6,22),(2,17),(1,16),(0,12)] 835129344 1835463 F F&&O [(13,15),(12,16),(12,7),(12,6),(13,9),(16,10),(16,1),(16,0),(15,35),(13,3),(12,4),(10,34),(9,31),(7,30),(6,23),(4,22),(3,19),(1,18),(0,17)] 54774411264 112347 F F)&&(O [(12,6),(6,18),(6,23),(18,35),(17,34),(13,31),(12,29),(11,28),(7,25),(6,22)] 54539059200 9320640 (B 4087) (B 4087)&&O [(8,7),(7,6),(6,2),(2,1),(1,0),(0,14),(14,28),(8,25),(7,24),(6,22),(2,19),(1,18),(0,16)] 323825664 29127 F F))&&((O [(6,8),(8,7),(7,0),(6,2),(2,1),(1,12),(0,14),(14,29),(12,28),(8,25),(7,23),(6,22),(2,19),(1,17),(0,16)] 852172800 29127 F F&&O [(17,13),(13,11),(11,7),(7,34),(7,23),(7,22),(17,31),(16,30),(13,28),(11,25),(10,24),(7,18)] 20724842496 13315200 (B 4087) (B 4087))&&(O [(8,9),(9,6),(8,2),(6,3),(3,0),(2,14),(0,34),(14,31),(0,15),(9,30),(8,22),(6,19),(3,18),(2,16),(0,13)] 20406153216 54093 F F&&O [(31,33),(25,27),(19,21),(13,15)] 62174760960 55630049280 (B 4087) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((O [(11,17),(11,8),(8,14),(5,2),(5,12),(2,0),(17,34),(12,7),(0,13),(14,33),(13,30),(12,1),(11,28),(8,27),(7,24),(6,22),(5,21),(2,18),(1,16),(0,15)] 27269632000 162279 F F&&O [(6,0),(0,26),(6,25),(18,24),(18,14),(14,7),(7,1),(1,19),(7,13),(7,2),(6,20),(1,12),(2,10),(1,4),(0,22)] 117469639 6030807 F F)&&(O [(16,10),(10,27),(22,26),(16,24),(10,15),(15,14),(16,9),(15,17),(14,23),(9,8),(11,3),(10,2),(9,13),(8,19),(0,7),(3,12),(2,18),(0,6)] 218157901 13581504 F F&&O [(3,9),(9,2),(3,8),(27,14),(2,35),(8,34),(2,26),(8,0),(0,6),(3,12),(2,24),(15,33),(14,30),(9,29),(12,28),(0,7),(9,13),(8,23),(7,22),(6,25),(3,21),(2,18),(1,11),(0,10)] 62174531136 251720655 F F))&&((((B 3031)).all (fun a=>((B 4055)).contains a)&&((B 3063)).all (fun a=>((B 4087)).contains a))&&(((B 3063)).all (fun a=>a==4032||((B 3061)).contains a)&&((B 3063)).all (fun a=>a==67645734912||((B 3031)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 4087)).all (fun a=>a==34905131040||((B 2039)).contains a)&&((B 4087)).all (fun a=>a==8726282760||((B 3575)).contains a))&&(((B 4087)).all (fun a=>a==17452565520||((B 3063)).contains a)&&((B 3039)).all (fun a=>((B 4063)).contains a)))&&((((B 3807)).all (fun a=>((B 4063)).contains a)&&((B 3935)).all (fun a=>((B 4063)).contains a))&&(((B 3999)).all (fun a=>((B 4031)).contains a)&&((B 4027)).all (fun a=>((B 4031)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K5:(((B 4029)).all (fun a=>((B 4031)).contains a)&&((B 4030)).all (fun a=>((B 4031)).contains a))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mW:b6.all (mR 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mX:q7.all (mS 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY:nB.all (mT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mZ:nC.all (mU 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nA:nD.all (mV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iI:jI.all (gX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iJ:jJ.all (gY 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iK:jK.all (gZ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:jL.all (hB 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iM:jM.all (hC 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iN:jN.all (hE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iO:jO.all (hG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iP:jP.all (hH 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iQ:jQ.all (hI 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iR:jR.all (hJ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iS:jS.all (hO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iT:jT.all (hQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iU:jU.all (hU 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iV:jV.all (hV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iW:jW.all (hW 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iX:jX.all (hX 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iY:jY.all (hY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iZ:jZ.all (hZ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:kA.all (iA 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:kB.all (iB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:kC.all (iC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:kD.all (iD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:kE.all (iE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:kF.all (iF 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:kG.all (iG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:kH.all (iH 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:X7=x5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(x5.take 4).all (x4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(x5.drop 4).all (x4 9)=true:=by decide +kernel
lemma Tq:x5.all (x4 9)=true:=j5 x5 (x4 9) 4 Pl Pm
lemma Yf:X7.all (x4 9)=true:=r5 Tk Tq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ip:Jg.all (Hu 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iq:Jh.all (Hv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ir:Ji.all (Hw 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gi:N7=j0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fu:(j0.take 1).all (h6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fp:((j0.drop 1).take 1).all (fun s=>!g7 771835044 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:(y9.take 18).all (h6 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:(y9.drop 18).all (h6 9)=true:=by decide +kernel
lemma Fc:y9.all (h6 9)=true:=j5 y9 (h6 9) 18 Eg Eh
lemma Fv:((j0.drop 1).take 1).all (h6 10)=true:=q9 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 142971416741920 7 ((j0.drop 1).take 1) Fp Fc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fq:(j0.drop 2).all (fun s=>!g7 771835044 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ei:(z3.take 15).all (h6 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:(z3.drop 15).all (h6 9)=true:=by decide +kernel
lemma Fd:z3.all (h6 9)=true:=j5 z3 (h6 9) 15 Ei Ej
lemma Fw:(j0.drop 2).all (h6 10)=true:=q9 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 142971416741920 7 (j0.drop 2) Fq Fd
lemma Gs:j0.all (h6 10)=true:=j5 j0 (h6 10) 1 Fu (D3 j0 (h6 10) 1 1 Fv Fw)
lemma Is:N7.all (h6 10)=true:=r5 Gi Gs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma It:Jj.all (Hx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iu:Jk.all (Hy 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iv:Jl.all (Hz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fo:K6=j8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ex:(j8.take 3).all (i6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ey:((j8.drop 3).take 3).all (i6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ez:((j8.drop 6).take 3).all (i6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:(j8.drop 9).all (fun s=>!g7 771835044 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:(y6.take 27).all (i6 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:(y6.drop 27).all (i6 9)=true:=by decide +kernel
lemma Er:y6.all (i6 9)=true:=j5 y6 (i6 9) 27 Dx Dy
lemma Fa:(j8.drop 9).all (i6 10)=true:=q9 1040445374 771835044 268610330 0xfffffffffffffffffffffffff 142971416741920 7 (j8.drop 9) Ev Er
lemma Gb:j8.all (i6 10)=true:=j5 j8 (i6 10) 3 Ex (D3 j8 (i6 10) 3 3 Ey (D3 j8 (i6 10) 6 3 Ez Fa))
lemma Gr:K6.all (i6 10)=true:=r5 Fo Gb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Zt.all (Ws 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Zu.all (Wt 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Zv.all (Wu 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:Zw.all (Wv 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:Zx.all (Ww 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:Zy.all (Wx 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ym:Zz.all (Wy 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:aA.all (Wz 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iw:Jm.all (Ia 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ix:Jn.all (Ib 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iy:Jo.all (Ic 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gj:N8=x1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fx:(x1.take 1).all (x0 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fy:(x1.drop 1).all (x0 9)=true:=by decide +kernel
lemma Gt:x1.all (x0 9)=true:=j5 x1 (x0 9) 1 Fx Fy
lemma Iz:N8.all (x0 9)=true:=r5 Gj Gt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yo:aB.all (Xa 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yp:aC.all (Xb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:aD.all (Xc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:aE.all (Xd 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ys:aF.all (Xe 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tl:X8=x6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:x6.all (fun s=>!g7 1842692133 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ij:(A3.take 10).all (v3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ik:(A3.drop 10).all (v3 10)=true:=by decide +kernel
lemma To:A3.all (v3 10)=true:=j5 A3 (v3 10) 10 Ij Ik
lemma Tr:x6.all (v3 11)=true:=q9 66537902141 1842692133 64695210008 0x3ffffffffffffffffffffffffffffffffffffff 34905131040 8 x6 Yd To
lemma Yt:X8.all (v3 11)=true:=r5 Tl Tr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yu:aG.all (Xf 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:aH.all (Xg 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:X9=x7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:x7.all (fun s=>!g7 1774518272 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Il:(A4.take 37).all (v4 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im:(A4.drop 37).all (v4 8)=true:=by decide +kernel
lemma Tp:A4.all (v4 8)=true:=j5 A4 (v4 8) 37 Il Im
lemma Ts:x7.all (v4 9)=true:=q9 62174760960 1774518272 60400242688 0xffffffffffffffff 545392672 6 x7 Ye Tp
lemma Yw:X9.all (v4 9)=true:=r5 Tm Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yx:aI.all (Xh 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:aJ.all (Xi 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yz:aK.all (Xj 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:aL.all (Xk 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zb:aM.all (Xl 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zc:aN.all (Xm 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zd:aO.all (Xn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ze:aP.all (Xo 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zf:aQ.all (Xp 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zg:aR.all (Xq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zh:aS.all (Xr 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zi:aT.all (Xs 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:aU.all (Xt 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zk:aV.all (Xu 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zl:aW.all (Xv 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zm:aX.all (Xw 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zn:aY.all (Xx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zo:aZ.all (Xy 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zp:bA.all (Xz 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:bB.all (Ya 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zr:bC.all (Yb 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:bD.all (Yc 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ja:Jp.all (Id 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jb:Jq.all (Ie 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jc:Jr.all (If 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jd:Js.all (Ig 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Je:Jt.all (Ih 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gk:N9=k7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fr:(k7.take 1).all (fun s=>!g7 1774519360 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:(z4.take 10).all (i7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma El:(z4.drop 10).all (i7 9)=true:=by decide +kernel
lemma Fe:z4.all (i7 9)=true:=j5 z4 (i7 9) 10 Ek El
lemma Fz:(k7.take 1).all (i7 10)=true:=q9 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 142971416741920 7 (k7.take 1) Fr Fe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fs:(k7.drop 1).all (fun s=>!g7 1774519360 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Em:(z5.take 19).all (i7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma En:(z5.drop 19).all (i7 9)=true:=by decide +kernel
lemma Ff:z5.all (i7 9)=true:=j5 z5 (i7 9) 19 Em En
lemma Ga:(k7.drop 1).all (i7 10)=true:=q9 62174764608 1774519360 60400245248 0xfffffffffffffffffffffffff 142971416741920 7 (k7.drop 1) Fs Ff
lemma Gu:k7.all (i7 10)=true:=j5 k7 (i7 10) 1 Fz Ga
lemma Jf:N9.all (i7 10)=true:=r5 Gk Gu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:(let inpw:=Kw;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Kx;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Ky;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Kz;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=La;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Lb;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:(let inpw:=Lc;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:(let inpw:=Ld;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:(let inpw:=Le;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:(let inpw:=Lf;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:(let inpw:=Lg;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:(let inpw:=Lh;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:(let inpw:=Li;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(let inpw:=Lj;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(let inpw:=Lk;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(let inpw:=Ll;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(let inpw:=Lm;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(let inpw:=Ln;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:(let inpw:=Lo;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(let inpw:=Lp;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(let inpw:=Lq;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(let inpw:=Lr;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:(let inpw:=Ls;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:(let inpw:=Lt;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:(let inpw:=Lu;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(let inpw:=Lv;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:(let inpw:=Lw;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(let inpw:=Lx;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:(let inpw:=Ly;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:(let inpw:=Lz;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:(let inpw:=Ma;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:(let inpw:=Mb;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:(let inpw:=Mc;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:(let inpw:=Md;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:(let inpw:=Me;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:(let inpw:=Mf;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:(let inpw:=Mg;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:(let inpw:=Mh;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:(let inpw:=Mi;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:(let inpw:=Mj;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:(let inpw:=Mk;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:(let inpw:=Ml;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:(let inpw:=Mm;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:(let inpw:=Mn;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:(let inpw:=Mo;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:(let inpw:=Mp;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:(let inpw:=Mq;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:(let inpw:=Mr;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:(let inpw:=Ms;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (N inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 455 F 3:=b2 mM a1 mW
lemma s1:H 306709632 F 3:=U (M':=455) (A':=F) [(2,7),(7,6),(8,28),(7,0),(6,25),(2,22),(1,19),(0,10)] (a5 (b9 p6)) s0
lemma f3:H 54539062400 (B 2015) 7:=b2 mN (G (a3 2015 (a2 s1)) a1) mX
lemma Bz:H 13110400 F 3:=U (M':=455) (A':=F) [(7,8),(8,23),(7,2),(6,22),(2,19),(1,11),(0,10)] (a4 (b9 p6)) s0
lemma F4:H 53700201650 (B 2015) 7:=b2 mO (G (a3 2015 (a2 Bz)) a1) mY
lemma nE:H 54525955250 (B 2015) 7:=U (M':=53700201650) (A':=(B 2015)) [(31,34),(19,22),(23,29),(22,28),(19,25),(7,10),(1,4)] (a5 (c1 p6)) F4
lemma nF:H 20805 F 3:=U (M':=455) (A':=F) [(7,14),(2,6),(1,12)] (a4 (c1 p6)) s0
lemma m7:H 54093 F 4:=b2 mP (G nF a1) mZ
lemma nG:H 53700201600 F 4:=U (M':=54093) (A':=F) [(3,9),(9,14),(2,8),(15,35),(14,34),(3,31),(3,12),(2,0),(9,23),(8,22),(0,6),(6,19),(3,11),(2,10),(0,7)] (a5 (c3 p6)) m7
lemma Ca:H 53700406400 (B 4063) 6:=b2 mQ (G (a3 4063 (a2 nG)) a1) nA
lemma kI:H 54539059250 (B 4063) 6:=U (M':=53700406400) (A':=(B 4063)) [(34,35),(22,23),(10,29),(11,28),(7,25),(11,5),(10,4),(7,1),(5,16),(4,17),(1,13)] (a4 (c3 p6)) Ca
lemma kJ:H 54539062450 (B 2015) 9:=b2 fX (G f3 (G nE (G F4 (G (e2 (a5 (b8 p6)) kI) a1)))) iI
lemma g9:H 1430 F 3:=b2 fY a1 iJ
lemma Bb:H 18253680657 F 3:=U (M':=1430) (A':=F) [(4,10),(4,2),(2,8),(10,34),(8,30),(4,16),(4,1),(2,12),(1,0),(0,7)] (a4 (b8 p6)) g9
lemma B0:H 22548664341 (B 4031) 6:=b2 fZ (G (a3 4031 (a2 Bb)) a1) iK
lemma Bc:H 22548665664 (B 4031) 6:=U (M':=22548664341) (A':=(B 4031)) [(32,34),(14,16),(2,4),(4,10),(2,8),(0,6)] (a5 (b9 p7)) B0
lemma kK:H 1365 F 3:=U (M':=455) (A':=F) [(7,10),(1,4)] (a4 (b9 p7)) s0
lemma E7:H 87381 F 5:=b2 gA (G kK a1) iL
lemma E8:H 1495 F 4:=b2 gB (G g9 a1) iM
lemma kL:H 5368729925 F 4:=U (M':=1495) (A':=F) [(4,10),(4,2),(10,32),(8,1),(2,30),(2,7),(4,14),(2,0),(1,12),(0,6)] (a5 (c1 p7)) E8
lemma kM:H 18253681745 F 4:=U (M':=1495) (A':=F) [(4,8),(10,0),(8,34),(0,30),(4,1),(2,16),(1,12),(0,7)] (a4 (c1 p7)) E8
lemma t8:H 22548665685 (B 4031) 8:=b2 gC (G B0 (G Bc (G (a3 4031 (a2 E7)) (G (a3 4031 (a2 kL)) (G (a3 4031 (a2 kM)) a1))))) iN
lemma kN:H 503441280 (B 4079) 8:=U (M':=22548665685) (A':=(B 4031)) [(28,27),(27,26),(28,12),(27,30),(26,6),(12,0),(6,34),(12,25),(10,14),(0,32),(0,2),(6,15),(4,13),(2,9),(0,7)] (a5 (c3 p7)) t8
lemma kO:H 738377772 (B 1535) 7:=b2 gD a1 iO
lemma kP:H 249660 (B 3582) 7:=U (M':=53700201650) (A':=(B 2015)) [(17,16),(17,15),(17,14),(14,9),(17,4),(16,10),(15,34),(14,22),(4,1),(10,7),(9,31),(8,19),(7,3),(4,11),(3,35),(1,23),(1,2)] (a4 (c3 p7)) F4
lemma E9:H 2470 F 3:=U (M':=1430) (A':=F) [(4,11),(4,10),(4,5),(2,7),(1,8)] (a5 (b8 p7)) g9
lemma j3:H 158118 F 5:=b2 gE (G E9 a1) iP
lemma B1:H 939527736 F 5:=U (M':=158118) (A':=F) [(2,1),(2,5),(1,29),(5,28),(2,27),(8,7),(7,11),(8,10),(7,9),(5,14),(2,13),(1,17),(2,4),(1,3)] (a4 (b8 p7)) j3
lemma B2:H 939753528 F 5:=U (M':=158118) (A':=F) [(2,1),(1,5),(1,8),(8,7),(7,11),(5,29),(2,28),(11,27),(8,16),(7,15),(5,14),(2,13),(1,17),(2,4),(1,3)] (a5 (b9 p8)) j3
lemma Bd:H 469763868 F 5:=U (M':=158118) (A':=F) [(5,2),(1,28),(2,27),(5,26),(10,7),(7,11),(7,9),(5,4),(4,13),(1,17),(2,14),(1,3)] (a4 (b9 p8)) j3
lemma kQ:H 1006882620 (B 3582) 9:=b2 gF (G kP (G (a3 3582 (a2 B1)) (G (a3 3582 (a2 B2)) (G (a3 3582 (a2 Bd)) a1)))) iQ
lemma kR:H 29120 F 3:=U (M':=1430) (A':=F) [(2,1),(1,14),(1,10),(1,7),(4,13),(2,12),(1,6)] (a5 (c1 p8)) g9
lemma f1:H 29127 F 5:=b2 gG (G kR a1) iR
lemma kS:H 22548664341 F 5:=U (M':=29127) (A':=F) [(14,7),(14,6),(13,34),(12,8),(8,32),(7,30),(6,16),(1,4),(0,2)] (a4 (c1 p8)) f1
lemma Be:H 22548665664 F 5:=U (M':=29127) (A':=F) [(12,13),(12,14),(12,6),(14,7),(13,34),(12,8),(8,1),(7,32),(6,2),(2,30),(1,16),(0,10)] (a5 (c3 p8)) f1
lemma Bf:H 5368729920 F 3:=U (M':=1430) (A':=F) [(4,10),(4,2),(2,8),(10,32),(8,1),(1,30),(1,7),(4,14),(2,12),(1,6)] (a4 (c3 p8)) g9
lemma B3:H 22548665685 (B 4063) 7:=b2 gH (G (a3 4063 (a2 kS)) (G (a3 4063 (a2 Be)) (G (a3 4063 (a2 Bb)) (G (a3 4063 (a2 Bf)) a1)))) iS
lemma kT:H 503441280 (B 3583) 7:=U (M':=22548665685) (A':=(B 4063)) [(28,27),(27,26),(28,12),(27,30),(26,6),(12,0),(6,34),(12,25),(10,14),(0,32),(0,2),(6,15),(4,13),(2,9),(0,7)] (a5 (b8 p8)) B3
lemma q6:H 62415 F 6:=b2 gI (G f1 (G m7 a1)) iT
lemma kU:H 124830 F 6:=U (M':=62415) (A':=F) [(0,16),(6,10),(0,12),(3,15),(2,14),(1,13),(0,4)] (a4 (b8 p8)) q6
lemma Bg:H 208050 F 5:=U (M':=158118) (A':=F) [(14,16),(13,17),(2,10),(5,7),(2,8),(2,4),(1,11)] (a5 (b9 p9)) j3
lemma Bh:H 216372 F 5:=U (M':=29127) (A':=F) [(2,0),(1,17),(0,16),(1,13),(2,14),(0,12),(1,11),(2,10),(1,7),(0,8),(2,6),(1,5),(0,4)] (a4 (b9 p9)) f1
lemma Bi:H 91542 F 5:=U (M':=29127) (A':=F) [(0,16),(6,10),(0,12),(2,14),(1,13),(0,4)] (a5 (c1 p9)) f1
lemma kV:H 3380 F 3:=U (M':=1430) (A':=F) [(4,2),(4,1),(2,11),(1,10),(4,8),(2,7),(1,5)] (a4 (c1 p9)) g9
lemma kW:H 3250 F 3:=U (M':=1430) (A':=F) [(8,11),(2,5)] (a5 (c3 p9)) g9
lemma Bj:H 224694 F 7:=b2 gJ (G Bg (G j3 (G Bh (G Bi (G kV (G kW (G E9 (G g9 a1)))))))) iU
lemma F0:H 839068850 F 7:=U (M':=224694) (A':=F) [(10,16),(4,11),(16,5),(5,29),(4,17),(11,8),(10,2),(8,28),(5,14),(5,7),(4,1),(2,25),(1,13)] (a4 (c3 p9)) Bj
lemma kX:H 805506048 F 3:=U (M':=1430) (A':=F) [(2,8),(2,10),(10,7),(8,29),(7,28),(4,17),(2,16),(1,11)] (a5 (b8 p9)) g9
lemma kY:H 199728 F 3:=U (M':=1430) (A':=F) [(10,7),(4,17),(7,16),(1,2),(4,8),(2,11),(1,5)] (a4 (b8 p9)) g9
lemma Bk:H 402753024 F 3:=U (M':=1430) (A':=F) [(2,10),(2,4),(10,7),(8,28),(7,27),(4,16),(2,15),(1,9)] (a5 (b9 q0)) g9
lemma Bl:H 939757112 F 6:=b2 gK (G B1 (G B2 (G kX (G kY (G Bk a1))))) iV
lemma kZ:H 436315802 F 6:=U (M':=62415) (A':=F) [(8,14),(8,2),(2,7),(14,28),(13,1),(7,27),(2,6),(7,12),(8,25),(7,0),(6,16),(0,9),(1,15),(2,10),(1,3),(0,4)] (a4 (b9 q0)) q6
lemma lA:H 436315776 F 5:=U (M':=29127) (A':=F) [(8,6),(6,14),(7,13),(14,28),(13,12),(12,27),(7,2),(7,1),(8,25),(7,0),(6,16),(2,15),(1,10),(0,9)] (a5 (c1 q0)) f1
lemma lB:H 973319866 F 8:=b2 gL (G F0 (G Bl (G kZ (G B2 (G B1 (G lA (G Bk a1))))))) iW
lemma lC:H 13110450 F 5:=U (M':=29127) (A':=F) [(0,1),(2,23),(1,22),(0,19),(8,11),(6,10),(2,14),(0,12),(2,5),(1,13),(0,4)] (a4 (c1 q0)) f1
lemma Bm:H 5768598 F 5:=U (M':=29127) (A':=F) [(0,2),(0,1),(2,22),(1,20),(0,19),(6,10),(0,12),(2,14),(1,13),(0,4)] (a5 (c3 q0)) f1
lemma lD:H 1573254 F 3:=U (M':=1430) (A':=F) [(10,20),(4,19),(2,7)] (a4 (c3 q0)) g9
lemma v6:H 1835463 F 4:=b2 gM (G lD a1) iX
lemma lE:H 13634868 F 4:=U (M':=1835463) (A':=F) [(18,6),(6,23),(18,22),(6,19),(6,7),(0,1),(7,11),(6,10),(1,20),(0,8),(1,5),(0,4)] (a5 (b8 q0)) v6
lemma lF:H 9963904 F 3:=U (M':=1430) (A':=F) [(7,8),(8,4),(10,23),(8,1),(7,2),(4,20),(2,19),(1,11)] (a4 (b8 q0)) g9
lemma Bn:H 14159286 F 6:=b2 gN (G lC (G Bm (G lE (G lF (G E9 a1))))) iY
lemma lG:H 822287473 F 6:=U (M':=14159286) (A':=F) [(5,11),(11,23),(23,29),(5,28),(11,24),(11,17),(17,1),(11,7),(7,19),(11,4),(4,16),(7,12),(5,22),(5,2),(4,8),(2,6),(1,0),(0,20)] (a5 (b9 q1)) Bn
lemma lH:H 10119552 F 5:=U (M':=158118) (A':=F) [(5,23),(2,20),(1,19)] (a4 (b9 q1)) j3
lemma x8:H 14380416 F 6:=b2 gO (G lH a1) iZ
lemma lI:H 956305017 F 6:=U (M':=14380416) (A':=F) [(20,23),(19,22),(23,29),(22,28),(20,27),(19,24),(9,8),(6,7),(9,11),(8,3),(7,0),(6,10),(5,14),(4,13),(3,17),(0,16)] (a5 (c1 q1)) x8
lemma lJ:H 237177 F 6:=U (M':=62415) (A':=F) [(13,14),(14,17),(13,16),(1,11),(2,10),(2,7),(1,8),(3,9),(2,5),(1,4),(0,6)] (a4 (c1 q1)) q6
lemma lK:H 822287424 F 5:=U (M':=29127) (A':=F) [(7,8),(8,6),(7,13),(6,14),(14,29),(13,28),(6,2),(8,24),(7,17),(6,0),(2,16),(1,11),(0,10)] (a5 (c3 q1)) f1
lemma lL:H 419532825 F 5:=U (M':=158118) (A':=F) [(1,5),(5,2),(2,28),(7,11),(1,27),(5,24),(7,8),(11,16),(8,15),(7,12),(5,4),(4,13),(2,17),(2,3),(1,0),(0,14)] (a4 (c3 q1)) j3
lemma lM:H 419534400 F 5:=U (M':=29127) (A':=F) [(8,7),(8,6),(7,14),(6,13),(14,28),(13,27),(6,2),(6,1),(8,24),(7,16),(6,0),(2,15),(1,10),(0,9)] (a5 (b8 q1)) f1
lemma lN:H 822086769 F 4:=U (M':=1835463) (A':=F) [(20,29),(19,28),(18,24),(8,11),(7,10),(2,5),(1,4)] (a4 (b8 q1)) v6
lemma lO:H 956538489 F 8:=b2 gP (G Bl (G lG (G lI (G lJ (G B2 (G lK (G lL (G B1 (G lM (G lN a1)))))))))) jA
lemma Bo:H 1006882620 F 8:=U (M':=956538489) (A':=F) [(24,26),(6,14),(11,17),(10,16),(9,15),(6,12),(6,8),(0,2)] (a5 (b9 q2)) lO
lemma x9:H 162279 F 6:=b2 gQ (G f1 (G j3 a1)) jB
lemma lP:H 503318430 F 6:=U (M':=162279) (A':=F) [(5,2),(1,0),(0,28),(2,27),(5,26),(1,25),(10,7),(7,11),(7,6),(6,9),(5,4),(4,13),(0,17),(2,14),(1,12),(0,3)] (a4 (b9 q2)) x9
lemma lQ:H 1006878780 F 6:=U (M':=14380416) (A':=F) [(20,23),(19,22),(23,29),(22,28),(20,27),(19,26),(11,10),(10,15),(11,5),(10,4),(8,3),(7,2),(5,14),(4,13),(3,17),(2,16)] (a5 (c1 q2)) x8
lemma F1:H 637692326 F 6:=U (M':=14380416) (A':=F) [(16,10),(10,29),(22,26),(16,25),(10,5),(16,2),(5,23),(11,13),(10,1),(1,19),(5,14),(2,20),(1,8)] (a4 (c1 q2)) x8
lemma lR:H 23622411670 F 6:=U (M':=62415) (A':=F) [(3,9),(9,15),(3,0),(15,34),(3,6),(0,12),(12,32),(3,2),(9,31),(2,14),(6,16),(0,1),(3,10),(2,7),(1,13),(0,4)] (a5 (c3 q2)) q6
lemma Bp:H 24696156183 F 6:=U (M':=62415) (A':=F) [(13,12),(12,15),(14,7),(15,34),(14,6),(13,9),(12,8),(9,32),(8,31),(7,30),(6,16),(1,4),(1,3),(0,2)] (a4 (c3 q2)) q6
lemma F2:H 7516221888 F 5:=U (M':=158118) (A':=F) [(13,17),(17,32),(14,7),(13,11),(11,31),(8,1),(7,5),(1,2),(5,30),(2,12),(1,6)] (a5 (b8 q2)) j3
lemma lS:H 24696157655 (B 4063) 8:=b2 gR (G B3 (G (a3 4063 (a2 lR)) (G (a3 4063 (a2 Bp)) (G (a3 4063 (a2 F2)) a1)))) jC
lemma lT:H 503441310 (B 3583) 8:=U (M':=24696157655) (A':=(B 4063)) [(27,26),(27,25),(28,12),(27,30),(26,6),(25,0),(12,34),(12,15),(10,14),(6,32),(6,9),(4,13),(0,31),(2,7),(0,3)] (a4 (b8 q2)) lS
lemma lU:H 369190294 (B 3839) 8:=U (M':=22548665685) (A':=(B 4031)) [(28,4),(26,0),(25,2),(8,13),(10,16),(8,12),(6,14),(6,7),(4,34),(2,30),(0,32),(0,1)] (a5 (b9 q3)) t8
lemma lV:H 24966 F 3:=U (M':=1430) (A':=F) [(10,14),(4,13),(2,7)] (a4 (b9 q3)) g9
lemma Bq:H 158118 (B 3959) 6:=b2 gS (G (a3 3959 (a2 lV)) a1) jD
lemma Br:H 158118 (B 3967) 6:=U (M':=158118) (A':=(B 3959)) [] (a5 (c1 q3)) Bq
lemma lW:H 5370040320 F 3:=U (M':=455) (A':=F) [(2,0),(0,7),(0,1),(8,32),(7,30),(6,20),(2,18),(1,14),(0,12)] (a4 (c1 q3)) s0
lemma Bs:H 22554169344 (B 4031) 5:=b2 gT (G (a3 4031 (a2 lW)) a1) jE
lemma lX:H 637536678 (B 3967) 5:=U (M':=22554169344) (A':=(B 4031)) [(29,22),(26,20),(25,18),(22,11),(20,8),(18,7),(11,34),(8,32),(7,30),(5,16),(2,14),(1,12)] (a5 (c3 q3)) Bs
lemma y0:H 13315200 (B 4087) 5:=b2 gU (G (a3 4087 (a2 Bz)) a1) jF
lemma Bt:H 637692288 (B 3967) 5:=U (M':=13315200) (A':=(B 4087)) [(10,22),(16,29),(22,26),(10,25),(10,13),(16,14),(14,7),(13,19),(10,17),(10,8),(8,11),(7,23)] (a4 (c3 q3)) y0
lemma lY:H 637692326 (B 3967) 7:=b2 gV (G Br (G lX (G Bt a1))) jG
lemma lZ:H 369190272 F 5:=U (M':=87381) (A':=F) [(16,6),(14,10),(10,8),(12,28),(10,0),(8,4),(0,2),(6,26),(4,25),(2,13),(0,7)] (a5 (b8 q3)) E7
lemma mA:H 369100182 F 5:=U (M':=29127) (A':=F) [(1,2),(1,0),(2,28),(0,26),(1,25),(7,6),(6,10),(0,13),(2,14),(1,12),(0,4)] (a4 (b8 q3)) f1
lemma F3:H 839065650 F 5:=U (M':=158118) (A':=F) [(2,1),(1,5),(1,8),(5,29),(2,11),(11,28),(8,25),(7,16),(5,14),(2,13),(2,4),(1,17)] (a5 (b9 q4)) j3
lemma mB:H 906194358 (B 3967) 9:=b2 gW (G lY (G (a3 3967 (a2 F0)) (G Br (G Bt (G (a3 3967 (a2 lZ)) (G (a3 3967 (a2 mA)) (G (a3 3967 (a2 Bg)) (G (a3 3967 (a2 Bi)) (G (a3 3967 (a2 F3)) a1))))))))) jH
lemma mC:H 906194304 (B 2047) 7:=U (M':=22548665685) (A':=(B 4063)) [(29,26),(29,30),(28,12),(26,6),(12,0),(6,34),(12,25),(0,32),(10,14),(0,2),(6,17),(4,13),(2,11),(0,7)] (a4 (b9 q4)) B3
lemma mD:H 838864050 (B 2047) 6:=U (M':=22548664341) (A':=(B 4031)) [(29,28),(29,0),(28,4),(25,2),(11,10),(11,7),(11,12),(10,16),(7,14),(2,30),(4,34),(2,5),(0,32),(0,1)] (a5 (c1 q4)) B0
lemma mE:H 872631604 F 6:=U (M':=14159286) (A':=F) [(5,23),(23,29),(11,28),(5,26),(17,4),(11,22),(11,1),(10,7),(4,19),(7,16),(5,2),(4,8),(2,20),(1,14)] (a4 (c1 q4)) Bn
lemma mF:H 208050 (B 2047) 6:=U (M':=158118) (A':=(B 3959)) [(14,16),(13,17),(2,10),(5,7),(2,8),(2,4),(1,11)] (a5 (c3 q4)) Bq
lemma mG:H 872631552 F 5:=U (M':=29127) (A':=F) [(7,6),(6,1),(1,29),(8,28),(1,13),(0,14),(8,12),(7,26),(6,17),(2,16),(1,11),(0,10)] (a4 (c3 q4)) f1
lemma Y0:H 839068800 F 5:=U (M':=29127) (A':=F) [(8,6),(6,13),(7,14),(14,29),(13,12),(12,28),(7,2),(8,25),(7,0),(6,17),(2,16),(1,11),(0,10)] (a5 (b8 q4)) f1
lemma bE:H 906194358 (B 2047) 9:=b2 Ve (G mC (G mD (G (a3 2047 (a2 mE)) (G (a3 2047 (a2 F1)) (G mF (G (a3 2047 (a2 mG)) (G (a3 2047 (a2 Y0)) (G (a3 2047 (a2 Bh)) (G (a3 2047 (a2 j3)) (G (a3 2047 (a2 F3)) a1)))))))))) Yf
lemma bF:H 469878556 F 6:=U (M':=162279) (A':=F) [(8,14),(8,2),(14,28),(8,6),(6,12),(14,0),(2,27),(12,26),(8,16),(6,7),(2,13),(8,1),(7,15),(6,10),(2,9),(1,11),(0,17),(2,5),(1,4),(0,3)] (a4 (b8 q4)) x9
lemma Ju:Z 1040445374 (B 3567) 10 []:=f6 Ot (G (e2 (a5 (b9 q5)) kN) a1) Ip
lemma Jv:Z 1040445374 (B 1535) 10 [1056964608]:=f6 Ou (G kO a1) Iq
lemma Jw:Z 1040445374 (B 3582) 10 [34905131040,1056964608]:=f6 Ov (G kQ a1) Ir
lemma Jx:Z 1040445374 (B 3583) 10 [63,34905131040,1056964608]:=f6 Ow (G kT (G (a3 3583 (a2 kU)) (G (a3 3583 (a2 lB)) (G (a3 3583 (a2 Bo)) (G (a3 3583 (a2 lP)) (G (a3 3583 (a2 lQ)) (G (a3 3583 (a2 F1)) (G lT a1)))))))) Is
lemma Jy:Z 1040445374 (B 3583) 10 [34905131040,1056964608]:=h5 63 (a4 (b9 q5)) Jw Jx
lemma Jz:Z 1040445374 (B 3583) 10 [1056964608]:=h5 34905131040 (a5 (c1 q5)) Jv Jy
lemma Ka:Z 1040445374 (B 3583) 10 []:=h5 1056964608 (a4 (c1 q5)) Ju Jz
lemma Kb:Z 1040445374 (B 3839) 10 [8726282760]:=f6 Ox (G lU a1) It
lemma Kc:Z 1040445374 (B 3967) 10 [4363141380,8726282760]:=f6 Oy (G mB a1) Iu
lemma Kd:Z 1040445374 (B 2047) 10 [2181570690,4363141380,8726282760]:=f6 Oz (G bE a1) Iv
lemma Gw:Z 1040445374 F 10 [34905131040,2181570690,4363141380,8726282760]:=f6 Ht (G F0 (G Bo (G Bj (G bF (G F3 (G Bd (G Y0 (G F1 a1)))))))) Gr
lemma Gx:Z 1040445374 F 10 [2181570690,4363141380,8726282760]:=h5 34905131040 (a5 (c3 q5)) Kd Gw
lemma Gy:Z 1040445374 F 10 [4363141380,8726282760]:=h5 2181570690 (a4 (c3 q5)) Kc Gx
lemma Gz:Z 1040445374 F 10 [8726282760]:=h5 4363141380 (a5 (b8 q5)) Kb Gy
lemma Ha:Z 1040445374 F 10 []:=h5 8726282760 (a4 (b8 q5)) Ka Gz
lemma e0:H 1040445374 F 10:=v8 Ha
lemma bG:H 335627520 F 3:=U (M':=455) (A':=F) [(2,6),(8,0),(0,7),(8,1),(7,28),(6,26),(2,16),(1,14),(0,10)] (a5 (b9 n5)) s0
lemma Y1:H 352408896 (B 4015) 6:=b2 Vf (G (a3 4015 (a2 bG)) a1) Yg
lemma bH:H 374867328 (B 3831) 6:=U (M':=352408896) (A':=(B 4015)) [(10,25),(6,26),(10,24),(8,28),(6,22),(10,20),(8,19),(10,14),(8,12),(6,16),(6,7)] (a4 (b9 n5)) Y1
lemma Y2:H 323749056 (B 4015) 5:=b2 Vg (G (a3 4015 (a2 s1)) a1) Yh
lemma bI:H 357827904 (B 3831) 5:=U (M':=323749056) (A':=(B 4015)) [(25,26),(19,7),(19,24),(19,20),(18,6),(6,22),(7,28),(7,8),(6,10)] (a5 (c1 n5)) Y2
lemma bJ:H 1835456 F 3:=U (M':=455) (A':=F) [(8,1),(7,2),(6,0),(2,20),(1,19),(0,18)] (a4 (c1 n5)) s0
lemma A5:H 119275968 (B 4087) 5:=b2 Vh (G (a3 4087 (a2 bJ)) a1) Yi
lemma E0:H 391906752 (B 3831) 8:=b2 Vi (G bH (G bI (G (e2 (a5 (c3 n5)) A5) a1))) Yj
lemma bK:H 869010624 (B 2039) 8:=U (M':=391906752) (A':=(B 3831)) [(26,29),(20,23),(8,11)] (a4 (c3 n5)) E0
lemma bL:H 23991510400 (B 3039) 7:=U (M':=54539062400) (A':=(B 2015)) [(32,35),(32,34),(26,10),(16,23),(14,22),(13,19),(11,8),(10,29),(8,28),(7,25)] (a5 (b8 n5)) f3
lemma E1:H 22900987200 (B 4063) 7:=U (M':=22548665685) (A':=(B 4063)) [(4,28),(2,26),(0,24)] (a4 (b8 n5)) B3
lemma Y3:H 7516221888 (B 3807) 6:=b2 Vj (G (a3 3807 (a2 Bf)) a1) Yk
lemma bM:H 20719939584 (B 3039) 6:=U (M':=7516221888) (A':=(B 3807)) [(32,34),(8,7),(7,6),(6,14),(14,28),(8,25),(7,24),(6,16)] (a5 (b9 n6)) Y3
lemma bN:H 23991510400 (B 3807) 7:=U (M':=54539062400) (A':=(B 2015)) [(32,35),(26,29),(16,14),(16,22),(14,23),(13,19),(8,11)] (a4 (b9 n6)) f3
lemma Y4:H 25082032128 F 6:=U (M':=162279) (A':=F) [(13,12),(12,17),(14,1),(1,0),(1,5),(1,2),(17,34),(0,7),(14,6),(13,11),(12,8),(11,32),(8,31),(7,30),(6,28),(5,26),(2,25),(1,24),(0,16)] (a5 (c1 n6)) x9
lemma bO:H 20401173696 (B 4031) 5:=U (M':=13315200) (A':=(B 4087)) [(11,17),(17,23),(23,34),(11,31),(17,30),(17,12),(12,19),(11,6),(7,16),(6,22)] (a4 (c1 n6)) y0
lemma bP:H 24696157632 (B 3999) 8:=b2 Vk (G (e2 (a5 (c3 n6)) Bc) (G (a3 3999 (a2 F2)) (G (e2 (a4 (c3 n6)) bO) a1))) Yl
lemma bQ:H 116508 F 4:=U (M':=54093) (A':=F) [(2,0),(0,16),(2,14),(3,15),(0,12),(2,10),(0,8),(3,9),(2,6),(0,4)] (a5 (b8 n6)) m7
lemma Y5:H 104025 F 4:=U (M':=54093) (A':=F) [(14,16),(2,10),(2,8),(3,9),(2,4),(0,6)] (a4 (b8 n6)) m7
lemma bR:H 120669 F 6:=b2 Vl (G E7 (G bQ (G m7 (G Y5 a1)))) Ym
lemma bS:H 23991510400 F 6:=U (M':=120669) (A':=F) [(9,3),(3,12),(3,6),(3,0),(15,34),(0,4),(12,32),(10,14),(9,31),(0,2),(6,28),(4,26),(3,25),(2,13),(0,7)] (a5 (b9 n7)) bR
lemma Y6:H 20719939584 F 5:=U (M':=158118) (A':=F) [(13,17),(13,14),(5,2),(17,34),(2,7),(14,31),(13,11),(1,8),(11,30),(8,28),(7,25),(5,24),(2,16),(1,12)] (a4 (b9 n7)) j3
lemma bT:H 9320640 F 4:=U (M':=54093) (A':=F) [(14,8),(8,15),(15,23),(14,19),(2,9),(2,3),(2,12),(9,18),(8,17),(6,0),(3,13),(2,11),(0,7)] (a5 (c1 n7)) m7
lemma Y7:H 13581504 F 5:=b2 Vm (G bT a1) Yn
lemma bU:H 25081939392 F 5:=U (M':=13581504) (A':=F) [(17,12),(13,16),(17,19),(16,23),(13,18),(12,22),(23,34),(22,32),(19,31),(18,30),(17,28),(16,26),(13,25),(12,24),(8,11),(7,6),(6,10)] (a4 (c1 n7)) Y7
lemma bV:H 24696157632 F 6:=U (M':=162279) (A':=F) [(12,17),(12,14),(17,34),(12,6),(14,7),(13,11),(12,8),(11,32),(8,1),(7,5),(6,2),(5,31),(2,30),(1,16),(0,10)] (a5 (c3 n7)) x9
lemma Ke:Z 25082033600 (B 3039) 9 []:=f6 Pa (G bL (G (e2 (a4 (c3 n7)) E1) (G bM (G (a3 3039 (a2 Be)) a1)))) Iw
lemma Kf:Z 25082033600 (B 3807) 9 [17452565520]:=f6 Pb (G bN (G (e2 (a5 (b8 n7)) E1) (G Y3 (G (a3 3807 (a2 Y4)) a1)))) Ix
lemma Kg:Z 25082033600 (B 3999) 9 [4363141380,17452565520]:=f6 Pc (G bP a1) Iy
lemma Kh:Z 25082033600 (B 4063) 9 [1090785345,4363141380,17452565520]:=f6 Pd (G E1 (G (a3 4063 (a2 bS)) (G (a3 4063 (a2 Y6)) (G (a3 4063 (a2 F2)) (G (a3 4063 (a2 bU)) (G (a3 4063 (a2 Y4)) (G (a3 4063 (a2 bV)) a1))))))) Iz
lemma Ki:Z 25082033600 (B 4063) 9 [4363141380,17452565520]:=h5 1090785345 (a4 (b8 n7)) Kg Kh
lemma Kj:Z 25082033600 (B 4063) 9 [17452565520]:=h5 4363141380 (a5 (b9 n8)) Kf Ki
lemma Kk:Z 25082033600 (B 4063) 9 []:=h5 17452565520 (a4 (b9 n8)) Ke Kj
lemma A6:H 25082033600 (B 4063) 9:=v8 Kk
lemma bW:H 391906752 (B 3063) 8:=U (M':=391906752) (A':=(B 3831)) [(20,22),(10,26),(8,28),(7,25),(6,24)] (a5 (c1 n8)) E0
lemma bX:H 5368729605 F 3:=U (M':=455) (A':=F) [(2,7),(8,32),(7,30),(2,14),(2,6),(1,12)] (a4 (c1 n8)) s0
lemma E2:H 48318566445 (B 3551) 6:=b2 Vn (G (a3 3551 (a2 bX)) a1) Yo
lemma bY:H 61218459648 (B 3551) 6:=U (M':=48318566445) (A':=(B 3551)) [(32,34),(5,2),(2,0),(0,14),(14,23),(5,22),(3,21),(2,18),(0,16)] (a5 (c3 n8)) E2
lemma Y8:H 48330362880 (B 3551) 6:=U (M':=48318566445) (A':=(B 3551)) [(5,23),(3,21),(2,20),(0,18)] (a4 (c3 n8)) E2
lemma bZ:H 31138631709 F 6:=U (M':=62415) (A':=F) [(14,7),(15,9),(14,6),(13,34),(12,8),(9,33),(8,32),(7,30),(6,16),(1,4),(0,2)] (a5 (b8 n8)) q6
lemma Y9:H 65514491965 (B 3551) 9:=b2 Vo (G bY (G Y8 (G (a3 3551 (a2 bZ)) a1))) Yp
lemma cA:H 65447116860 (B 3551) 9:=U (M':=65514491965) (A':=(B 3551)) [(29,0),(0,12),(12,30),(0,18),(21,32),(18,28),(15,34),(14,22),(12,27),(4,17),(3,35),(2,23),(0,26)] (a4 (b8 n8)) Y9
lemma Z0:H 49085337645 (B 3551) 8:=b2 Vp (G Y8 a1) Yq
lemma cB:H 66537652285 (B 3551) 8:=U (M':=49085337645) (A':=(B 3551)) [(21,3),(15,12),(27,30),(18,0),(21,32),(20,2),(18,26),(12,34),(15,28),(14,22),(12,4),(2,23),(4,17),(3,35),(2,5),(0,29)] (a5 (b9 n9)) Z0
lemma cC:H 28991141568 (B 3551) 6:=U (M':=48318566445) (A':=(B 3551)) [(34,32),(32,31),(31,35),(16,14),(14,13),(13,17),(2,5),(5,10),(3,9),(2,7),(0,6)] (a4 (b9 n9)) E2
lemma cD:H 28353603200 F 6:=U (M':=62415) (A':=F) [(9,15),(15,3),(15,8),(3,14),(15,7),(15,13),(14,34),(13,1),(9,33),(7,6),(9,12),(8,31),(7,0),(6,28),(3,27),(2,25),(1,16),(0,10)] (a5 (c1 n9)) q6
lemma cE:H 27263078400 F 5:=U (M':=158118) (A':=F) [(13,17),(13,14),(1,5),(5,2),(17,34),(5,7),(2,11),(14,33),(13,30),(1,8),(11,28),(8,27),(7,24),(5,16),(2,15),(1,12)] (a4 (c1 n9)) j3
lemma cF:H 29444126400 (B 3551) 8:=b2 Vq (G cC (G (a3 3551 (a2 cD)) (G (a3 3551 (a2 cE)) a1))) Yr
lemma cG:H 62174760960 (B 3551) 8:=U (M':=29444126400) (A':=(B 3551)) [(31,35),(25,29),(7,6),(6,13),(13,23),(10,22),(9,21),(7,18),(6,17)] (a5 (c3 n9)) cF
lemma cH:H 23991509014 (B 4063) 6:=U (M':=53700406400) (A':=(B 4063)) [(32,35),(32,34),(11,10),(10,28),(11,26),(7,25),(11,14),(10,23),(14,22),(7,19),(11,4),(10,2),(7,1),(4,17),(2,16),(1,13)] (a4 (c3 n9)) Ca
lemma cI:H 22900985856 F 5:=U (M':=29127) (A':=F) [(14,1),(1,0),(1,2),(0,7),(14,6),(13,34),(12,8),(8,32),(7,30),(6,28),(2,26),(1,24),(0,16)] (a5 (b8 n9)) f1
lemma cJ:H 23991508992 F 4:=U (M':=54093) (A':=F) [(9,15),(3,14),(2,6),(15,34),(14,0),(0,12),(12,32),(9,31),(8,28),(6,26),(3,25),(2,16),(0,13)] (a4 (b8 n9)) m7
lemma cK:H 25082032151 (B 4063) 8:=b2 Vr (G cH (G (a3 4063 (a2 Bp)) (G (a3 4063 (a2 Y6)) (G (a3 4063 (a2 cI)) (G (a3 4063 (a2 cJ)) a1))))) Ys
lemma cL:H 31625170973 (B 4063) 8:=U (M':=25082032151) (A':=(B 4063)) [(31,33),(25,27),(13,15),(1,3)] (a5 (b9 o1)) cK
lemma cM:H 66537902141 (B 3551) 11:=b2 Vs (G cA (G Y9 (G Z0 (G cB (G cG (G (e2 (a4 (b9 o1)) cL) a1)))))) Yt
lemma cN:H 3461952 F 4:=U (M':=54093) (A':=F) [(3,21),(2,20),(0,18)] (a5 (c1 o1)) m7
lemma cO:H 11983680 (B 3575) 6:=b2 Vt (G (a3 3575 (a2 cN)) a1) Yu
lemma cP:H 61218459648 (B 3575) 6:=U (M':=11983680) (A':=(B 3575)) [(17,12),(17,15),(15,14),(12,18),(18,35),(18,20),(17,11),(15,9),(14,34),(12,8),(11,33),(9,30),(8,22),(6,16)] (a4 (c1 o1)) cO
lemma cQ:H 9177280 F 3:=U (M':=455) (A':=F) [(7,8),(6,1),(8,23),(7,2),(6,0),(2,19),(1,18),(0,11)] (a5 (c3 o1)) s0
lemma E3:H 9320640 (B 4087) 5:=b2 Vu (G (a3 4087 (a2 cQ)) a1) Yv
lemma cR:H 61083746304 (B 4087) 5:=U (M':=9320640) (A':=(B 4087)) [(12,17),(17,13),(13,6),(12,11),(11,7),(7,18),(7,23),(6,19),(19,35),(18,34),(17,33),(13,29),(12,28),(11,27),(7,22),(6,21)] (a4 (c3 o1)) E3
lemma Z1:H 426086400 F 5:=U (M':=29127) (A':=F) [(8,6),(7,2),(6,1),(2,0),(1,14),(0,13),(14,28),(13,27),(8,24),(7,22),(6,21),(2,18),(1,16),(0,15)] (a5 (b8 o1)) f1
lemma Z2:H 954433536 F 5:=U (M':=29127) (A':=F) [(8,0),(7,2),(6,1),(2,12),(1,14),(0,13),(14,29),(13,28),(12,27),(8,23),(7,22),(6,21),(2,17),(1,16),(0,15)] (a4 (b8 o1)) f1
lemma cS:H 27269529600 (B 4087) 5:=U (M':=13315200) (A':=(B 4087)) [(17,13),(17,16),(16,11),(13,7),(11,10),(7,34),(7,23),(10,19),(19,33),(7,22),(17,30),(16,28),(13,27),(11,24),(10,21),(7,18)] (a5 (b9 o3)) y0
lemma Z3:H 62174760960 (B 3575) 9:=b2 Vv (G cP (G (e2 (a4 (b9 o3)) cR) (G (a3 3575 (a2 Z1)) (G (a3 3575 (a2 Z2)) (G (e2 (a5 (c1 o3)) cS) a1))))) Yw
lemma cT:H 1597824 F 3:=U (M':=1430) (A':=F) [(10,20),(7,2),(4,19),(2,14),(1,13)] (a4 (c1 o3)) g9
lemma cU:H 10119552 (B 3959) 6:=b2 Vw (G (a3 3959 (a2 cT)) a1) Yx
lemma cV:H 1864128 F 5:=U (M':=29127) (A':=F) [(2,20),(1,19),(0,18)] (a5 (c3 o3)) f1
lemma cW:H 10385856 (B 3959) 8:=b2 Vx (G cU (G (e2 (a4 (c3 o3)) E3) (G (a3 3959 (a2 cV)) a1))) Yy
lemma cX:H 419532800 F 3:=U (M':=1430) (A':=F) [(8,10),(2,4),(10,28),(8,27),(7,24),(4,16),(2,15),(1,12)] (a5 (b8 o3)) g9
lemma A7:H 419534400 (B 4015) 6:=b2 Vy (G (a3 4015 (a2 cX)) a1) Yz
lemma cY:H 218157888 (B 4031) 5:=U (M':=13315200) (A':=(B 4087)) [(10,22),(16,27),(22,26),(10,24),(10,15),(16,14),(15,13),(14,7),(13,12),(12,19),(10,9),(10,8),(9,17),(8,11),(7,6),(6,23)] (a4 (b8 o3)) y0
lemma cZ:H 486658048 F 4:=U (M':=1495) (A':=F) [(8,10),(6,7),(2,4),(0,1),(10,28),(8,27),(7,26),(6,24),(4,16),(2,15),(1,14),(0,12)] (a5 (b9 l9)) E8
lemma dA:H 486659904 (B 4015) 8:=b2 Vz (G Y1 (G A7 (G (e2 (a4 (b9 l9)) cY) (G (a3 4015 (a2 cZ)) a1)))) Za
lemma dB:H 5591061 (B 4031) 5:=U (M':=119275968) (A':=(B 4087)) [(22,16),(22,14),(22,6),(6,24),(16,7),(14,25),(12,19),(7,2),(6,0),(4,8),(2,26),(0,20)] (a5 (c1 l9)) A5
lemma Z4:H 22554169365 (B 4023) 7:=b2 Wa (G (e2 (a4 (c1 l9)) dB) (G (e2 (a5 (c3 l9)) Bs) a1)) Zb
lemma dC:H 22554170688 (B 4023) 7:=U (M':=22554169365) (A':=(B 4023)) [(32,34),(20,22),(14,16),(2,4),(4,10),(2,8),(0,6)] (a4 (c3 l9)) Z4
lemma Z5:H 323749056 (B 4087) 5:=U (M':=119275968) (A':=(B 4087)) [(8,28),(20,22),(8,26),(8,10),(7,25),(6,24)] (a5 (b8 l9)) A5
lemma dD:H 391906752 (B 4023) 7:=b2 Wb (G (e2 (a4 (b8 l9)) Z5) (G (e2 (a5 (b9 o5)) A5) a1)) Zc
lemma dE:H 5592405 (B 4023) 7:=U (M':=391906752) (A':=(B 4023)) [(16,14),(16,12),(14,4),(14,24),(12,2),(16,25),(14,7),(12,19),(2,26),(7,0),(6,20),(4,28),(2,10),(0,22)] (a4 (b9 o5)) dD
lemma dF:H 22554170709 (B 4023) 9:=b2 Wc (G dC (G Z4 (G dE a1))) Zd
lemma dG:H 954204160 F 3:=U (M':=455) (A':=F) [(6,8),(6,7),(0,2),(0,1),(8,29),(7,28),(6,27),(2,23),(1,22),(0,21)] (a5 (c1 o5)) s0
lemma dH:H 61083746304 (B 4055) 7:=b2 Wd (G (a3 4055 (a2 dG)) a1) Ze
lemma dI:H 10918464 (B 3061) 8:=b2 We a1 Zf
lemma dJ:H 954433536 (B 3063) 6:=U (M':=419534400) (A':=(B 4015)) [(10,29),(10,24),(6,12),(6,9),(16,27),(12,23),(10,22),(9,21),(6,17)] (a4 (c1 o5)) A7
lemma dK:H 426086400 (B 3063) 6:=U (M':=419534400) (A':=(B 4015)) [(10,24),(16,27),(12,9),(10,22),(9,21),(6,18)] (a5 (c3 o5)) A7
lemma Z6:H 18253681728 F 3:=U (M':=455) (A':=F) [(2,7),(8,34),(7,30),(6,0),(2,16),(1,12),(0,10)] (a4 (c3 o5)) s0
lemma Z7:H 52626398272 (B 4087) 6:=b2 Wf (G (a3 4087 (a2 Z6)) a1) Zg
lemma A8:H 6030807 F 6:=b2 Wg (G Bm (G v6 a1)) Zh
lemma dL:H 13048945 F 6:=U (M':=6030807) (A':=F) [(0,23),(17,1),(1,7),(7,19),(1,4),(4,16),(7,12),(6,22),(1,2),(4,8),(2,11),(1,5),(0,20)] (a5 (b8 o5)) A8
lemma dM:H 52626395185 F 6:=U (M':=14380416) (A':=F) [(17,23),(23,16),(17,10),(16,35),(11,34),(17,22),(17,13),(16,7),(10,30),(13,18),(11,19),(11,12),(10,5),(7,0),(5,14),(4,8),(0,20)] (a4 (b8 o5)) x8
lemma dN:H 52626398321 (B 4087) 8:=b2 Wh (G Z7 (G (a3 4087 (a2 dL)) (G (a3 4087 (a2 dM)) a1))) Zi
lemma Z8:H 53448481856 (B 4087) 8:=U (M':=52626398321) (A':=(B 4087)) [(5,29),(4,28),(0,24)] (a5 (b9 o6)) dN
lemma dO:H 954207744 (B 3063) 6:=U (M':=419534400) (A':=(B 4015)) [(10,16),(16,29),(16,6),(6,24),(16,23),(6,22),(12,21),(6,9),(10,27),(9,15),(6,11)] (a4 (b9 o6)) A7
lemma dP:H 419432000 F 3:=U (M':=455) (A':=F) [(6,2),(6,1),(8,28),(7,27),(6,0),(2,24),(1,10),(0,9)] (a5 (c1 o6)) s0
lemma dQ:H 419432025 (B 4015) 5:=b2 Wi (G (a3 4015 (a2 dP)) a1) Zj
lemma dR:H 9853248 (B 3831) 5:=U (M':=419432025) (A':=(B 4015)) [(20,18),(23,0),(20,24),(18,6),(6,3),(3,27),(3,9),(3,4),(6,17),(9,14),(0,28),(6,10),(4,12),(3,11),(0,8)] (a4 (c1 o6)) dQ
lemma dS:H 11983680 (B 3831) 6:=b2 Wj (G dR a1) Zk
lemma dT:H 61218459648 (B 3063) 6:=U (M':=11983680) (A':=(B 3831)) [(11,8),(11,9),(9,6),(8,20),(20,35),(6,14),(14,34),(11,33),(9,30),(8,22),(6,16)] (a5 (c3 o6)) dS
lemma dU:H 822287424 (B 3063) 6:=U (M':=22548664341) (A':=(B 4031)) [(29,24),(29,16),(28,12),(24,14),(14,34),(16,30),(14,17),(12,32),(0,2),(4,11),(2,10),(0,6)] (a4 (c3 o6)) B0
lemma dV:H 425985600 F 4:=U (M':=1835463) (A':=F) [(8,7),(8,6),(7,20),(6,19),(20,28),(19,27),(6,2),(6,1),(8,24),(7,22),(6,0),(2,21),(1,10),(0,9)] (a5 (b8 o6)) v6
lemma dW:H 460064448 (B 4023) 7:=b2 Wk (G (e2 (a4 (b8 l9)) Z5) (G (a3 4023 (a2 dV)) a1)) Zl
lemma dX:H 835132480 (B 2039) 7:=U (M':=460064448) (A':=(B 4023)) [(22,29),(22,23),(22,10),(23,18),(22,24),(18,16),(18,6),(17,21),(16,27),(6,19),(10,25),(9,12),(6,11),(6,7)] (a4 (b8 o6)) dW
lemma dY:H 52626398272 (B 2039) 7:=b2 Wl (G (a3 2039 (a2 Z6)) a1) Zm
lemma E4:H 53448478720 F 6:=U (M':=14380416) (A':=F) [(17,11),(17,23),(17,14),(11,8),(8,20),(23,16),(8,10),(20,35),(16,34),(8,22),(17,13),(16,7),(14,30),(13,29),(7,19),(11,28),(10,24),(8,18),(7,12)] (a5 (b9 o8)) x8
lemma dZ:H 834931776 (B 2039) 5:=U (M':=323749056) (A':=(B 4015)) [(25,29),(19,7),(19,24),(19,23),(18,6),(7,28),(6,22),(7,11),(6,10)] (a4 (b9 o8)) Y2
lemma eA:H 53448481856 (B 2039) 9:=b2 Wm (G dX (G dY (G (a3 2039 (a2 E4)) (G dZ a1)))) Zn
lemma eB:H 954207744 F 5:=U (M':=29127) (A':=F) [(8,0),(7,2),(6,1),(1,29),(0,28),(2,27),(2,12),(1,14),(0,13),(8,23),(7,22),(6,21),(2,11),(1,10),(0,9)] (a5 (c1 o8)) f1
lemma eC:H 477103872 F 5:=U (M':=29127) (A':=F) [(8,6),(7,2),(6,1),(2,0),(1,28),(0,27),(8,26),(1,14),(0,13),(8,12),(7,22),(6,21),(2,20),(1,10),(0,9)] (a4 (c1 o8)) f1
lemma eD:H 886050048 F 4:=U (M':=1835463) (A':=F) [(20,8),(20,2),(2,18),(2,6),(20,0),(8,29),(18,28),(8,19),(0,7),(8,1),(7,26),(6,23),(2,22),(1,11),(0,10)] (a5 (c3 o8)) v6
lemma eE:H 1022365440 (B 4087) 6:=b2 Wn (G (a3 4087 (a2 eB)) (G (a3 4087 (a2 eC)) (G (a3 4087 (a2 eD)) a1))) Zo
lemma eF:H 971476992 (B 4087) 6:=U (M':=1022365440) (A':=(B 4087)) [(24,26),(18,20),(11,17),(10,16),(9,15),(8,12)] (a4 (c3 o8)) eE
lemma eG:H 971247168 F 6:=U (M':=6030807) (A':=F) [(10,8),(8,7),(7,6),(6,22),(22,20),(10,19),(20,29),(19,28),(6,4),(10,2),(6,1),(8,27),(7,24),(6,0),(4,23),(2,21),(1,11),(0,9)] (a5 (b8 o8)) A8
lemma Z9:H 835132480 F 6:=U (M':=6030807) (A':=F) [(2,8),(8,20),(2,0),(20,29),(0,28),(0,1),(2,7),(1,19),(0,4),(8,24),(7,23),(6,22),(4,17),(2,16),(1,12),(0,11)] (a4 (b8 o8)) A8
lemma Aa:H 835129344 F 4:=U (M':=1835463) (A':=F) [(8,2),(20,29),(2,28),(18,0),(2,19),(0,7),(0,1),(8,24),(7,23),(6,22),(2,17),(1,16),(0,12)] (a5 (b9 p0)) v6
lemma eH:H 971480640 (B 4087) 8:=b2 Wo (G eF (G (a3 4087 (a2 eG)) (G (a3 4087 (a2 Z9)) (G (a3 4087 (a2 Z1)) (G (a3 4087 (a2 Z2)) (G (a3 4087 (a2 Aa)) a1)))))) Zp
lemma eI:H 112347 F 5:=b2 Wp (G Y5 a1) Zq
lemma eJ:H 54774411264 F 5:=U (M':=112347) (A':=F) [(13,15),(12,16),(12,7),(12,6),(13,9),(16,10),(16,1),(16,0),(15,35),(13,3),(12,4),(10,34),(9,31),(7,30),(6,23),(4,22),(3,19),(1,18),(0,17)] (a4 (b9 p0)) eI
lemma eK:H 54539059200 (B 4087) 5:=U (M':=9320640) (A':=(B 4087)) [(12,6),(6,18),(6,23),(18,35),(17,34),(13,31),(12,29),(11,28),(7,25),(6,22)] (a5 (c1 p0)) E3
lemma eL:H 323825664 F 5:=U (M':=29127) (A':=F) [(8,7),(7,6),(6,2),(2,1),(1,0),(0,14),(14,28),(8,25),(7,24),(6,22),(2,19),(1,18),(0,16)] (a4 (c1 p0)) f1
lemma eM:H 852172800 F 5:=U (M':=29127) (A':=F) [(6,8),(8,7),(7,0),(6,2),(2,1),(1,12),(0,14),(14,29),(12,28),(8,25),(7,23),(6,22),(2,19),(1,17),(0,16)] (a5 (c3 p0)) f1
lemma eN:H 20724842496 (B 4087) 5:=U (M':=13315200) (A':=(B 4087)) [(17,13),(13,11),(11,7),(7,34),(7,23),(7,22),(17,31),(16,30),(13,28),(11,25),(10,24),(7,18)] (a4 (c3 p0)) y0
lemma eO:H 20406153216 F 4:=U (M':=54093) (A':=F) [(8,9),(9,6),(8,2),(6,3),(3,0),(2,14),(0,34),(14,31),(0,15),(9,30),(8,22),(6,19),(3,18),(2,16),(0,13)] (a5 (b8 p0)) m7
lemma eP:H 55630049280 (B 4087) 8:=b2 Wq (G (a3 4087 (a2 E4)) (G (a3 4087 (a2 eJ)) (G eK (G (a3 4087 (a2 eL)) (G (a3 4087 (a2 eM)) (G eN (G (a3 4087 (a2 Aa)) (G (a3 4087 (a2 eO)) a1)))))))) Zr
lemma eQ:H 62174760960 (B 4087) 8:=U (M':=55630049280) (A':=(B 4087)) [(31,33),(25,27),(19,21),(13,15)] (a4 (b8 p0)) eP
lemma eR:H 27269632000 F 6:=U (M':=162279) (A':=F) [(11,17),(11,8),(8,14),(5,2),(5,12),(2,0),(17,34),(12,7),(0,13),(14,33),(13,30),(12,1),(11,28),(8,27),(7,24),(6,22),(5,21),(2,18),(1,16),(0,15)] (a5 (b9 p3)) x9
lemma eS:H 117469639 F 6:=U (M':=6030807) (A':=F) [(6,0),(0,26),(6,25),(18,24),(18,14),(14,7),(7,1),(1,19),(7,13),(7,2),(6,20),(1,12),(2,10),(1,4),(0,22)] (a4 (b9 p3)) A8
lemma eT:H 218157901 F 5:=U (M':=13581504) (A':=F) [(16,10),(10,27),(22,26),(16,24),(10,15),(15,14),(16,9),(15,17),(14,23),(9,8),(11,3),(10,2),(9,13),(8,19),(0,7),(3,12),(2,18),(0,6)] (a5 (c1 p3)) Y7
lemma eU:H 251720655 F 7:=b2 Wr (G eS (G q6 (G eT a1))) Zs
lemma eV:H 62174531136 F 7:=U (M':=251720655) (A':=F) [(3,9),(9,2),(3,8),(27,14),(2,35),(8,34),(2,26),(8,0),(0,6),(3,12),(2,24),(15,33),(14,30),(9,29),(12,28),(0,7),(9,13),(8,23),(7,22),(6,25),(3,21),(2,18),(1,11),(0,10)] (a4 (c1 p3)) eU
lemma Kl:Z 62174764608 (B 3031) 10 []:=f6 Pe (G (e2 (a5 (c3 p3)) dH) a1) Ja
lemma Km:Z 62174764608 (B 3061) 10 [67645734912]:=f6 Pf (G dI a1) Jb
lemma Kn:Z 62174764608 (B 3063) 10 [4032,67645734912]:=f6 Pg (G dJ (G dK (G (e2 (a4 (c3 p3)) Z8) (G dO (G dT (G dU a1)))))) Jc
lemma Ko:Z 62174764608 (B 3063) 10 [67645734912]:=h5 4032 (a5 (b8 p3)) Km Kn
lemma Kp:Z 62174764608 (B 3063) 10 []:=h5 67645734912 (a4 (b8 p3)) Kl Ko
lemma Kq:Z 62174764608 (B 3575) 10 [17452565520]:=f6 Ph (G Z3 a1) Jd
lemma Kr:Z 62174764608 (B 2039) 10 [8726282760,17452565520]:=f6 Pi (G eA a1) Je
lemma Ks:Z 62174764608 (B 4087) 10 [34905131040,8726282760,17452565520]:=f6 Pj (G Z8 (G eH (G eQ (G Z7 (G (a3 4087 (a2 eR)) (G (a3 4087 (a2 eV)) (G (a3 4087 (a2 E4)) (G (a3 4087 (a2 Z9)) a1)))))))) Jf
lemma Kt:Z 62174764608 (B 4087) 10 [8726282760,17452565520]:=h5 34905131040 (a5 (b9 p4)) Kr Ks
lemma Ku:Z 62174764608 (B 4087) 10 [17452565520]:=h5 8726282760 (a4 (b9 p4)) Kq Kt
lemma Hb:Z 62174764608 (B 4087) 10 []:=h5 17452565520 (a5 (c1 p4)) Kp Ku
lemma eW:H 62174764608 (B 4087) 10:=v8 Hb
lemma Rl:Z 68719476735 (B 2015) 13 (B 2015):=b7 Mu (G kJ a1) Pn
lemma Rm:Z 68719476735 (B 2031) 13 (B 2031):=b7 Mv (G (a3 2031 (a2 e0)) a1) Po
lemma Rn:Z 68719476735 (B 2039) 13 (B 2039):=b7 Mw (G bK a1) Pp
lemma Ro:Z 68719476735 (B 2043) 13 (B 2043):=b7 Mx (G (a3 2043 (a2 e0)) a1) Pq
lemma Rp:Z 68719476735 (B 2045) 13 (B 2045):=b7 My (G (a3 2045 (a2 e0)) a1) Pr
lemma Rq:Z 68719476735 (B 2046) 13 (B 2046):=b7 Mz (G (a3 2046 (a2 e0)) a1) Ps
lemma Rr:Z 68719476735 (B 2047) 13 (B 2047):=b7 Na (G (a3 2047 (a2 e0)) a1) Pt
lemma Rs:Z 68719476735 (B 3039) 13 (B 3039):=b7 Nb (G (e2 (a4 (c1 p4)) A6) a1) Pu
lemma Rt:Z 68719476735 (B 3055) 13 (B 3055):=b7 Nc (G (a3 3055 (a2 e0)) a1) Pv
lemma Ru:Z 68719476735 (B 3063) 13 (B 3063):=b7 Nd (G bW a1) Pw
lemma Rv:Z 68719476735 (B 3067) 13 (B 3067):=b7 Nf (G (a3 3067 (a2 e0)) a1) Px
lemma Rw:Z 68719476735 (B 3069) 13 (B 3069):=b7 Ng (G (a3 3069 (a2 e0)) a1) Py
lemma Rx:Z 68719476735 (B 3070) 13 (B 3070):=b7 Nh (G (a3 3070 (a2 e0)) a1) Pz
lemma Ry:Z 68719476735 (B 3071) 13 (B 3071):=b7 Ni (G (a3 3071 (a2 e0)) a1) Qa
lemma Rz:Z 68719476735 (B 3551) 13 (B 3551):=b7 Nj (G cM a1) Qb
lemma Sa:Z 68719476735 (B 3567) 13 (B 3567):=b7 Nk (G (a3 3567 (a2 e0)) a1) Qc
lemma Sb:Z 68719476735 (B 3575) 13 (B 3575):=b7 Nl (G Z3 a1) Qd
lemma Sc:Z 68719476735 (B 3579) 13 (B 3579):=b7 Nm (G (a3 3579 (a2 e0)) a1) Qe
lemma Sd:Z 68719476735 (B 3581) 13 (B 3581):=b7 Nn (G (a3 3581 (a2 e0)) a1) Qf
lemma Se:Z 68719476735 (B 3582) 13 (B 3582):=b7 No (G (a3 3582 (a2 e0)) a1) Qg
lemma Sf:Z 68719476735 (B 3583) 13 (B 3583):=b7 Np (G (a3 3583 (a2 e0)) a1) Qh
lemma Sg:Z 68719476735 (B 3807) 13 (B 3807):=b7 Nq (G (e2 (a5 (c3 p4)) A6) a1) Qi
lemma Sh:Z 68719476735 (B 3823) 13 (B 3823):=b7 Nr (G (a3 3823 (a2 e0)) a1) Qj
lemma Si:Z 68719476735 (B 3831) 13 (B 3831):=b7 Ns (G E0 a1) Qk
lemma Sj:Z 68719476735 (B 3835) 13 (B 3835):=b7 Nt (G (a3 3835 (a2 e0)) a1) Ql
lemma Sk:Z 68719476735 (B 3837) 13 (B 3837):=b7 Nu (G (a3 3837 (a2 e0)) a1) Qm
lemma Sl:Z 68719476735 (B 3838) 13 (B 3838):=b7 Nv (G (a3 3838 (a2 e0)) a1) Qn
lemma Sm:Z 68719476735 (B 3839) 13 (B 3839):=b7 Nw (G (a3 3839 (a2 e0)) a1) Qo
lemma Sn:Z 68719476735 (B 3935) 13 (B 3935):=b7 Nx (G (e2 (a4 (c3 p4)) A6) a1) Qp
lemma So:Z 68719476735 (B 3951) 13 (B 3951):=b7 Ny (G (a3 3951 (a2 e0)) a1) Qq
lemma Sp:Z 68719476735 (B 3959) 13 (B 3959):=b7 Nz (G cW a1) Qr
lemma Sq:Z 68719476735 (B 3963) 13 (B 3963):=b7 Oa (G (a3 3963 (a2 e0)) a1) Qs
lemma Sr:Z 68719476735 (B 3965) 13 (B 3965):=b7 Ob (G (a3 3965 (a2 e0)) a1) Qt
lemma Ss:Z 68719476735 (B 3966) 13 (B 3966):=b7 Oc (G (a3 3966 (a2 e0)) a1) Qu
lemma Su:Z 68719476735 (B 3967) 13 (B 3967):=b7 Od (G (a3 3967 (a2 e0)) a1) Qv
lemma Sv:Z 68719476735 (B 3999) 13 (B 3999):=b7 Oe (G (e2 (a5 (b8 p4)) t8) a1) Qw
lemma Sw:Z 68719476735 (B 4015) 13 (B 4015):=b7 Of (G dA a1) Qx
lemma Sx:Z 68719476735 (B 4023) 13 (B 4023):=b7 Og (G dF a1) Qy
lemma Sy:Z 68719476735 (B 4027) 13 (B 4027):=b7 Oh (G (e2 (a4 (b8 p4)) t8) a1) Qz
lemma Sz:Z 68719476735 (B 4029) 13 (B 4029):=b7 Oi (G (e2 (a5 K5) t8) a1) Ra
lemma Ta:Z 68719476735 (B 4030) 13 (B 4030):=b7 Oj (G (e2 (a4 K5) t8) a1) Rb
lemma Tb:Z 68719476735 (B 4031) 13 (B 4031):=b7 Ok (G t8 a1) Rc
lemma Tc:Z 68719476735 (B 4063) 13 (B 4063):=b7 Ol (G A6 a1) Rd
lemma Td:Z 68719476735 (B 4079) 13 (B 4079):=b7 Om (G (a3 4079 (a2 e0)) a1) Re
lemma Te:Z 68719476735 (B 4087) 13 (B 4087):=b7 On (G eW a1) Rf
lemma Tf:Z 68719476735 (B 4091) 13 (B 4091):=b7 Oo (G (a3 4091 (a2 e0)) a1) Rg
lemma Tg:Z 68719476735 (B 4093) 13 (B 4093):=b7 Op (G (a3 4093 (a2 e0)) a1) Rh
lemma Th:Z 68719476735 (B 4094) 13 (B 4094):=b7 Oq (G (a3 4094 (a2 e0)) a1) Ri
lemma Ti:Z 68719476735 (B 4095) 13 (B 4095):=b7 Os (G e0 a1) Rj
abbrev K3:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Gf:List E:=V 68719476735 1876247781 [] F
abbrev Fj:List (List E):=Gf.sublists.filter (fun l=>d8 68719476735 [] l&&X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:Fj.all (fun l=>K3.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dm:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Cp {m:ℕ} (h:Z 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬i9 (b4 68719476735) (d4 68719476735) 1876247781 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Dm x (H8 F m x hx)
  simpa [Bool.and_eq_true,e5,and_assoc] using hp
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
theorem Eu
  (every:∀ m ∈ K3,Z 68719476735 (B m) 13 (B m)):z6 68719476735 13:=by
 apply a2
 apply v8
 have chk:Y 68719476735 1876247781 66843228954 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Ec (C0 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Eo l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Cp (every m hm) zs hz hp
lemma Eq:z6 68719476735 13:=Eu (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rl (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rm (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rn (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ro (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rp (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rq (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rr (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rs (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rt (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ru (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rv (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rw (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rx (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ry (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Rz (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sa (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sb (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sc (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sd (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Se (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sf (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sg (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sh (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Si (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sj (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sk (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sl (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sm (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sn (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) So (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sp (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sq (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sr (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ss (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Su (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sv (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sw (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sx (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sy (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Sz (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ta (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Tb (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Tc (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Td (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Te (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Tf (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Tg (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Th (G (P:=fun m:ℕ=>Z 68719476735 (B m) 13 (B m)) Ti a1)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,D7 g) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(1876247781:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e1 d2 (E6 d2) (d0 m3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Gm i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d0 m3 i=0
      . exact Or.inl hx0
      . by_cases hx1:d0 m3 i=d2
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Es N5 (Nat.le_of_not_lt h))
 have hfin:d0 (x3 C.gates m3) C.output=e3:=by
  rw [← Gl,d0,Fg,List.map_map]
  congr 1;unfold m3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=I8 (Ge C.gates hF B9.1 B9.2.1 12 m3 (E6 d2) N5 Pk hinv C.output hfin) hs
 rw [← B9.2.2] at hb
 exact Eq hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Tn (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (1876247781:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125262__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def D8:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,11]⟩,⟨.not,[2]⟩,⟨.and,[12,13]⟩,⟨.or,[8,14]⟩,⟨.or,[0,15]⟩,⟨.or,[1,10]⟩,⟨.or,[9,16]⟩,⟨.and,[17,18]⟩,⟨.or,[5,19]⟩,⟨.or,[15,17]⟩,⟨.not,[20]⟩,⟨.and,[6,13]⟩,⟨.and,[21,22]⟩,⟨.or,[23,24]⟩],25⟩
theorem Tj:PEqualNP.MetaComplexity.FanInTwo D8:=by
 intro g hg
 simp only [D8,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125262__k14_aux
open PEqualNP.Outside.V_meta_125262__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125262__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1876247781 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1876247781 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨D8, Tj, ?_, ?_, ?_⟩, fun C hb hrb hr => Tn C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
