import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125348__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e4:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>e4 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e4 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,e4 k (insert z av))
def e7:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>e7 u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e7 u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,e7 u (insert z av0) av)
def P3 (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def j0 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,P3 bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e1:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',j0 bop uop s z s'/\e1 zs s'
variable {bop uop goal}
theorem C5 {k n:ℕ} {av:Finset α} (h:e4 bop uop goal k av) (hle:k ≤ n) :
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
theorem B4 {u:ℕ} {av0 av1 av2:Finset α}
  (h:e7 bop uop u av0 av1) (hsub:av2 ⊆ av1):e7 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem H8 {u m:ℕ} {av0 av:Finset α}
  (hr:e7 bop uop u av0 av) (hb:e4 bop uop goal m av) :
  e4 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using y6 hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem G8 {u:ℕ} {av0 av:Finset α} (h:e7 bop uop u av0 av) :
  e7 bop uop (u+1) av0 av:=Or.inl h
theorem H2 {u:ℕ} {av0 av:Finset α} (h:e7 bop uop u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e7 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem H3 {u:ℕ} {av0 av:Finset α} (h:e7 bop uop u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e7 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem Da {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e7 bop uop u av0 s) (hs:j0 bop uop s z s') :
  e7 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B4 (H2 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B4 (H3 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem H4 {k:ℕ} {av:Finset α} (h:e4 bop uop goal k av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,e1 bop uop goal zs s:=by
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
theorem Co {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s) :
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
theorem m1 {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s) :
  s.card ≤ zs.length+1:=by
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
theorem Cj (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem B6 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=m1 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
 ∃ A rest:Finset ℕ,P3 bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i4:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',C3 bop uop ls s z s'/\i4 z zs s'
variable {bop uop goal}
theorem q6 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i4 bop uop goal ls zs s) :
  e1 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Dj {s0 s1 e2:Finset ℕ} {z1 z2:ℕ}
  (h1:j0 bop uop s0 z1 s1) (h2:j0 bop uop s1 z2 e2)
  (hnot:¬ C3 bop uop z1 s1 z2 e2) :
  (∃ s' ⊆ s0,j0 bop uop s' z1 e2) \/
  (z2 < z1/\∃ sm,j0 bop uop s0 z2 sm/\j0 bop uop sm z1 e2):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,q5,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,q5,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ q5:=by
  have hm:z1 ∈ A2 ∪ q5:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=q5.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 q5
 have hr2_eq:q5=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
def u5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u5 xs ys)
 | _,_=>False
lemma Ci (pfx:List ℕ) {xs ys:List ℕ} (h:u5 xs ys) :
  u5 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Dp:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u5 ys xs:=by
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
def g0 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,j0 bop uop s0 z sm/\g0 bop uop zs sm s
lemma Cy {p q:List ℕ} {s0 s1 e2:Finset ℕ}
  (h1:g0 bop uop p s0 s1) (h2:g0 bop uop q s1 e2) :
  g0 bop uop (p++q) s0 e2:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Dk {p:List ℕ} {s0 s1 e2:Finset ℕ} {z:ℕ}
  (h1:g0 bop uop p s0 s1) (h2:j0 bop uop s1 z e2) :
  g0 bop uop (p++[z]) s0 e2 :=
 Cy h1 ⟨e2,h2,rfl⟩
lemma Cd {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:g0 bop uop p s0 s1) (h2:e1 bop uop goal q s1) :
  e1 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Ct {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:g0 bop uop p s0 s) :
  e7 bop uop p.length av0 s:=by
 have h0:e7 bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 e2:Finset ℕ),
   e7 bop uop u av0 s1->g0 bop uop p s1 e2->e7 bop uop (u+p.length) av0 e2:=by
  intro p;induction p with
  | nil=>intro u s1 e2 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 e2 hr ⟨sm,hst,htr⟩
   have hr':=Da hr hst
   have res:=ih (u+1) sm e2 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Cx {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e1 bop uop goal ys s')->¬ u5 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   g0 bop uop pfx s0 s ->
   e1 bop uop goal sfx s ->
   i4 bop uop goal (pfx.getLastD 0) sfx s:=by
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
    have hsplit:∃ s_prev,g0 bop uop prev_rev.reverse s0 s_prev/\j0 bop uop s_prev z1 s:=by
     rw [hp] at hreach
     have go:∀ L s_cur,g0 bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,g0 bop uop L s_cur s_prev/\j0 bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold g0 at hr
       rcases hr with ⟨sm,hs1,hsm⟩
       unfold g0 at hsm;subst hsm
       exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm,j0 bop uop s_cur u sm/\g0 bop uop (us++[z1]) sm s at hr
       rcases hr with ⟨sm,hsu,htr_u⟩
       obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
       exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
    rcases Dj hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:e7 bop uop prev_rev.reverse.length av0 s' :=
       B4 (Ct hs0 hr_prev) hs'sub
      have htr_short:e1 bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:e4 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Co htr_short
      have hb_all:e4 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       H8 hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=H4 hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:e1 bop uop goal ys s0 :=
       Cd hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:u5 ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact Ci prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':g0 bop uop (pfx++[z2]) s0 s_next:=Dk hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem Dq {k:ℕ} {av0:Finset ℕ} (h:e4 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,i4 bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=H4 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Dp t (fun xs=>∃ s ⊆ av0,e1 bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Cx hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem j8 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem f5 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem U {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Kz {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem y4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma L5 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma d4 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma t0 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem f9 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y8 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma h5 (x:ℕ):a7 x 0=x % 64:=by rw [y8];simp
lemma g9 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [y8,y8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m2 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w4 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma G6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [h5] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [g9] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [h5,h5,h5,hmod]
    | succ l=>rw [g9,g9,g9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 y l ≤ a7 x l) ->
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
  have h0:y % 64 ≤ x % 64:=by simpa [h5] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l ≤ a7 (x/64) l:=fun l hl=>by
   simpa [g9] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a7 b l ≤ a7 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [h5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g9] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [h5,h5,h5,hmod]
  | succ l=>rw [g9,g9,g9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def e9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*e9 L
def j4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j4 K rest
lemma t5:∀ (L x:ℕ),x < 64^L ->
  (x&&&e9 L=e9 L<->∀ l < L,32 ≤ a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [e9]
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
  unfold e9
  have hm:(32+64*e9 L) % 64=32:=by omega
  have hd:(32+64*e9 L)/64=e9 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [h5];exact h0
    | succ l=>rw [g9];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [h5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g9] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma G7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  j4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (j4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j4
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [h5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g9]
     have hdiv:((32+K - p.2)+64*j4 K rest)/64=j4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma v8 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma D0 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma C6 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Ds {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cz {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dg {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dt {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dv {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q8 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d2 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d8 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma K7 (M a b:ℕ):b2 M a b=b2 M b a:=by
 simp [b2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma h6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w3 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m3 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma G9 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d8 M' av (a&&&M')) (hb:d8 M' av (b&&&M'))
  (hz:z ∈ b2 M a b) :
  d8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b2 M' a' b'):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [h6] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,h6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [h9] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m3 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m3 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma H0 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d8 M' av (a&&&M')) (hz:z ∈ d2 M a) :
  d8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d2 M' a'):=by
 simp only [d2,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w3 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c5 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i6 (M' w:ℕ):c5 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c5;simp
theorem G4 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e1 (b2 M) (d2 M) target zs s ->
   (∀ w ∈ s,d8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c5 M' w=true)).card ≤ zs.length /\
    e4 (b2 M') (d2 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c5 M' target=false:=by
   cases h:c5 M' target
   . rfl
   . rcases (i6 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c5 M' w=true)=∅:=by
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
  have hinv_rest:∀ w ∈ rest,d8 M' av (w&&&M'):=fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c5 M' w=true)).card ≤
      (rest.filter (fun w=>c5 M' w=true)).card +
      (if c5 M' a=true then 1 else 0)+(if c5 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c5 M' w=true))
      (rest.filter (fun w=>c5 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c5 M' w=true)).card ≤
       (if c5 M' a=true then 1 else 0)+(if c5 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c5 M' w=true)).card =
      (rest.filter (fun w=>c5 M' w=true)).card+(if c5 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c5 M' a=true->c5 M' b=true->c5 M' z=true:=by
     intro hfa hfb
     rw [i6] at hfa hfb ⊢
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [h6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c5 M' a=true\/c5 M' b=true\/c5 M' z=true
    . have hz_in:d8 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i6 M' a).mp hfa with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h0];left;simp
           . rw [h9,h0,Nat.zero_or];exact hb_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h9,h1,Nat.or_comm,m3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i6 M' b).mp hfb with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h0];left;simp
           . rw [h9,h0,Nat.or_zero];exact ha_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h9,h1,m3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i6 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c5 M' a <;> cases hfb:c5 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c5 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c5 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c5 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases G9 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hflat_eq:c5 M' z=c5 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i6,i6,w3 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c5 M' w=true)).card ≤
      (rest.filter (fun w=>c5 M' w=true)).card+(if c5 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c5 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c5 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c5 M' w=true)).card =
      (rest.filter (fun w=>c5 M' w=true)).card+(if c5 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c5 M' a=true
    . have hz_in:d8 M' av (z&&&M'):=by
       rcases (i6 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases H0 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
      . have hinv':∀ w ∈ insert z rest,d8 M' (insert (z&&&M') av) (w&&&M'):=by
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
def m0:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m0 l
theorem C4 (l:List Bool) (i:ℕ):(m0 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m0]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m0,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m0];cases b
   . simp
   . simp;omega
def e8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m0 (pairs.map fun pq=>w.testBit pq.1)
def f1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m0 (pairs.map fun pq=>w.testBit pq.2)
lemma H6 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i8 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [e8,C4,H6]
lemma i7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f1,C4,H6]
lemma Mx (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a&&&b)=e8 pairs a&&&e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i8,i8,i8]
 split_ifs <;> simp
lemma Od (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a|||b)=e8 pairs a|||e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i8,i8,i8]
 split_ifs <;> simp
lemma Ml (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a&&&b)=f1 pairs a&&&f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i7,i7,i7]
 split_ifs <;> simp
lemma Ny (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a|||b)=f1 pairs a|||f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i7,i7,i7]
 split_ifs <;> simp
lemma My {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  e8 pairs (M^^^a)=(2^pairs.length - 1)^^^e8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i8,i8]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Mm {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f1 pairs (M^^^a)=(2^pairs.length - 1)^^^f1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i7,i7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def k0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma I1 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ k0 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [k0,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure E where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure J where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def c9 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def y0 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem q2 (n:ℕ) (f:ℕ->Bool):c9 n f=f n:=by cases n <;> rfl
theorem Ui {α:Type} (n:ℕ) (f:ℕ->α):y0 n f=f n:=by cases n <;> rfl
def d6 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h7 (x y:Bool):d6 x y=(x||y):=by cases x <;> rfl
def k4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def r9 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Nb (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):k4 ls a b s=true:=by
 unfold k4;simp only [f9]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Lm (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):r9 ls a s=true:=by
 unfold r9;simp only [f9]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c7 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c7 d w) ih) ws
theorem r3 (d:Bool):a8 d []=0:=rfl
theorem j7 (d:Bool) (w:E) (ws:List E):a8 d (w::ws)=(c7 d w)|||a8 d ws:=rfl
theorem I9 (d:Bool) (l1 l2:List E):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [r3]
 | cons x xs ih=>simp [j7,ih,Nat.or_assoc]
theorem C0 (d:Bool) (ws:List E) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(c7 d w).testBit r):=by
 induction ws with
 | nil=>simp [r3]
 | cons w ws ih=>simp [j7,ih]
def t9 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b9 sA=>Nat.beq (Nat.lor b9 sA) m60)
  (fun w tl ih =>
   y0 (Nat.land w.hi w.s1) (fun wA =>
   y0 (a8 true tl) (fun suf =>
   fun b9 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (c9 (Nat.lor b9 w.s0) (fun r1 =>
      c9 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (d6
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60))
        (Nat.beq r1 b9))))
     true (Nat.beq (Nat.lor b9 sA) m60))))
  ws
def u2 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t9 m60 ws 0 0) true (Nat.beq (a8 false ws) m60)
def E2 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Oe (z:ℕ) (ws:List E):E2 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (E2 z xs) true (Nat.beq z x.tt)=_
  rw [f9,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g3 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (E2 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem H7 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  g3 cell z ws=true:=by
 unfold g3;simp only [f9,Oe]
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
def t1 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem D5 (xs:List E):∀ acc k,t1 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change t1 xs (x::acc) k=_;rw [ih];simp
def g1 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem J8 (target:ℕ) (ws:List E):g1 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g1];rfl
  | cons _ _=>simp [g1]
def k3 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d6 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def r7 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c9 (Nat.land a.tt b.tt) fun ab =>
     c9 (Nat.lor a.tt b.tt) fun aob =>
      d6 (Nat.beq a.tt target)
      (d6 (Nat.beq b.tt target)
      (d6 (Nat.beq ab target)
      (d6 (Nat.beq aob target)
      (d6 (Nat.beq ab ngoal)
      (d6 (Nat.beq aob ngoal)
       (c9 (Nat.xor cell a.tt) fun na =>
       c9 (Nat.xor cell b.tt) fun nb =>
        d6 (Nat.beq (Nat.land na b.tt) target)
        (d6 (Nat.beq (Nat.lor na b.tt) target)
        (d6 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (c9 (Nat.land a.tt b.tt) fun ab =>
      c9 (Nat.lor a.tt b.tt) fun aob =>
       d6 (Nat.beq a.tt target)
       (d6 (Nat.beq b.tt target)
       (d6 (Nat.beq c.tt target)
       (d6 (Nat.beq (Nat.land ab c.tt) target)
       (d6 (Nat.beq (Nat.lor aob c.tt) target)
       (d6 (Nat.beq (Nat.lor ab c.tt) target)
       (d6 (Nat.beq (Nat.land aob c.tt) target)
       (d6 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (d6 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (d6 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def x1 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem N6 (ws:List E):x1 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change x1 _+1=_+1;rw [ih]
def o7 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (u2 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a8 false c) m60))
  chkT
def z9 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def A0 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem K9 (ws:List E):z9 ws=a8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (z9 ws)=Nat.lor w.s0 (a8 false ws);rw [ih]
theorem L3 (ws:List E):A0 ws=a8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (A0 ws)=Nat.lor w.s1 (a8 true ws);rw [ih]
def J4 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c9 (Nat.xor zlo zhi) fun zs1 =>
 c9 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (t1 mid post fun m=>t1 pre m fun r =>
    next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (z9 post)) zs0) m60)
def J5 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c9 (Nat.lor x y) fun zc =>
 c9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (J4 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u0 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (J5 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (k4 ls a.tt b.tt tt)
def y7 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (u0 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (u0 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def C1 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (y7 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def N3 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c9 (Nat.xor zlo zhi) fun zs1 =>
 c9 (Nat.land zlo zs1) fun zs0 =>
 c9 (Nat.lor (Nat.lor pmCut (A0 post)) zs1) fun baseZ =>
  t1 mid post fun m=>t1 pre m fun r =>
   d6
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (o7 m60 false (Nat.beq sz maxNext) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (d6
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (o7 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ a.s1) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (d6
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (o7 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ b.s1) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (o7 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext))))
def N4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c9 (Nat.lor x y) fun zc =>
 c9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (N3 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (N4 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (k4 ls a.tt b.tt tt)
def z6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (u6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (u6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def C9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (z6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def P4 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a:E) (preCut:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 c9 (Nat.xor m60 a.lo) fun zlo =>
 c9 (Nat.xor m60 a.hi) fun zhi =>
 c9 (Nat.land a.hi a.s1) fun zs0 =>
 c9 (Nat.lor (Nat.lor preCut (A0 post)) a.s1) fun baseZ =>
  t1 pre post fun r =>
   d6
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (o7 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (o7 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext))
def P5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 c9 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (P4 m60 guard maxNext sz next a preCut pre post tt pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def A8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E):Bool :=
 c9 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (P5 cell m60 guard maxNext sz pz next ws a preCut pre post tt)
   (r9 ls a.tt tt)
def F4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (A8 cell m60 guard maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def w8 (cell target m60 guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 c9 (x1 ws) fun sz =>
  c9 (Nat.succ nk) fun maxNext =>
   d6 (g1 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (d6 (C9 cell m60 guard maxNext sz ls pz next ws ws [] 0)
        (F4 cell m60 guard maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (C1 cell m60 guard ls pz next ws ws [] 0)
      (Nat.beq (z9 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def T (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (fun _ _ ws=>g1 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
    (fun _ _ ws=>k3 target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
      (fun _ _ ws=>r7 cell target ngoal ws)
      (fun k2 _=>w8 cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
      k1)
    k)
def g7 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def j9 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List J :=
 if chkT then (if Nat.beq (a8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if u2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem J6 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  o7 m60 chkT chkS next ls pz c=(j9 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold o7 j9;simp only [f9]
 cases chkT <;> cases chkS <;> cases Nat.beq (a8 false c) m60 <;> cases u2 m60 c <;> simp
def g4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List J :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !k4 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g3 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a8 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then j9 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then j9 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then j9 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then j9 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def j6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List J
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c7 d b
  let r:=g7 pre mid post
  g4 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  g4 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  j6 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c7 d a
  j6 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i0 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def r5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r post:List E):List J :=
 let tt:=Nat.xor cell a.tt
 if !r9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g3 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ:=Nat.lor (Nat.lor preCut (a8 d post)) (if d then a.s1 else zs0)
 (if Nat.ble sz maxNext&&Nat.beq baseZ m60
  then j9 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then j9 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def l6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::post,pre,preCut =>
  r5 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  l6 cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (c7 d a))
def g2 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=x1 st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a8 false st0.ws) m60 then i0 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  i0 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  l6 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma C2 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem I3 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u0 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (g4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u0 J5 J4 g4 g7
 simp only [q2,f9,D5,K9,j9,Bool.false_and]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=by
  rw [Nat.ble_eq];change maxNext.succ - 1 ≤ maxNext;omega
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
 . cases k4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g3 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases k4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g3 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Dl (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   y7 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (j6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (y7 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (u0 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (u0 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [f9,f9,ih,I3 cell m60 guard maxNext,I3 cell m60 guard maxNext]
  simp only [j6,c7,List.any_append]
  cases (g4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Dm (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   C1 cell m60 guard ls pz next ws rem pre preCut =
    (i0 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (C1 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (y7 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [f9,ih,Dl cell m60 guard maxNext]
  simp only [i0,c7,List.any_append]
  cases (j6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem K6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g4 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u6 N4 N3 g4 g7
 simp only [q2,f9,D5,h7,J6,L3,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases k4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g3 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C2,hd,Bool.and_assoc]
 . cases k4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g3 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C2,hd,Bool.and_assoc]
theorem Gq (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   z6 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (j6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (z6 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (u6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (u6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [f9,f9,ih,K6,K6]
  simp only [j6,c7,List.any_append]
  cases (g4 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g4 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gr (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   C9 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (i0 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (C9 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (z6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [f9,ih,Gq]
  simp only [i0,c7,List.any_append]
  cases (j6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Pu (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut:ℕ) (pre post:List E) :
  A8 cell m60 guard maxNext sz ls pz next ws a preCut pre post =
   (r5 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold A8 P5 P4 r5
 simp only [q2,f9,D5,h7,J6,L3,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases r9 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,C2,hd,Bool.and_assoc]
theorem Pt (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   F4 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (l6 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (F4 cell m60 guard maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut a.s1)) true
   (A8 cell m60 guard maxNext sz ls pz next ws a preCut pre post)=_
  rw [f9,ih,Pu]
  simp only [l6,c7,List.any_append]
  cases (r5 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem M1 (cell target m60 guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J) :
  w8 cell target m60 guard nk next st0.ls st0.pz st0.ws =
   (g1 target st0.ws||(g2 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws)):=by
 unfold w8 g2
 simp only [q2,h7,f9,Gr,Pt,K9]
 congr 1
 cases hsz:Nat.beq (x1 st0.ws) (Nat.succ (Nat.succ nk))
 . simp [List.any_append]
 . simp only [↓reduceIte]
   cases Nat.beq (a8 false st0.ws) m60
   . simp
   . simp only [↓reduceIte]
     rw [Nat.beq_eq.mp hsz]
     exact Dm cell m60 guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] 0
theorem t8 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g1 target s.ws)=true)
  (h2:(L.flatMap (g2 cell m60 guard (k+2))).all
   (fun s=>!T cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!T cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 change !w8 cell target m60 guard (k+2) (T cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
 rw [M1]
 have hng:g1 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(g2 cell m60 guard (k+2) s).any (fun c=>T cell target ngoal m60 guard (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (g2 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def X (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def Z (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (X l)) guard) guard &&
 Nat.beq (a8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then u2 m60 l else true)
end FastEval
section Soundness
def w6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l ≤ 1/\(a7 x l=1->P l)
structure c1 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=e8 pairs w.tt
 hhi:w.hi=f1 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:w6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma k7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) :
  w6 w.c lanes.length (fun l=>c5 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w4]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=D0 ha1 hb1
 refine ⟨h1,fun he=>(i6 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma t6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i8,i7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i8,i7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c1 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i8,i7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma No {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c1 M pairs lanes a) (hb:c1 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c1 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Mx]
 . rw [ha.hhi,hb.hhi,Ml]
 . refine ⟨q8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w4]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h6]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨v8 ha.hb.1,fun l hl=>?_⟩
   rw [m2]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Se {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c1 M pairs lanes a) (hb:c1 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c1 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Od]
 . rw [ha.hhi,hb.hhi,Ny]
 . refine ⟨v8 ha.ha.1,fun l hl=>?_⟩
   rw [m2]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w4]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h9]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m3 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m3 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Np {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c1 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c1 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,My (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Mm (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i8,i7]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w3 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w3 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Cl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c1 M pairs lanes a) (hb:c1 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l ≤ a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m2,w4]
 . exact Cz h1 h2 h3 h4
 . exact Dg h1 h2 h3 h4
lemma Mg (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Nd (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d2,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma w5 (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma La (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma q7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (h:e1 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [C0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Cj (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Mg M pairs[r].1 pairs[r].2) (Nd M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w1 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w1 (hwf w hw)] at hwr;simp [hr] at hwr
lemma t7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (h:e1 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=m1 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [C0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=B6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (w5 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [t6 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [t6 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Ce {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),e1 (b2 M) (d2 M) target zs s->s.card=zs.length ->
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
  have htcard:=m1 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases hreuse:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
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
      obtain ⟨w,hw,hd⟩:=B6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (w5 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases w5 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases w5 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases La M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=B6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (w5 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c1 M pairs lanes w)
  (R S:Finset ℕ) (b9 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->b9.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b9 sA) (a8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d4,d4]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,C0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w1 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w1 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c7 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c7 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w1 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Cg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c1 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b9 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->b9.testBit r=false/\sA.testBit r=false) ->
   t9 (2^pairs.length - 1) ws b9 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b9 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d4];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S b9 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c1 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (y0 (Nat.land w.hi w.s1) (fun wA=>y0 (a8 true rest) (fun suf =>
   fun b9 sA=>Bool.rec (c9 (Nat.lor b9 w.s0) (fun r1=>c9 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (d6
     (Bool.rec false (t9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t9 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t9 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b9))))
    true (Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1))))) b9 sA=true
  simp only [Ui,q2,f9]
  by_cases hdone:Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor b9 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d4,Nat.testBit_lor,t6 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->b9.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d4,Nat.testBit_lor,e3,y5 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b9 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d4,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d4,Nat.testBit_lor,t6 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b9.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d4,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d4,Nat.testBit_lor,e3,y5 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b9 w.s0) b9=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b9 w.s0=b9:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b9.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d4,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d4,Nat.testBit_lor,t6 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d4,Nat.testBit_lor,e3,y5 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y9 rest hwf_r (R.erase w.tt) (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b9 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d4,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d4,Nat.testBit_lor,t6 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d4,Nat.testBit_lor,e3,y5 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y9 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h7,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y9 rest hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y9 rest hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma B5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (h:e1 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  u2 (2^pairs.length - 1) ws=true:=by
 unfold u2;rw [f9]
 by_cases h0:Nat.beq (a8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=m1 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=t7 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Ce hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Cg ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma H1 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e1 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 1) :
  k3 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=y4 hnd h
  simp [k3,h7,ha]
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
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k3,h7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k3,h7,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k3,h7,Bool.or_eq_true,Nat.beq_eq,d4];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=y4 hnd hs'
    simp only [d2,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k3,h7,hx,hae]
lemma De {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e1 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  r7 M target (M^^^target) ws=true:=by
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
 by_cases h1:zs.length ≤ 1
 . have hr1:=H1 hnd h h1
   cases ws with
   | nil=>simp [k3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [r7,k3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k3,h7,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [r7,q2,h7,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k3] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=m1 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e2,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [r7,h7,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [r7,q2,h7,Bool.or_eq_true,Nat.beq_eq,e3,d4,t0]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [r7,q2,h7,Bool.or_eq_true,Nat.beq_eq,e3,d4]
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
       have hrcard:rest1.card ≤ 1:=by
        rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
        . have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
        . have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def d1 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Cs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d1 ws l ≤ ((ws.map E.tt).toFinset.filter (fun t=>c5 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d1]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c1 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(k7 hwf_w).2 l hl
  simp only [d1,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c5 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c5 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d1 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j1 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l ≤ 62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e7 (b2 M_l) (d2 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d8 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d1 ws l=32+u+k
lemma w2 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b2 p.1) (d2 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (hinv:j1 avM_fn lanes k pz ws)
  (htr:e1 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&e9 lanes.length=e9 lanes.length:=by
 rw [t5 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d8 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=G4 hsub_l ht0_l ht1_l zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=H8 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (C5 hb_all (by omega))
 have hfc:=Cs hnd hwf hl
 omega
lemma Cp {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   (c ∈ g4 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor accCut (a8 d l1)) (g7 pre (l1.reverse++acc) post) post false \/
    c ∈ g4 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor accCut (a8 d l1)) (g7 pre (l1.reverse++acc) post) post true) ->
   c ∈ j6 cell m60 guard d maxNext sz ls pz ws a (c7 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,j6,List.mem_append,List.reverse_nil,r3,d4,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,j6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c7 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,j7,d4,Nat.or_assoc] using hc
lemma Cq {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:J),
   (c ∈ g4 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (g7 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ g4 cell m60 guard d maxNext sz ls pz ws a b (c7 d a) (c7 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (g7 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i0 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i0,List.mem_append,List.reverse_nil,r3,d4,Nat.or_zero] at hc ⊢
  left;exact Cp l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c7 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,j7,d4,Nat.or_assoc] using hc
lemma Du {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   c ∈ r5 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (a8 d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ l6 cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,l6,List.mem_append,List.reverse_nil,r3,d4,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,l6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c7 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,j7,d4,Nat.or_assoc] using hc
lemma H9 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d1 l1 l=d1 l2 l :=
 (hp.map _).sum_eq
lemma Ch {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c1 M pairs lanes a) (hwf_b:c1 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j1 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a7 pz l)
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
  j1 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l ≤ 62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=k7 hwf_a
 have hbc_bl:=k7 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=v8 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q8 (q8 hwf_a.ha.1 hwf_b.ha.1) (v8 hwf_a.hb.1)
  . exact q8 (v8 hwf_a.ha.1) (q8 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m2,w4]
  . exact Dt h1 h2 h3 h4
  . exact Dv h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [m2]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (C6 h1 h2).1
 have hadd:=G6 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g8 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Cl hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a7 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ a7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a7 ((pz+(a.c&&&b.c)) - nw.c) l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:a7 (a.c&&&b.c) l ≤ a7 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e7 (b2 M_l) (d2 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d8 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d1 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d1 ws l=a7 a.c l+a7 b.c l+d1 r l:=by
   rw [H9 hperm l];simp only [d1,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d1 (nw::r) l=a7 nw.c l+d1 r l:=by
   simp only [d1,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases G9 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,G8 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m2,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,H2 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m2,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:d8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i6 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h0];left;simp
         . rw [h9,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h9,h1,Nat.or_comm,m3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i6 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h0];left;simp
         . rw [h9,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h9,h1,m3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Ds hca1 hcb1).2 hone
      rw [m2] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d1 (nw::b::r) l=a7 b.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d1 (nw::a::r) l=a7 a.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g8 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d1 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Cn {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c1 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d2 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j1 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j1 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l ≤ 62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=k7 hwf_a
 have hsub0:=g8 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e7 (b2 M_l) (d2 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d8 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d1 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d1 ws l=a7 a.c l+d1 r l:=by
   rw [H9 hperm l];simp only [d1,List.map_cons,List.sum_cons]
  have hsum_nwr:d1 (nw::r) l=a7 a.c l+d1 r l:=by
   simp only [d1,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases H0 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,G8 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,H3 hr_av ha' hz',?_,by omega⟩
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
    have hz_in:d8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w3 (hL_sub _ hmem)]
     rcases (i6 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=g8 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d1 (nw::a::r) l=a7 a.c l+d1 (nw::r) l:=by
    simp only [d1,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Kq {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b2 p.1) (d2 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c1 M pairs lanes w)
  (hinv:j1 avM_fn lanes (k+3) pz ws)
  (hpor:i4 (b2 M) (d2 M) target ls zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g2 M (2^pairs.length - 1) (e9 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c1 M pairs lanes w) /\
    j1 avM_fn lanes (k+2) c.pz c.ws /\
    i4 (b2 M) (d2 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=q6 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=y4 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=q6 htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=m1 htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32 ≤ a7 pz l :=
   (t5 lanes.length pz hinv.1).mp (w2 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=e9 lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c1 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ j9 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold j9;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=B5 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=t7 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
      z ∈ b2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c1 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c1 M pairs lanes w) /\
        j1 avM_fn lanes (k+2) c.pz c.ws /\
        i4 (b2 M) (d2 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:c1 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c1 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c1 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g3 M z ws=true :=
      H7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:k4 ls a.tt b.tt z=true:=Nb ls a.tt b.tt z hpor_ab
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
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:c1 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact No hwf_a hwf_b
      . subst hz_eq;exact Se hwf_a hwf_b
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
     have hli:=Ch (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c1 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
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
        have hlen_c:(nw::r).length ≤ k+3:=by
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
        have hlen_c:(nw::b::r).length ≤ k+3:=by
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
        have hlen_c:(nw::a::r).length ≤ k+3:=by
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
        have hlen_c:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':j1 avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w2 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t5 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t5 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a7 cpz l ≤ a7 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=k7 hwf_a;have hbc_bl:=k7 hwf_b
       have h31:∀ j < lanes.length,31 ≤ a7 pz0 j:=by
        intro j hj
        have hq:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(k7 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(g8 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(g8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=g8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=g8 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:a8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)=a8 d r:=by
      simp [r,I9,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ g4 M m60 gd d (k+3) ws.length ls pz ws a b (c7 d a) (c7 d b)
       (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) r post isOr:=by
      unfold g4
      have hpor':k4 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e3,d4,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,e3,d4,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':g3 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e3,d4,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)) (if d then zs1 else zs0) =
        c7 d nw|||a8 d r:=by
       rw [hbase_cut,d4,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:E)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c7 d nw|||a8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e3,d4,t0] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c7 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,j7] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c7 d nw|||a8 d r) (c7 d b)) m60=true:=by
         rw [Nat.beq_eq,d4,← hcut,j7,j7]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c7 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (c7 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c7 d nw|||a8 d r) (c7 d a)) m60=true:=by
         rw [Nat.beq_eq,d4,← hcut,j7,j7]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c7 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (c7 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Cq l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g7 (l0.reverse++[]) l1.reverse post=r:=by simp [g7,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold g2;simp only [N6]
    split_ifs with htight hcut0
    . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c1 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a8 false cws=m60:=by
       intro cws hnc hwfc hfc
       have hwr:ws.length ≤ rest.card+2:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
        have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
        have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
       have hclen:cws.length=k+3:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
       exact t7 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
      have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=L5 hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (K7 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
    . exfalso
      have h0:=t7 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      simp [h0] at hcut0
    . have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=L5 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>q7 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (K7 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>q7 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length ≤ k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:g3 M z ws=true :=
     H7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:r9 ls a.tt z=true:=Lm ls a.tt z (by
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
    have hwf_a:c1 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c1 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:c1 M pairs lanes nw:=by
     subst hzeq
     exact Np (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Cn (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,c1 M pairs lanes w:=by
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
    have hlen_c:cws.length ≤ k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=w2 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [t5 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(t5 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=k7 hwf_a
       have hsa:=g8 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:a8 true cws=m60:=q7 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)=a8 true r:=by
     simp [r,I9]
    have hun:⟨z,cpz,cws⟩ ∈ r5 M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (a8 true l0)) r post:=by
     unfold r5
     have hpor':r9 ls a.tt (Nat.xor M a.tt)=true:=by simpa [t0,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':g3 M (Nat.xor M a.tt) ws=true:=by simpa [t0,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)) a.s1=c7 true nw|||a8 true r:=by
      rw [hbase_cut,d4,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c7 true nw|||a8 true r) m60=true:=by simpa [Nat.beq_eq,j7] using hcut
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
    have hmem_un:⟨z,cpz,cws⟩ ∈ l6 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ l6 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Du l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g2;simp only [N6]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Dr {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b2 p.1) (d2 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c1 M pairs lanes w) ->
   j1 avM_fn lanes k pz ws ->
   i4 (b2 M) (d2 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length ≤ k ->
   T M target (M^^^target) (2^pairs.length - 1) (e9 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=y4 hnd hpor
  simp [T,J8,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   exact H1 hnd (q6 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    exact De hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (q6 hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    change w8 M target (2^pairs.length - 1) (e9 lanes.length) (k+2)
     (T M target (M^^^target) (2^pairs.length - 1) (e9 lanes.length) (k+2)) ls pz ws=true
    have hst:=M1 M target (2^pairs.length - 1) (e9 lanes.length) (k+2)
     (T M target (M^^^target) (2^pairs.length - 1) (e9 lanes.length) (k+2)) ⟨ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [J8,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Kq hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def i1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i1 tt rest
def i2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i2 tt rest
lemma Cu (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w6 (i1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i1
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g9]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i1 tt rest)/64 =
       i1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Cv (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w6 (i2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i2],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i2
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i2 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g9]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i2 tt rest)/64 =
       i2 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma K0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c1 M pairs lanes w) (hlen:ws.length ≤ 63) :
  X ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (X ws) l=d1 ws l/\d1 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [X,d1,y8],by simp [d1]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c1 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=k7 hwf_w
  have hadd:=G6 lanes.length w.c (X rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+X rest) l=a7 w.c l+d1 rest l /\
   a7 w.c l+d1 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def d3:ℕ:=36
def d0:ℕ:=68719476735
def d9:ℕ:=7524235174
lemma Ld:d0=2^d3 - 1:=by decide +kernel
lemma m5 (r:ℕ):d0.testBit r=decide (r < d3):=by
 rw [Ld,Nat.testBit_two_pow_sub_one]
def L7:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Ua (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l5:List (List Bool):=L7.map Ua
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def F5 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def z5 (M k:ℕ):Prop:=¬ e4 (b2 M) (d2 M) (d9&&&M) k (F5 M)
def u7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (e8 pairs w.tt)&&Nat.beq w.hi (f1 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i1 w.tt lanes)&&Nat.beq w.b (i2 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v3 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=e8 pairs w
 let hi:=f1 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i1 w lanes
 let b:=i2 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i9 xs acc else i9 xs (x::acc)
lemma J7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u7 M pairs lanes w=true):c1 M pairs lanes w:=by
 unfold u7 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e3,d4,t0] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Cu w.tt lanes
 . rw [hb];exact Cv w.tt lanes
def f7 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c3 (E:List (List Bool)) (i:ℕ):ℕ:=m0 (E.map fun w=>w.getD i false)
theorem Dx (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j3 (E:List (List Bool)) (i r:ℕ) :
  (c3 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c3,C4,Dx]
theorem C8 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem C7 {E:List (List Bool)} {r:ℕ} (h:E.length ≤ r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Dz {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f7 w g).getD i false=w.getD i false:=by
 simp only [f7,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Dy {w:List Bool} {g:Gate} :
  (f7 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f7,List.getD_eq_getElem?_getD]
theorem J1 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f7 w g)).getD r []=if r < E.length then f7 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem D3 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c3 (E.map (fun w=>f7 w g)) i=c3 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j3,j3,J1]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Dz (by rw [hl _ (C8 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [C7 (Nat.le_of_not_lt h)]
theorem Kh {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L ≤ i):c3 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j3,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (C8 h)];exact hi)
 . rw [C7 (Nat.le_of_not_lt h)];rfl
theorem Mf {E:List (List Bool)} (hN:E.length=d3) (i r:ℕ) (hr:d3 ≤ r) :
  (c3 E i).testBit r=false:=by
 rw [j3,C7 (by omega)];rfl
lemma K8 {x:ℕ} (hx:∀ r,d3 ≤ r->x.testBit r=false):x&&&d0=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m5]
 by_cases h:r < d3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma M0 {x:ℕ} (hx:∀ r,d3 ≤ r->x.testBit r=false):x|||d0=d0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m5]
 by_cases h:r < d3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def D4 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem l3 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d3 ≤ r->z.testBit r=false)) :
  c3 (E.map (fun w=>f7 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j3,J1]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Dy (w:=E.getD r []) (g:=g)
   rw [hl _ (C8 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Kl {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d3) (av:Finset ℕ) (hinv:∀ i,d8 d0 av (c3 E i))
  (g:Gate) (hg:D4 g) :
  ∃ z,(d8 d0 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b2 d0 a b) \/
    (∃ a ∈ av,z ∈ d2 d0 a)) /\
   c3 (E.map (fun w=>f7 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Mf hN
 have hmk:∀ r,d3 ≤ r->d0.testBit r=false:=fun r hr=>by rw [m5];simp;omega
 have hmk':∀ r,r < d3->d0.testBit r=true:=fun r hr=>by rw [m5];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i,Or.inl (hinv i),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],hi i r⟩
  . refine ⟨c3 E i,Or.inl (hinv i),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],hi i r⟩
  . refine ⟨d0^^^c3 E i,?_,l3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^c3 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i&&&c3 E j,?_,l3 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i&&&c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i&&&c3 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,K8 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,K8 (hi i)];exact hinv i
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c3 E i|||c3 E j,?_,l3 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i|||c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i|||c3 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,M0 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,M0 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d0^^^c3 E i,?_,l3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^c3 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def w7 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f7 w g)) E
theorem Kp (gs:List Gate) :
  ∀ E,w7 gs E=E.map (fun w=>gs.foldl f7 w):=by
 induction gs with
 | nil=>intro E;simp [w7]
 | cons g gs ih=>intro E;show w7 gs (E.map (fun w=>f7 w g))=_;rw [ih,List.map_map];rfl
theorem Ln (gs:List Gate) (hg:∀ g ∈ gs,D4 g)
  (ht0:d9≠0) (ht1:d9≠d0) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=d3 ->
   (∀ i,d8 d0 av (c3 E i))->∀ o,c3 (w7 gs E) o=d9 ->
   e4 (b2 d0) (d2 d0) d9 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Kl hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f7 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f7,hl w0 hw0]
  have hN':(E.map (fun w=>f7 w g)).length=d3:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,d8 d0 av (c3 (E.map (fun w=>f7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [D3 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,d8 d0 (insert z av) (c3 (E.map (fun w=>f7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D3 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,d8 d0 (insert z av) (c3 (E.map (fun w=>f7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D3 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Td:l5.length=d3:=by decide +kernel
lemma N5:∀ w ∈ l5,w.length=12:=by decide +kernel
lemma B7:d9≠0/\d9≠d0/\d9&&&d0=d9:=by decide +kernel
lemma Mk:(List.range 12).all (fun i =>
  let x:=c3 l5 i
  Nat.beq x 0||Nat.beq x d0||(F.map (fun u=>Nat.land u d0)).contains x)=true:=by decide +kernel
lemma Mj:m0 (L7.map (fun p=>(7524235174:ℕ).testBit (6*p.1.val+p.2.val)))=d9:=by decide +kernel
def m4 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Df (i j w k:Nat) :
  (m4 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m4]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m4,if_pos h] using h
   . simp only [m4,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m4,if_pos h] using h.symm
   . simp only [m4,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m4
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e6:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m4 i j (e6 xs w)
def B9:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (B9 xs)
theorem v9 (xs:List (Nat×Nat)) (w k:Nat) :
  (e6 xs w).testBit k=w.testBit (B9 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Df i j _ k).trans (ih _)
theorem Dc (xs:List (Nat×Nat)):Function.Injective (e6 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(B9 xs).surjective k
 simpa only [v9] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Db (xs:List (Nat×Nat)) (a b:Nat) :
  e6 xs (a&&&b)=e6 xs a&&&e6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v9,Nat.testBit_land]
theorem Di (xs:List (Nat×Nat)) (a b:Nat) :
  e6 xs (a|||b)=e6 xs a|||e6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v9,Nat.testBit_lor]
theorem Dd (xs:List (Nat×Nat)) (a b:Nat) :
  e6 xs (a^^^b)=e6 xs a^^^e6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v9,Nat.testBit_xor]
theorem Cw (xs:List (Nat×Nat)):e6 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v9]
theorem Cr (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  e4 (b2 m) (d2 m) g k s ->
  e4 (b2 (e6 xs m)) (d2 (e6 xs m))
   (e6 xs g) k (s.image (e6 xs)):=by
 let f:=e6 xs
 have fi:Function.Injective f:=Dc xs
 have z0:f 0=0:=Cw xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Db xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Di xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Dd xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def d7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e4 (b2 M) (d2 M) (d9&&&M) k (d7 M A)
def u4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u4 xs (am/2) else u4 xs (am/2)
def B (am:ℕ):List ℕ:=u4 F am
theorem a1 {M k:ℕ} (h:H M F k):z5 M k:=h
theorem Ky {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):d7 M A ⊆ d7 M A':=by
 intro x hx
 simp only [d7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem G5 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (y6 hb (Ky h))
theorem b7 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 G5 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem I7 (L:List ℕ):∀ (am a:ℕ),a ∈ u4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u4] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u4] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem a2 (am:ℕ) {M k:ℕ} (h:z5 M k):H M (B am) k :=
 G5 (fun a ha=>I7 F am a ha) h
def O (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ d7 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i4 (b2 M) (d2 M) (d9&&&M) 0 zs S
theorem y2 {M K:ℕ} {A:List ℕ} (h:O M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Dq hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem g6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:O M A' K req) (h2:O M A K (w::req)):O M A K req:=by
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
   simp only [d7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def d5 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def Y (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=k0 M target (List.range d3)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i9 raw []).map (v3 pairs lanes)
def k8 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=k0 M target (List.range d3)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land d9 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e9 lanes.length) &&
 Nat.beq binit (j4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d9 p.1) 0&&!Nat.beq (Nat.land d9 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u7 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem H5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k8 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d5 M req l&&Z m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (X l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  O M A K req:=by
 unfold k8 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,t0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k0 M target (List.range d3)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=I1 M target (List.range d3)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b2 p.1) (d2 p.1) (target&&&p.1) (p.2 - 1) (d7 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d9&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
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
 have hwf_l:∀ w ∈ l,c1 M pairs lanes w:=fun w hw =>
  J7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [d7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i4 (b2 M) (d2 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=q6 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=m1 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G7 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=K0 hwf_l (by omega)
 have hsub_bi:=g8 lanes.length (j4 K lanes) (X l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j1 (fun M'=>d7 M' A) lanes K (binit - X l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,d7 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - X l)&&&guard=guard:=by
  rw [hguard]
  exact w2 (avM_fn:=fun M'=>d7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q7 hpairs hwf_l htr'
    rw [hl,r3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d3,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d3
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m5] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d3,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d3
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
         rw [Nat.testBit_land,m5] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,k0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:Z m60 guard binit K l=true:=by
  unfold Z
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q7 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact t7 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B5 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&Z m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Dr (avM_fn:=fun M'=>d7 M' A) ht0 ht1 hpairs hL_props K 0
  (binit - X l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (X l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !T M target ngoal m60 guard K 0 (binit - X l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Kr (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e6 xs M=M')
  (hT:e6 xs (d9&&&M)=d9&&&M')
  (hA:(d7 M A).image (e6 xs)=d7 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Cr xs M (d9&&&M) k (d7 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=k0 M target (List.range d3)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land d9 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e9 lanes.length) &&
 Nat.beq binit (j4 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d9 p.1) 0&&!Nat.beq (Nat.land d9 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Dn (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  k8 M target ngoal m60 guard binit K lanes inpw A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u7 M (k0 M target (List.range d3)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem I5:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i9,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Do:∀ (xs acc:List ℕ),acc.Nodup->(i9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i9,if_pos hc];exact ih acc h
  . rw [i9,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Tm (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v3 pairs lanes w).tt=w:=rfl
theorem Km (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v3 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Tm]
theorem J9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (Y M target lanes A).map E.tt =
   i9 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Km _ _ _
theorem Ki {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u7 M pairs lanes (v3 pairs lanes y)=true:=by
 have e:u7 M pairs lanes (v3 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (e8 pairs y) (e8 pairs y)&&Nat.beq (f1 pairs y) (f1 pairs y) &&
   Nat.beq (Nat.xor (e8 pairs y) (f1 pairs y)) (Nat.xor (e8 pairs y) (f1 pairs y)) &&
   Nat.beq (Nat.land (e8 pairs y) (Nat.xor (e8 pairs y) (f1 pairs y)))
    (Nat.land (e8 pairs y) (Nat.xor (e8 pairs y) (f1 pairs y))) &&
   Nat.beq (i1 y lanes) (i1 y lanes)&&Nat.beq (i2 y lanes) (i2 y lanes) &&
   Nat.beq (Nat.lor (i1 y lanes) (i2 y lanes))
    (Nat.lor (i1 y lanes) (i2 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem J2 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ Y M target lanes A) :
  ∃ x ∈ A,w=v3 (k0 M target (List.range d3)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [Y,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(I5 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem B8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  k8 M target ngoal m60 guard binit K lanes (Y M target lanes A) A=true:=by
 rw [Dn,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [J9];exact Do _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=J2 hw
   exact Ki (by rw [e3,e3,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((Y M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [J9]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (I5 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=J2 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
def k9:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::k9 ws (m/2) else k9 ws (m/2)
theorem q9 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a6 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a6 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Ck {M:ℕ} {req:List ℕ} {I l:List E}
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
theorem g5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M req (Y M target lanes A)).filter
   (fun l=>d5 M req l&&Z m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (X l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  O M A K req:=by
 have hchkA:=B8 (A:=A) hchk
 apply H5 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((Y M target lanes A).map E.tt).Nodup:=by
  unfold k8 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (Y M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d5,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a6 M req (Y M target lanes A):=Ck hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M [] (Y M target lanes A)).filter
   (Z m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (X l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine y2 (g5 (req:=[]) hchk hL ?_)
 simpa [d5] using hRoots
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Kz ha hl
theorem Dw {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k8 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d5 M req l&&Z m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i4 (b2 M) (d2 M) target 0 zs (l.map E.tt).toFinset) :
  O M A K req:=by
 unfold k8 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,t0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k0 M target (List.range d3)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=I1 M target (List.range d3)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b2 p.1) (d2 p.1) (target&&&p.1) (p.2 - 1) (d7 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d9&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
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
 have hwf_l:∀ w ∈ l,c1 M pairs lanes w:=fun w hw =>
  J7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [d7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i4 (b2 M) (d2 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=q6 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=m1 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G7 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=K0 hwf_l (by omega)
 have hsub_bi:=g8 lanes.length (j4 K lanes) (X l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j1 (fun M'=>d7 M' A) lanes K (binit - X l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,d7 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - X l)&&&guard=guard:=by
  rw [hguard]
  exact w2 (avM_fn:=fun M'=>d7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q7 hpairs hwf_l htr'
    rw [hl,r3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d3,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d3
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m5] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d3,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d3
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
         rw [Nat.testBit_land,m5] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,k0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:Z m60 guard binit K l=true:=by
  unfold Z
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact q7 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact t7 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B5 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&Z m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem a4 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a5 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a4 (a4 h)
theorem b3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a5 (a4 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a4 (a5 h)
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a5 (a5 h)
def z8 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e6 xs M) M' &&
 Nat.beq (e6 xs (Nat.land d9 M)) (Nat.land d9 M') &&
 let L1:=(z8 M A).map (e6 xs)
 let y1:=z8 M' A'
 L1.all (fun x=>y1.contains x)&&y1.all (fun x=>L1.contains x)
theorem Cc {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ z8 M A<->x ∈ d7 M A:=by
 simp only [z8,d7,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e3]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem V (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e3,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Kr xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Cc]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cf {l inpw:List E}
  (hsub:l.Sublist inpw) (hnd:(inpw.map E.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map E.tt):l=inpw:=by
 have hle:inpw.length ≤ l.length:=by
  have hcard:(inpw.map E.tt).toFinset.card ≤ (l.map E.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
theorem t4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=Y M target lanes A
       if Z m60 guard binit K inpw then
        !T M target ngoal m60 guard K 0 (Nat.sub binit (X inpw)) inpw
       else true)=true) :
  O M A K A:=by
 have hchkA:=B8 (A:=A) hchk
 apply H5 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((Y M target lanes A).map E.tt).Nodup:=by
  unfold k8 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ Y M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold k8 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d5,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ Y M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=Y M target lanes A:=Cf hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Gt (cell target ngoal m60 guard k:ℕ) (st0:J)
  (h1:!g1 target st0.ws=true)
  (h2:(g2 cell m60 guard (k+2) st0).all
   (fun s=>!T cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  !T cell target ngoal m60 guard (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=t8 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
theorem Cb {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g1 target (Y M target lanes A)=true)
  (h2:(g2 M m60 guard (k+2) ⟨0,Nat.sub binit (X (Y M target lanes A)),Y M target lanes A⟩).all
   (fun s=>!T M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  O M A (k+3) A:=by
 apply t4 hchk hL
 dsimp only
 split_ifs
 . exact Gt M target ngoal m60 guard k _ h1 h2
 . rfl
theorem b8 {M D K k:ℕ} {A:List ℕ} {lanes:List (ℕ×ℕ)}
  (hsub:D&&&M=D)
  (h0:(d9&&&M)&&&D≠0)
  (h1:(d9&&&M)&&&D≠D)
  (hc:K ≤ k+((d7 M A).filter (fun w=>c5 D w=true)).card)
  (hp:(D,k+1) ∈ lanes)
  (hl:∀ p ∈ lanes,H p.1 A (p.2 - 1)):O M A K A:=by
 intro zs S hlen hs hreq hpor
 have heq:S=d7 M A:=Finset.Subset.antisymm hs (by
  intro w hw
  obtain ⟨⟨u,hu,rfl⟩,_⟩:=(show (∃ u ∈ A,u&&&M=w)/\w≠0/\w≠M by
   simpa only [d7,Finset.mem_filter,List.mem_toFinset,List.mem_map] using hw)
  exact hreq u hu)
 subst S
 have hav:∀ w ∈ d7 M A,d8 D (d7 D A) (w&&&D):=by
  intro w hw
  obtain ⟨⟨a,ha,rfl⟩,_⟩:=(show (∃ a ∈ A,a&&&M=w)/\w≠0/\w≠M by
   simpa only [d7,Finset.mem_filter,List.mem_toFinset,List.mem_map] using hw)
  rw [Nat.and_assoc,Nat.and_comm M D,hsub]
  by_cases hz:a&&&D=0
  . exact Or.inl hz
  by_cases ho:a&&&D=D
  . exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
   (List.mem_map.mpr ⟨a,ha,rfl⟩),hz,ho⟩))
 obtain ⟨m,hc',hb⟩:=G4 hsub h0 h1 zs (d7 M A) (d7 D A) (q6 hpor) hav
 rw [Nat.and_assoc,Nat.and_comm M D,hsub] at hb
 have href:H D A k:=by simpa using hl (D,k+1) hp
 exact href (C5 hb (by omega))
theorem Ca {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  {wires:List E} (he:Y M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g1 target wires=true)
  (h2:(g2 M m60 guard (k+2) ⟨0,Nat.sub binit (X wires),wires⟩).all
   (fun s=>!T M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  O M A (k+3) A:=by
 subst wires
 exact Cb hchk hL h1 h2
theorem y3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  {wires:List E} (he:Y M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M req wires).filter
   (fun l=>d5 M req l&&Z m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (X l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  O M A K req:=by
 subst wires
 exact g5 hchk hL hRoots
theorem f3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  {wires:List E} (he:Y M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M [] wires).filter
   (Z m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (X l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 subst wires
 exact a9 hchk hL hRoots
def K1:E:=⟨49,127,811647363,124,811647484,1,0,1⟩
def Kt:E:=⟨3136,16256,3246589452,14720,3246602636,0,0,0⟩
def K2:E:=⟨200704,268419072,4328785936,234602496,4529571856,4096,0,4096⟩
def K3:E:=⟨52613349376,34091302912,25972715616,8321499136,8524410976,64,0,64⟩
def K4:E:=⟨1073745985,34093383680,1352745605,32751124480,32761610885,0,0,0⟩
def K5:E:=⟨34359871520,266338431,19479536712,115343415,19443885111,0,0,0⟩
def Ku:E:=⟨53,65535,0x303030303030303,64764,0x30303030303fcfc,1090781185,0,1090781185⟩
def Kv:E:=⟨3392,4294901760,0xc0c0c0c0c0c0c0c,4092788736,0xc0c0c0cf3f30c0c,68719476800,0,68719476800⟩
def Kw:E:=⟨217088,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,4096,0,4096⟩
def Kx:E:=⟨1073745985,0xff00ff00000000,0x505050505050505,0xfa00fa00000000,0x5fa05fa05050505,262144,0,262144⟩
def Gw:E:=⟨4294983940,0xff00000000ff00ff,0x1010101010101010,0xef00000000ef00ef,0xef10101010ef10ef,0,0,0⟩
def Gx:E:=⟨17179935760,4278190080,0x6262626262626262,2634022912,0x626262629d626262,16781376,0,16781376⟩
def Gy:E:=⟨34359871520,0xff000000ff00,0x8888888888888888,0x770000007700,0x8888778888887788,1073741824,0,1073741824⟩
def Gz:E:=⟨53,65535,0x303030303030303,64764,0x30303030303fcfc,68719476800,0,68719476800⟩
def J3:E:=⟨3392,4294901760,0xc0c0c0c0c0c0c0c,4092788736,0xc0c0c0cf3f30c0c,1073741824,0,1073741824⟩
def Ha:E:=⟨217088,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,262144,0,262144⟩
def Hb:E:=⟨56908316672,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,16781313,0,16781313⟩
def Hc:E:=⟨1073745985,0xff00ff00000000,0x505050505050505,0xfa00fa00000000,0x5fa05fa05050505,64,0,64⟩
def Hd:E:=⟨4294983940,0xff00000000ff00ff,0x1010101010101010,0xef00000000ef00ef,0xef10101010ef10ef,68719742976,0,68719742976⟩
def He:E:=⟨17179935760,4278190080,0x6262626262626262,2634022912,0x626262629d626262,16777216,0,16777216⟩
def Hf:E:=⟨53,65535,0x303030303030303,64764,0x30303030303fcfc,64,0,64⟩
def Hg:E:=⟨217088,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩
def Hh:E:=⟨56908316672,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,68736520193,0,68736520193⟩
def Hi:E:=⟨1073745985,0xff00ff00000000,0x505050505050505,0xfa00fa00000000,0x5fa05fa05050505,68719476736,0,68719476736⟩
def Hj:E:=⟨4294983940,0xff00000000ff00ff,0x1010101010101010,0xef00000000ef00ef,0xef10101010ef10ef,4398046773248,0,4398046773248⟩
def Hk:E:=⟨17179935760,4278190080,0x6262626262626262,2634022912,0x626262629d626262,1073745920,0,1073745920⟩
def Hl:E:=⟨34359871520,0xff000000ff00,0x8888888888888888,0x770000007700,0x8888778888887788,16777216,0,16777216⟩
def Hm:E:=⟨51,4194303,0x300600c0180300600c01803,4188156,0x300600c0180300600ffe7fc,4160,0,4160⟩
def Hn:E:=⟨3264,0xfffffc00000,0xc0180300600c0180300600c,0xfe7fcc00000,0xc0180300600cfe7fcc0600c,16777216,0,16777216⟩
def Ho:E:=⟨208896,0x1ffffffff00000000000,0x100200400801002004008010,0x1fbff7fef00000000000,0x10021fbff7fef02004008010,68736516096,0,68736516096⟩
def Hp:E:=⟨54760833024,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,4399120252929,0,4399120252929⟩
def Hq:E:=⟨1090523201,0xffe000007ff00000000000,0x2504a0941282504a09412825,0xfb4000007da00000000000,0x25fb409412fda04a09412825,68719480832,0,68719480832⟩
def Hr:E:=⟨2181046402,0x7ff000003ff800001ffc007ff,0x400801002004008010020040,0x7bf000003df800001efc007bf,0x7bf080103df840081efc207bf,4398046511104,0,4398046511104⟩
def Hs:E:=⟨17448371216,0xffe00000000,0x292524a4949292524a4949292,0xada00000000,0x292524a4949292adaa4949292,17039360,0,17039360⟩
def Ht:E:=⟨34896742432,0x1ffc00000000003ff800,0x508a1142284508a1142284508,0xbdc000000000017b800,0x508a10bde84508a114217bd08,1073741824,0,1073741824⟩
def Hu:E:=⟨53,16777215,0x3003003003003003003003,16764924,0x3003003003003003ffcffc,0x40040001040000,0,0x40040001040000⟩
def Hv:E:=⟨3392,0xffffff000000,0xc00c00c00c00c00c00c00c,0xff3ff3000000,0xc00c00c00cff3ff300c00c,4096,0,4096⟩
def Hw:E:=⟨217088,0xffffff000000000000,0x30030030030030030030030,0xfcffcf000000000000,0x30030fcffcf030030030030,64,0,64⟩
def Hx:E:=⟨889192448,0,0x3c03c03c03c03c03c03c03c0,0,0x3c03c03c03c03c03c03c03c0,0x41040000000001,0,0x41040000000001⟩
def Hy:E:=⟨56908316672,0xffffff000000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff000000000000000000,0x3ff3ffc00c00c00c00c00c00,281544769929216,0,281544769929216⟩
def Hz:E:=⟨1090523201,0xfff000fff000000000000,0x45045045045045045045045,0xfba000fba000000000000,0x45fba045fba045045045045,4466765987840,0,4466765987840⟩
def Ia:E:=⟨4362092804,0xfff000000000000fff000fff,0x90090090090090090090090,0xf6f000000000000f6f000f6f,0xf6f090090090090f6f090f6f,0x40000000000000,0,0x40000000000000⟩
def Ib:E:=⟨17448371216,0xfff000000000,0x522522522522522522522522,0xadd000000000,0x522522522522add522522522,1074008064,0,1074008064⟩
def Ic:E:=⟨34896742432,0xfff000000000fff000,0xa08a08a08a08a08a08a08a08,0x5f70000000005f7000,0xa08a085f7a08a08a085f7a08,281474993487872,0,281474993487872⟩
def Id:E:=⟨55,8589934591,0x300600c0180300600c01803,8577345532,0x300600c01803007ff3fe7fc,0x40000000000000,0,0x40000000000000⟩
def Ie:E:=⟨3520,0x3fffffffe00000000,0xc0180300600c0180300600c,0x3f9ff3fe600000000,0xc018033f9ff3fe60300600c,68719476736,0,68719476736⟩
def If:E:=⟨225280,0x7fffffffc0000000000000000,0x300600c0180300600c018030,0x7cff9ff3c0000000000000000,0x7cff9ff3c180300600c018030,1073741824,0,1073741824⟩
def Ig:E:=⟨922746880,0,0x7c0f81f03e07c0f81f03e07c0,0,0x7c0f81f03e07c0f81f03e07c0,16777216,0,16777216⟩
def Ih:E:=⟨16781377,0x1ffc0000000000000000,0x4508a1142284508a11422845,0x1ee80000000000000000,0x4508bee82284508a11422845,0x41000040000040,0,0x41000040000040⟩
def Ii:E:=⟨33562754,0xffe00000000ffe000007ff,0x801002004008010020040080,0xefe00000000efe0000077f,0x80efe20040080efe2004077f,285873023221760,0,285873023221760⟩
def Ij:E:=⟨67125508,0x7ff000003ff800,0x1102204408811022044088110,0x6ef00000377800,0x110220440886ef22044377910,1073745920,0,1073745920⟩
def Ik:E:=⟨268502032,0x3ff80000000000000,0x2224448891122244488911222,0x2ee80000000000000,0x22244488aeea2244488911222,0x40041000000001,0,0x40041000000001⟩
def Il:E:=⟨537004064,0x7ff00000000000001ffc00000,0x4088110220440881102204408,0x3f700000000000000fdc00000,0x3f781102204408810fde04408,68719738880,0,68719738880⟩
def Im:E:=⟨23,1048575,0xc0300c0300c0300c0300c03,1045500,0xc0300c0300c0300c03ff3fc,1073741825,0,1073741825⟩
def In:E:=⟨1472,0x3fffffff00000,0x100401004010040100401004,0x3fbfeffb00000,0x100401004013fbfeffb01004,262144,0,262144⟩
def Io:E:=⟨94208,0x3ffffc000000000000,0x601806018060180601806018,0x3e7f9c000000000000,0x6018063e7f9c180601806018,16781312,0,16781312⟩
def Ip:E:=⟨24696061952,0xfffffffc00000000000000000,0x8020080200802008020080200,0x7fdff7fc00000000000000000,0x7fdff7fe00802008020080200,1074004032,0,1074004032⟩
def Iq:E:=⟨1090523201,0xffc00ffc000000000000,0x942509425094250942509425,0xf6800f68000000000000,0x9425f6825f68250942509425,0,0,0⟩
def Ir:E:=⟨2181046402,0x3ff003ff00000003ff003ff,0x1004010040100401004010040,0x3bf003bf00000003bf003bf,0x103bf103bf10040103bf103bf,4096,0,4096⟩
def Is:E:=⟨4362092804,0xffc000000000000ffc00ffc00,0x2208822088220882208822088,0xddc000000000000ddc00ddc00,0xddc882208822088ddc88ddc88,16777216,0,16777216⟩
def It:E:=⟨17448371216,0x3ff0000000000,0xc4b12c4b12c4b12c4b12c4b12,0xed0000000000,0xc4b12c4b12c48edc4b12c4b12,1074003968,0,1074003968⟩
def Iu:E:=⟨55,549755813887,0x1800c006003001800c006003001800c006003,549554462716,0x1800c006003001800c006003001fff3ff9ffc,0x40040000000000040000,0,0x40040000000000040000⟩
def Iv:E:=⟨3520,0x3fffffffff8000000000,0x6003001800c006003001800c006003001800c,0x3fe7ff3ff98000000000,0x6003001800c0060033fe7ff3ff9803001800c,0x1001000000000000,0,0x1001000000000000⟩
def Iw:E:=⟨225280,0x1fffffffffc0000000000000000000,0x1800c006003001800c006003001800c0060030,0x1fcffe7ff3c0000000000000000000,0x1800c0061fcffe7ff3c06003001800c0060030,0x1001000000040000000000,0,0x1001000000040000000000⟩
def Ix:E:=⟨59055800320,0xfffffffffe00000000000000000000000000000,0xc006003001800c006003001800c006003001800,0x3ff9ffcffe00000000000000000000000000000,0x3ff9ffcfff800c006003001800c006003001800,0x1040000001000000,0,0x1040000001000000⟩
def Iy:E:=⟨1090523201,0x3ffe0000007ffc0000000000000000000,0x22811408a045022811408a045022811408a045,0x3f740000007ee80000000000000000000,0x228117f74045022fee808a045022811408a045,0x1040000001000000000,0,0x1040000001000000000⟩
def Iz:E:=⟨2181046402,0x7ffc000000fff8000000000fff8000001fff,0x40020010008004002001000800400200100080,0x7dfc000000fbf8000000000fbf8000001f7f,0x407dfc100080fbf8200100080fbf8200101f7f,0x1040000001000000001000,0,0x1040000001000000001000⟩
def Ja:E:=⟨4362092804,0xfff80000000000000000001fff0000003ffe000,0x88044022011008804402201100880440220110,0xf7780000000000000000001eef0000003dde000,0xf7784402201100880440221eef0880443dde110,0x1040000040000000040,0,0x1040000040000000040⟩
def Jb:E:=⟨17448371216,0x3ffe0000000000000000,0x5112889444a225112889444a225112889444a22,0x2bba0000000000000000,0x5112889444a22511288abbaa225112889444a22,0x40001001040000000001,0,0x40001001040000000001⟩
def Jc:E:=⟨34896742432,0x1fff00000000000000007ffc000000,0xa045022811408a045022811408a045022811408,0xbf700000000000000002fdc000000,0xa045022810bf7a045022811408a042fde811408,0x1000001040000040000000,0,0x1000001040000040000000⟩
def Jd:E:=⟨29,63,7635497415,56,7635497464,0,0,0⟩
def Je:E:=⟨118784,262080,26178848280,162240,26178910680,0,0,0⟩
def Jf:E:=⟨1064964,16515135,8726282760,14417975,8738603575,64,0,64⟩
def Jg:E:=⟨2129928,1057222656,2181570690,1023660032,3171668098,1,0,1⟩
def Jh:E:=⟨4259856,67645734912,21815706900,46170898432,46511768852,4096,0,4096⟩
def Ji:E:=⟨60,1023,3325135971,924,3325136796,262144,0,262144⟩
def Jj:E:=⟨245760,1047552,13300543884,642048,13300780428,16777216,0,16777216⟩
def Jk:E:=⟨1064964,32505887,4433514628,28311579,4457631899,1,0,1⟩
def Jl:E:=⟨2129928,1040219136,1108378657,1006663680,2081486881,64,0,64⟩
def Jm:E:=⟨4259856,33285996544,11083786570,22548578304,22894946634,4096,0,4096⟩
def Jn:E:=⟨8519712,1016800,17734058512,492000,17734025712,0,0,0⟩
def Jo:E:=⟨51,4194303,0x300600c0180300600c01803,4188156,0x300600c0180300600ffe7fc,262208,0,262208⟩
def Jp:E:=⟨208896,0x1ffffffff00000000000,0x100200400801002004008010,0x1fbff7fef00000000000,0x10021fbff7fef02004008010,1073745920,0,1073745920⟩
def Jq:E:=⟨855638016,0,0x1e03c0780f01e03c0780f01e0,0,0x1e03c0780f01e03c0780f01e0,4466765987905,0,4466765987905⟩
def Jr:E:=⟨54760833024,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,4466782765057,0,4466782765057⟩
def Js:E:=⟨1090523201,0xffe000007ff00000000000,0x2504a0941282504a09412825,0xfb4000007da00000000000,0x25fb409412fda04a09412825,4398046777344,0,4398046777344⟩
def Jt:E:=⟨2181046402,0x7ff000003ff800001ffc007ff,0x400801002004008010020040,0x7bf000003df800001efc007bf,0x7bf080103df840081efc207bf,65,0,65⟩
def Ju:E:=⟨34896742432,0x1ffc00000000003ff800,0x508a1142284508a1142284508,0xbdc000000000017b800,0x508a10bde84508a114217bd08,69809995776,0,69809995776⟩
def Jv:E:=⟨45,16383,0x3060c183060c183,15996,0x3060c183060fe7c,285874096963584,0,285874096963584⟩
def Jw:E:=⟨2880,268419072,0xc183060c183060c,243056640,0xc183060ce7cc60c,0x40000000000041,0,0x40000000000041⟩
def Jx:E:=⟨184320,562949684985856,0x1020408102040810,492026890027008,0x1021bf7ef2040810,4096,0,4096⟩
def Jy:E:=⟨48318382080,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,68736516096,0,68736516096⟩
def Jz:E:=⟨1073745985,0xfe0007f0000000,0x50a142850a14285,0xf40007a0000000,0x5f4142fa0a14285,0x41000000040000,0,0x41000000040000⟩
def Ka:E:=⟨4294983940,0x7f000000001fc07f,0x1020408102040810,0x6f000000001bc06f,0x6f204081021bc86f,4466765991936,0,4466765991936⟩
def Kb:E:=⟨34359871520,558551906926464,0x4891224489122448,0xdc0000001b80,0x4890de4489121bc8,1090519104,0,1090519104⟩
def Kc:E:=⟨13,255,847736400446211,252,847736400446460,1,0,1⟩
def Kd:E:=⟨832,16776960,0x4040404040404,16513792,0x4040404fbfb04,64,0,64⟩
def Ke:E:=⟨53248,0xffff000000,0x8080808080808,0xf7f7000000,0x808f7f7080808,262144,0,262144⟩
def Kf:E:=⟨13958643712,0xffff0000000000,0x80808080808080,0x7f7f0000000000,0x7f7f8080808080,4096,0,4096⟩
def Kg:E:=⟨1090523201,0xff00ff000000,5934154803123477,0xea00ea000000,6168354353386773,0,0,0⟩
def Eo:E:=⟨4362092804,0xff00000000ffff,0x28282828282828,0xd700000000d7d7,0xd728282828d7d7,0,0,0⟩
def Ep:E:=⟨57,63,7635497415,56,7635497464,0,0,0⟩
def Eq:E:=⟨233472,68719214592,34905131040,33814216704,33814349856,262144,0,262144⟩
def Er:E:=⟨4161,16515072,9817068105,14155776,9828864585,262145,0,262145⟩
def Es:E:=⟨66576,258048,39268272420,110592,39268235556,64,0,64⟩
def Et:E:=⟨133152,67645734975,17452565520,50465865775,50738562095,4096,0,4096⟩
def Eu:E:=⟨61,1048575,0x1c0701c0701c0701c0701c07,1041400,0x1c0701c0701c0701c07fe3f8,262208,0,262208⟩
def Ev:E:=⟨249856,0xfffffffc000000000000,0x1806018060180601806018060,0xe7f9fe7c000000000000,0x18060e7f9fe7c601806018060,68736253952,0,68736253952⟩
def Ew:E:=⟨65498251264,0xfffff00000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc7f00000000000000000000,0x1fc7fe0380e0380e0380e0380,69793222657,0,69793222657⟩
def Ex:E:=⟨1073745985,0x3ff00000ffc000000000000,0x240902409024090240902409,0x3f600000fd8000000000000,0x27f602409fd8090240902409,68719742976,0,68719742976⟩
def Ey:E:=⟨4294983940,0xffc000000000000003ff003ff,0x802008020080200802008020,0xf7c000000000000003df003df,0xf7c200802008020083df083df,68736253953,0,68736253953⟩
def Ez:E:=⟨17179935760,0x3ff0000000000,0x5114451144511445114451144,768558627815424,0x5114451144512bb5114451144,1090523200,0,1090523200⟩
def Fa:E:=⟨34359871520,0xffc000000000000ffc00,0x8421084210842108421084210,0x7bc0000000000007bc00,0x842107be1084210842107be10,1073741888,0,1073741888⟩
def Fb:E:=⟨43,4095,3272356035,3900,3272359740,0,0,0⟩
def Fc:E:=⟨46170898432,68702699520,52357696560,16357785600,16370568240,0,0,0⟩
def J0:E:=⟨1073741889,1056964608,5453926725,973078528,6343119173,1,0,1⟩
def Fd:E:=⟨8589935112,16515072,19634136210,11796480,19641214098,0,0,0⟩
def Fe:E:=⟨34359740448,4032,43631413800,1472,43631412712,64,0,64⟩
def Ff:E:=⟨3264,16773120,13089424140,13578240,13099807500,0,0,0⟩
def Fg:E:=⟨54760833024,68702699520,52357696560,16357785600,16370568240,0,0,0⟩
def Fh:E:=⟨17179870224,16515072,19634136210,11796480,19641214098,64,0,64⟩
def Fi:E:=⟨34359740448,4032,43631413800,1472,43631412712,0,0,0⟩
def Fj:E:=⟨55,16777215,0x30303030303030303030303,16579836,0x30303030303030303fcfcfc,1090785280,0,1090785280⟩
def Fk:E:=⟨3520,0xffffff000000,0xc0c0c0c0c0c0c0c0c0c0c0c,0xf3f3f3000000,0xc0c0c0c0c0cf3f3f30c0c0c,0,0,0⟩
def Fl:E:=⟨225280,0xffffff000000000000,0x303030303030303030303030,0xcfcfcf000000000000,0x303030cfcfcf303030303030,1,0,1⟩
def Fm:E:=⟨59055800320,0xffffff000000000000000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f3f000000000000000000,0x3f3f3fc0c0c0c0c0c0c0c0c0,64,0,64⟩
def Fn:E:=⟨1073745985,0xff0000ff000000000000,0x50505050505050505050505,0xfa0000fa000000000000,0x505fa0505fa050505050505,262144,0,262144⟩
def Fo:E:=⟨4294983940,0xff000000000000ff0000ff00,0x101010101010101010101010,0xef000000000000ef0000ef00,0xef101010101010ef1010ef10,68719476737,0,68719476737⟩
def Fp:E:=⟨17179935760,0xff0000000000,0x626262626262626262626262,0x9d0000000000,0x6262626262629d6262626262,16777216,0,16777216⟩
def Fq:E:=⟨34359871520,0xff0000000000ff0000,0x888888888888888888888888,0x770000000000770000,0x888888778888888888778888,1073741824,0,1073741824⟩
def Fr:E:=⟨62,32767,0x6318c6318c63,29596,0x6318c631f39c,0,0,0⟩
def Fs:E:=⟨253952,0x3fff800000000,871664444007192,0xe73800000000,0xe73e318c6318,0,0,0⟩
def Ft:E:=⟨8322,0xf8000f801f,0,0xf8000f801f,0xf8000f801f,1,0,1⟩
def Fu:E:=⟨16644,32506848,290554814669064,24117984,290554830398184,266240,0,266240⟩
def Fv:E:=⟨33288,34085900648448,36319351833633,32986355466240,68206162117665,16777280,0,16777280⟩
def Fw:E:=⟨66576,33285996544,653748333005394,13958643712,653742964296274,17039360,0,17039360⟩
def Fx:E:=⟨133152,0x3e00000007c00,0x842108421084,949978046426112,954517965401220,0,0,0⟩
def Fy:E:=⟨31,4095,0x71c71c71c71c7,3640,0x71c71c71c7e38,0,0,0⟩
def Fz:E:=⟨1984,68719472640,0x8208208208208,59993190400,0x8208df7df7208,0,0,0⟩
def Ga:E:=⟨126976,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0,0,0⟩
def Gb:E:=⟨4161,4329327034368,0x9249249249249,3710851743744,0x9276249249249,0,0,0⟩
def Gc:E:=⟨16644,16519104,4575085335741456,12323776,4575085343869904,1,0,1⟩
def Gd:E:=⟨33288,0x3f00003f000000,571885666967682,0x3d00003d000000,0x3d0820bd082082,64,0,64⟩
def Ge:E:=⟨66576,67645734912,0x24924924924924,28991029248,0x249246e4924924,4096,0,4096⟩
def Gf:E:=⟨17179935760,16256,13527456050,9856,13527459506,0,0,0⟩
def Gg:E:=⟨63,0x3fffffffffffff,0x1c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c0007,0x3fff8fffe3fff8,0x1c00070001c00070001c00070001c00070001c00070001c00070001c00070001ffff8fffe3fff8,1073741888,0,1073741888⟩
def Gh:E:=⟨258048,0x3fffffffffffffffffc0000000000000000000000000000000,0x1800060001800060001800060001800060001800060001800060001800060001800060001800060,0x3ff9fffe7fff9fffe7c0000000000000000000000000000000,0x180006000180006000180006000183ff9fffe7fff9fffe7c0060001800060001800060001800060,4466765987840,0,4466765987840⟩
def Gi:E:=⟨1056964608,0,0x1f8007e001f8007e001f8007e001f8007e001f8007e001f8007e001f8007e001f8007e001f8007e00,0,0x1f8007e001f8007e001f8007e001f8007e001f8007e001f8007e001f8007e001f8007e001f8007e00,1090785345,0,1090785345⟩
def Gj:E:=⟨67645734912,0xfffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000,0xe00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038000,0x1fffc7fff1fffc0000000000000000000000000000000000000000000000000000000000000000000,0x1fffc7fff1ffff8000e00038000e00038000e00038000e00038000e00038000e00038000e00038000,16777217,0,16777217⟩
def Gk:E:=⟨1090785345,0xffffc0000000000000000000000000000000ffffc0000000000000000000000000000000,0xa24028900a24028900a24028900a24028900a24028900a24028900a24028900a24028900a240289,0xff5d80000000000000000000000000000000ff5d80000000000000000000000000000000,0xa240289ff5d8028900a24028900a24028900a240289ff5d8028900a24028900a24028900a240289,16777217,0,16777217⟩
def Gl:E:=⟨2181570690,0x3ffff000000000000000000ffffc000000003ffff000000000000000000ffffc000000003ffff,0x10000400010000400010000400010000400010000400010000400010000400010000400010000400,0x3fbff000000000000000000feffc000000003fbff000000000000000000feffc000000003fbff,0x1003fbff010000400010000400feffc040001003fbff010000400010000400feffc040001003fbff,69810262081,0,69810262081⟩
def Gm:E:=⟨4363141380,0xffffc000000000000000003ffff00000000000000000000000000000003ffff000000000ffffc0000,0x20800820020800820020800820020800820020800820020800820020800820020800820020800820,0xfdf7c000000000000000003f7df00000000000000000000000000000003f7df000000000fdf7c0000,0xfdf7c082002080082002083f7df02080082002080082002080082002083f7df020800820fdf7c0820,4399137292288,0,4399137292288⟩
def Gn:E:=⟨8726282760,0xffffc0000000000000ffffc0000000000000ffffc0000000000000000000000,0x240089002240089002240089002240089002240089002240089002240089002240089002240089002,0xdbff40000000000000dbff40000000000000dbff40000000000000000000000,0x240089002240089002dbff49002240089002dbff49002240089002dbff49002240089002240089002,69793480704,0,69793480704⟩
def Go:E:=⟨17452565520,0x3ffff00000000000000000000000000000003ffff000000000000000000000000000,0x481112044481112044481112044481112044481112044481112044481112044481112044481112044,0x2dfbb00000000000000000000000000000002dfbb000000000000000000000000000,0x48111204448112dfbb48111204448111204448111204448112dfbb481112044481112044481112044,4398046515200,0,4398046515200⟩
def Gp:E:=⟨34905131040,0x3ffff00000000000000000000000000000003ffff000000000,0x904424110904424110904424110904424110904424110904424110904424110904424110904424110,0x1beef00000000000000000000000000000001beef000000000,0x90442411090442411090442411090441beef90442411090442411090442411090441beef904424110,64,0,64⟩
abbrev Bw:List (ℕ×ℕ):=[]
abbrev qZ:List E:=Y 52613352561 1073742880 Bw (B 3070)
abbrev rJ (k:ℕ) (s:J):Bool:=!T 52613352561 1073742880 51539609681 0x3ffff 0 k s.ls s.pz s.ws
abbrev b9:List J:=((a6 52613352561 [] qZ).filter (Z 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev y1:List (ℕ×ℕ):=[]
abbrev rA:List E:=Y 2730 674 y1 F
abbrev rK (k:ℕ) (s:J):Bool:=!T 2730 674 2056 0xff 0 k s.ls s.pz s.ws
abbrev q5:List J:=((a6 2730 [] rA).filter (Z 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev Bx:List (ℕ×ℕ):=[(39728599040,4)]
abbrev rB:List E:=Y 39728599077 5368844324 Bx (B 2046)
abbrev rL (k:ℕ) (s:J):Bool:=!T 39728599077 5368844324 34359754753 0x3ffff 32 k s.ls s.pz s.ws
abbrev rT:List J:=((a6 39728599077 [] rB).filter (Z 0x3ffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev By:List (ℕ×ℕ):=[]
abbrev rC:List E:=Y 3640 1568 By F
abbrev rM (k:ℕ) (s:J):Bool:=!T 3640 1568 2072 0x1ff 0 k s.ls s.pz s.ws
abbrev rU:List J:=((a6 3640 [] rC).filter (Z 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev Bz:List (ℕ×ℕ):=[(199728,4)]
abbrev rD:List E:=Y 203889 136224 Bz (B 3071)
abbrev rN (k:ℕ) (s:J):Bool:=!T 203889 136224 67665 0xfffff 32 k s.ls s.pz s.ws
abbrev rV:List J:=((a6 203889 [] rD).filter (Z 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[]
abbrev kA:List E:=Y 52613352561 1073742880 Z0 (B 3071)
abbrev mE (k:ℕ) (s:J):Bool:=!T 52613352561 1073742880 51539609681 0x3ffff 0 k s.ls s.pz s.ws
abbrev oK:List J:=((a6 52613352561 [] kA).filter (Z 0x3ffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(52613553216,7),(203889,7),(52613352561,6)]
def Y8:List E:=[K1,Kt,K2,K3,K4,K5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Y 52613553265 1073878048 Z1 (B 3071)=Y8:=by decide +kernel
abbrev mF (k:ℕ) (s:J):Bool:=!T 52613553265 1073878048 51539675217 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev oL:List J:=((a6 52613553265 [] Y8).filter (Z 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (X l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[]
abbrev kB:List E:=Y 3640 1568 Z2 F
abbrev mG (k:ℕ) (s:J):Bool:=!T 3640 1568 2072 0x1ff 0 k s.ls s.pz s.ws
abbrev oM:List J:=((a6 3640 [] kB).filter (Z 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(53261,4)]
abbrev kC:List E:=Y 54093 37636 Z3 F
abbrev mH (k:ℕ) (s:J):Bool:=!T 54093 37636 16457 0xfffff 32 k s.ls s.pz s.ws
abbrev oN:List J:=((a6 54093 [] kC).filter (Z 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(87360,4)]
abbrev kD:List E:=Y 87381 5380 Z4 F
abbrev mI (k:ℕ) (s:J):Bool:=!T 87381 5380 82001 0xfffff 32 k s.ls s.pz s.ws
abbrev oO:List J:=((a6 87381 [] kD).filter (Z 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(216372,6),(203889,6),(87381,6),(153957,6),(153920,4),(203840,4),(216320,4),(87360,4)]
abbrev kE:List E:=Y 220533 136484 Z5 F
abbrev mJ (k:ℕ) (s:J):Bool:=!T 220533 136484 84049 0xfffffffff 142971416741920 k s.ls s.pz s.ws
abbrev oP:List J:=((a6 220533 [] kE).filter (Z 0xfffffffff 142971416741920 156374986528865 7)).map (fun l=>⟨0,Nat.sub 156374986528865 (X l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[]
abbrev kF:List E:=Y 2730 674 Z6 F
abbrev mK (k:ℕ) (s:J):Bool:=!T 2730 674 2056 0xff 0 k s.ls s.pz s.ws
abbrev oQ:List J:=((a6 2730 [] kF).filter (Z 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(2860,4)]
abbrev kG:List E:=Y 183084 164644 Z7 F
abbrev mL (k:ℕ) (s:J):Bool:=!T 183084 164644 18440 0x3ffff 32 k s.ls s.pz s.ws
abbrev oR:List J:=((a6 183084 [] kG).filter (Z 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(39728447525,4)]
abbrev kH:List E:=Y 39728449893 5368709412 Z8 (B 4094)
abbrev mM (k:ℕ) (s:J):Bool:=!T 39728449893 5368709412 34359740481 0xfffff 32 k s.ls s.pz s.ws
abbrev oS:List J:=((a6 39728449893 [] kH).filter (Z 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(87360,4)]
abbrev kI:List E:=Y 87381 5380 Z9 F
abbrev mN (k:ℕ) (s:J):Bool:=!T 87381 5380 82001 0xfffff 32 k s.ls s.pz s.ws
abbrev oT:List J:=((a6 87381 [] kI).filter (Z 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(104000,4)]
abbrev kJ:List E:=Y 104025 38400 Aa F
abbrev mO (k:ℕ) (s:J):Bool:=!T 104025 38400 65625 0xfffff 32 k s.ls s.pz s.ws
abbrev oU:List J:=((a6 104025 [] kJ).filter (Z 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(39728599077,6),(22548664341,5),(52613550129,5),(55834787892,5)]
abbrev kK:List E:=Y 56908533813 5368844324 Ab F
abbrev mP (k:ℕ) (s:J):Bool:=!T 56908533813 5368844324 51539689489 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev oV:List J:=((a6 56908533813 [] kK).filter (Z 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨0,Nat.sub 8788064 (X l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(151589,4)]
abbrev kL:List E:=Y 153957 135460 Ac (B 3835)
abbrev mQ (k:ℕ) (s:J):Bool:=!T 153957 135460 18497 0xfffff 32 k s.ls s.pz s.ws
abbrev oW:List J:=((a6 153957 [] kL).filter (Z 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(3380,4)]
abbrev kM:List E:=Y 56908320117 5368710436 Ad (B 3839)
abbrev mR (k:ℕ) (s:J):Bool:=!T 56908320117 5368710436 51539609681 0xfffffffff 32 k s.ls s.pz s.ws
abbrev oX:List J:=((a6 56908320117 [] kM).filter (Z 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(20805,4)]
abbrev kN:List E:=Y 153957 135460 Ae (B 3839)
abbrev mS (k:ℕ) (s:J):Bool:=!T 153957 135460 18497 0xfffff 32 k s.ls s.pz s.ws
abbrev oY:List J:=((a6 153957 [] kN).filter (Z 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(153957,7),(39728601408,7)]
abbrev kO:List E:=Y 39728601445 5368844580 Af (B 3839)
abbrev mT (k:ℕ) (s:J):Bool:=!T 39728601445 5368844580 34359756865 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev oZ:List J:=((a6 39728601445 [] kO).filter (Z 0x7ffffffff 2080 2080 7)).map (fun l=>⟨0,Nat.sub 2080 (X l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(52613553216,6),(203889,6)]
abbrev kP:List E:=Y 52613553265 1073878048 Ag F
abbrev mU (k:ℕ) (s:J):Bool:=!T 52613553265 1073878048 51539675217 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev pA:List J:=((a6 52613553265 [] kP).filter (Z 0x7ffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (X l),l⟩)
abbrev O6:List (ℕ×ℕ):=[(52613352561,8)]
abbrev Qa:List E:=Y 56908537205 5368845604 O6 (B 2015)
abbrev Sw (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ub:List J:=((a6 56908537205 [] Qa).filter (fun l=>d5 56908537205 [] l&&Z 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev O7:List (ℕ×ℕ):=[(39728599077,8)]
abbrev Qb:List E:=Y 56908537205 5368845604 O7 (B 3999)
abbrev Sx (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Uc:List J:=((a6 56908537205 [34905131040] Qb).filter (fun l=>d5 56908537205 [34905131040] l&&Z 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev O8:List (ℕ×ℕ):=[(52613553265,9)]
abbrev Qc:List E:=Y 56908537205 5368845604 O8 (B 3039)
abbrev Sy (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ud:List J:=((a6 56908537205 [1090785345,34905131040] Qc).filter (fun l=>d5 56908537205 [1090785345,34905131040] l&&Z 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev O9:List (ℕ×ℕ):=[(56908537152,8),(39728599077,6),(39728449893,6),(55834791168,6),(39728601408,6),(22548665664,6),(56908533813,7)]
def N9:List E:=[Ku,Kv,Kw,Kx,Gw,Gx,Gy]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:Y 56908537205 5368845604 O9 (B 4063)=N9:=by decide +kernel
abbrev Sz (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Ue:List J:=((a6 56908537205 [17452565520,1090785345,34905131040] N9).filter (fun l=>d5 56908537205 [17452565520,1090785345,34905131040] l&&Z 0xffffffffffffffff 2233928386592 2374639696097 9 l)).map (fun l=>⟨0,Nat.sub 2374639696097 (X l),l⟩)
abbrev P0:List (ℕ×ℕ):=[(39728599077,8)]
abbrev Qd:List E:=Y 56908537205 5368845604 P0 (B 3838)
abbrev Ta (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Uf:List J:=((a6 56908537205 [67645734912] Qd).filter (fun l=>d5 56908537205 [67645734912] l&&Z 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev P1:List (ℕ×ℕ):=[(153957,8)]
abbrev Qe:List E:=Y 56908537205 5368845604 P1 (B 3835)
abbrev Tb (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ug:List J:=((a6 56908537205 [63,67645734912] Qe).filter (fun l=>d5 56908537205 [63,67645734912] l&&Z 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev P2:List (ℕ×ℕ):=[(56908537152,8),(220533,8),(56908320117,8),(55834791168,6),(87381,6),(39728601445,8),(216372,6)]
abbrev Qf:List E:=Y 56908537205 5368845604 P2 (B 3839)
abbrev Tc (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Uh:List J:=((a6 56908537205 [258048,63,67645734912] Qf).filter (fun l=>d5 56908537205 [258048,63,67645734912] l&&Z 0xffffffffffffffff 2233928386592 2441211680865 9 l)).map (fun l=>⟨0,Nat.sub 2441211680865 (X l),l⟩)
abbrev M9:List (ℕ×ℕ):=[(39728599077,8)]
abbrev Nm:List E:=Y 56908537205 5368845604 M9 (B 2046)
abbrev Nv (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ov:List J:=((a6 56908537205 [4363141380,67645734912] Nm).filter (fun l=>d5 56908537205 [4363141380,67645734912] l&&Z 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev N0:List (ℕ×ℕ):=[(220533,8),(55834791168,7),(203889,6),(52613352561,6),(153957,6),(56908533813,7),(52613553216,6)]
def M2:List E:=[Gz,J3,Ha,Hb,Hc,Hd,He]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Em:Y 56908537205 5368845604 N0 (B 2047)=M2:=by decide +kernel
abbrev Nw (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Ow:List J:=((a6 56908537205 [63,4363141380,67645734912] M2).filter (fun l=>d5 56908537205 [63,4363141380,67645734912] l&&Z 0xffffffffffffffff 2233928386592 2442285430945 9 l)).map (fun l=>⟨0,Nat.sub 2442285430945 (X l),l⟩)
abbrev N1:List (ℕ×ℕ):=[(52613553265,9)]
abbrev Nn:List E:=Y 56908537205 5368845604 N1 (B 3071)
abbrev Nx (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ox:List J:=((a6 56908537205 [34905131040,4363141380,67645734912] Nn).filter (fun l=>d5 56908537205 [34905131040,4363141380,67645734912] l&&Z 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev N2:List (ℕ×ℕ):=[(220533,8),(56908537152,8),(153957,6),(203889,6),(87381,6),(39728599077,6),(216372,6),(52613553265,7)]
def D2:List E:=[Hf,J3,Hg,Hh,Hi,Hj,Hk,Hl]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma En:Y 56908537205 5368845604 N2 F=D2:=by decide +kernel
abbrev i3 (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev N8:List J:=((a6 56908537205 [17452565520,34905131040,4363141380,67645734912] D2).filter (fun l=>d5 56908537205 [17452565520,34905131040,4363141380,67645734912] l&&Z 0xffffffffffffffff 142971416741920 151976940550241 9 l)).map (fun l=>⟨0,Nat.sub 151976940550241 (X l),l⟩)
abbrev j2:List J:=[238,254,237,253,235,251,239,255].map (fun m=>let l:=k9 D2 m;⟨0,Nat.sub 151976940550241 (X l),l⟩)
abbrev z4:List J:=(j2.drop 7).flatMap (g2 56908537205 0xffffffffffffffff 142971416741920 8)
abbrev Ah:List (ℕ×ℕ):=[(20805,4)]
abbrev kQ:List E:=Y 29127 12678 Ah F
abbrev mV (k:ℕ) (s:J):Bool:=!T 29127 12678 16449 0x3ffff 32 k s.ls s.pz s.ws
abbrev pB:List J:=((a6 29127 [] kQ).filter (Z 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(54093,6),(29127,5)]
abbrev kR:List E:=Y 62415 45958 Ai F
abbrev mW (k:ℕ) (s:J):Bool:=!T 62415 45958 16457 0xffffffff 2080 k s.ls s.pz s.ws
abbrev pC:List J:=((a6 62415 [] kR).filter (Z 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (X l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(13958696973,6),(22548664341,5)]
abbrev kS:List E:=Y 31138631709 5368745988 Aj F
abbrev mX (k:ℕ) (s:J):Bool:=!T 31138631709 5368745988 25769885721 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev pD:List J:=((a6 31138631709 [] kS).filter (Z 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (X l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(62415,7),(218157901,7),(234938382,5),(117469632,5)]
abbrev kT:List E:=Y 251720655 45958 Ak F
abbrev mY (k:ℕ) (s:J):Bool:=!T 251720655 45958 251674697 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev pE:List J:=((a6 251720655 [] kT).filter (Z 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨0,Nat.sub 9054240 (X l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(318846144,5)]
abbrev kU:List E:=Y 318846163 13442 Al (B 4079)
abbrev mZ (k:ℕ) (s:J):Bool:=!T 318846163 13442 318832721 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev pF:List J:=((a6 318846163 [] kU).filter (Z 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(16357847055,8),(251720655,8),(14176801600,7),(14176748365,7),(11995710155,7),(117469632,5),(15267323904,5),(11995710144,5)]
abbrev kV:List E:=Y 16357848015 7516238726 Am (B 4079)
abbrev nA (k:ℕ) (s:J):Bool:=!T 16357848015 7516238726 8841609289 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev pG:List J:=((a6 16357848015 [] kV).filter (Z 0x7ffffffffffffffffffffffff 142971416741920 160842809747553 9)).map (fun l=>⟨0,Nat.sub 160842809747553 (X l),l⟩)
abbrev An:List (ℕ×ℕ):=[(87381,6)]
abbrev kW:List E:=Y 95703 13702 An F
abbrev nB (k:ℕ) (s:J):Bool:=!T 95703 13702 82001 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev pH:List J:=((a6 95703 [] kW).filter (Z 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(87381,6)]
abbrev kX:List E:=Y 352408917 5380 Ao F
abbrev nC (k:ℕ) (s:J):Bool:=!T 352408917 5380 352403537 0xffffffff 32 k s.ls s.pz s.ws
abbrev pI:List J:=((a6 352408917 [] kX).filter (Z 0xffffffff 32 31 5)).map (fun l=>⟨0,Nat.sub 31 (X l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(95703,7),(117469191,5),(352408917,6),(318846144,5)]
abbrev kY:List E:=Y 385971671 13702 Ap F
abbrev nD (k:ℕ) (s:J):Bool:=!T 385971671 13702 385957969 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev pJ:List J:=((a6 385971671 [] kY).filter (Z 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨0,Nat.sub 9050272 (X l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(855850227,8),(55616683200,8),(54526160000,7),(38168168675,7),(38168166435,5),(318846163,7),(54525955250,7),(822287473,6)]
def Y9:List E:=[Hm,Hn,Ho,Hp,Hq,Hr,Hs,Ht]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:Y 55616683251 3221370018 Aq (B 4079)=Y9:=by decide +kernel
abbrev nE (k:ℕ) (s:J):Bool:=!T 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev pK:List J:=((a6 55616683251 [] Y9).filter (Z 0x7ffffffffffffffffffffffff 142971416741920 156305210353761 9)).map (fun l=>⟨0,Nat.sub 156305210353761 (X l),l⟩)
abbrev Ar:List (ℕ×ℕ):=[(220533,8),(56908537152,8)]
abbrev kZ:List E:=Y 56908537205 5368845604 Ar F
abbrev nF (k:ℕ) (s:J):Bool:=!T 56908537205 5368845604 51539691601 0xffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev pL:List J:=((a6 56908537205 [] kZ).filter (Z 0xffffffffffffffff 2080 2080 8)).map (fun l=>⟨0,Nat.sub 2080 (X l),l⟩)
abbrev As:List (ℕ×ℕ):=[(11995710144,5),(38168166435,5),(704645802,5)]
abbrev lA:List E:=Y 46892321515 3221226146 As F
abbrev nG (k:ℕ) (s:J):Bool:=!T 46892321515 3221226146 43671095369 0xfffffffffffffff 133152 k s.ls s.pz s.ws
abbrev pM:List J:=((a6 46892321515 [] lA).filter (Z 0xfffffffffffffff 133152 141474 7)).map (fun l=>⟨0,Nat.sub 141474 (X l),l⟩)
abbrev Q7:List (ℕ×ℕ):=[(56908537205,9),(57797512565,8),(40349356069,7),(40349358400,7),(22900987200,7),(620910949,7),(872631604,7),(55834791168,6),(87381,6),(52613553216,6)]
def P6:List E:=[Hu,Hv,Hw,Hx,Hy,Hz,Ia,Ib,Ic]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:Y 57797729653 5368845604 Q7 F=P6:=by decide +kernel
abbrev aU (k:ℕ) (s:J):Bool:=!T 57797729653 5368845604 52428884049 0xffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev eJ:List J:=((a6 57797729653 [] P6).filter (Z 0xffffffffffffffffffffffff 585610922974906400 640511877193541728 9)).map (fun l=>⟨0,Nat.sub 640511877193541728 (X l),l⟩)
abbrev Q8:List (ℕ×ℕ):=[(220533,8),(162279,7),(224694,7),(95703,7),(212211,7)]
abbrev Xs:List E:=Y 228855 144806 Q8 F
abbrev aV (k:ℕ) (s:J):Bool:=!T 228855 144806 84049 0x3fffffffffffff 545392672 k s.ls s.pz s.ws
abbrev eK:List J:=((a6 228855 [] Xs).filter (Z 0x3fffffffffffff 545392672 562436192 8)).map (fun l=>⟨0,Nat.sub 562436192 (X l),l⟩)
abbrev Q9:List (ℕ×ℕ):=[(654473703,8),(906194358,8),(855850227,8),(385971671,8),(228855,9),(838864050,5),(117469191,5),(620910949,7),(872631604,7),(637692288,5)]
def P7:List E:=[Id,Ie,If,Ig,Ih,Ii,Ij,Ik,Il]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:Y 922975735 144806 Q9 F=P7:=by decide +kernel
abbrev aW (k:ℕ) (s:J):Bool:=!T 922975735 144806 922830929 0x7ffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev eL:List J:=((a6 922975735 [] P7).filter (Z 0x7ffffffffffffffffffffffff 585610922974906400 658240542232418401 9)).map (fun l=>⟨0,Nat.sub 658240542232418401 (X l),l⟩)
abbrev R0:List (ℕ×ℕ):=[(25082033600,8),(385971671,8),(22900901205,7),(117469191,5),(20719862995,7),(117469632,5)]
def D7:List E:=[Im,In,Io,Ip,Iq,Ir,Is,It]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:Y 25082033623 7516206470 R0 (B 4079)=D7:=by decide +kernel
abbrev w9 (k:ℕ) (s:J):Bool:=!T 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev V5:List J:=((a6 25082033623 [] D7).filter (Z 0xfffffffffffffffffffffffff 34905131040 39234709601 9)).map (fun l=>⟨0,Nat.sub 39234709601 (X l),l⟩)
abbrev x2:List J:=[239,223,191,127,255].map (fun m=>let l:=k9 D7 m;⟨0,Nat.sub 39234709601 (X l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(42530404839,10),(55616683251,10),(57797729653,10),(59978776000,10),(922975735,10),(25082033623,10),(58888252854,10),(38168168675,7),(40349356069,7),(385971671,8),(117469191,5),(54526160000,7),(54525955250,7),(40349358400,7),(22900901205,7)]
def D8:List E:=[Iu,Iv,Iw,Ix,Iy,Iz,Ja,Jb,Jc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:Y 59978776055 7516337574 R1 (B 4079)=D8:=by decide +kernel
abbrev l7 (k:ℕ) (s:J):Bool:=!T 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 628794940589399504710666272 k s.ls s.pz s.ws
abbrev V6:List J:=((a6 59978776055 [] D8).filter (Z 0xfffffffffffffffffffffffffffffffffffffff 628794940589399504710666272 707394310450902844072925281 11)).map (fun l=>⟨0,Nat.sub 707394310450902844072925281 (X l),l⟩)
abbrev l8:List J:=[495,479,447,383,255,511].map (fun m=>let l:=k9 D8 m;⟨0,Nat.sub 707394310450902844072925281 (X l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(9666036288,4)]
abbrev Xt:List E:=Y 44034165353 1075839520 R2 (B 4021)
abbrev aX (k:ℕ) (s:J):Bool:=!T 44034165353 1075839520 42958325833 0xffffffff 32 k s.ls s.pz s.ws
abbrev eM:List J:=((a6 44034165353 [] Xt).filter (Z 0xffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(1331205,4)]
abbrev Xu:List E:=Y 5591061 5246980 R3 (B 4023)
abbrev aY (k:ℕ) (s:J):Bool:=!T 5591061 5246980 344081 0xfffff 32 k s.ls s.pz s.ws
abbrev eN:List J:=((a6 5591061 [] Xu).filter (Z 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(6656000,4)]
abbrev Xv:List E:=Y 6656025 6328320 R4 (B 4087)
abbrev aZ (k:ℕ) (s:J):Bool:=!T 6656025 6328320 327705 0xfffff 32 k s.ls s.pz s.ws
abbrev eO:List J:=((a6 6656025 [] Xv).filter (Z 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(5591061,7),(6656025,6),(3461133,6)]
def P8:List E:=[Jd,Je,Jf,Jg,Jh]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:Y 7720989 7376900 R5 (B 4023)=P8:=by decide +kernel
abbrev bA (k:ℕ) (s:J):Bool:=!T 7720989 7376900 344089 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev eP:List J:=((a6 7720989 [] P8).filter (Z 0xfffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (X l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(13844480,4)]
abbrev Xw:List E:=Y 13844532 5373988 R6 (B 4087)
abbrev bB (k:ℕ) (s:J):Bool:=!T 13844532 5373988 8470544 0xfffff 32 k s.ls s.pz s.ws
abbrev eQ:List J:=((a6 13844532 [] Xw).filter (Z 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(3640,4)]
abbrev Xx:List E:=Y 3770 1698 R7 F
abbrev bC (k:ℕ) (s:J):Bool:=!T 3770 1698 2072 0x7fff 32 k s.ls s.pz s.ws
abbrev eR:List J:=((a6 3770 [] Xx).filter (Z 0x7fff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(14909496,7),(13844532,7),(11714604,6),(15974400,5),(15728700,5)]
def P9:List E:=[Ji,Jj,Jk,Jl,Jm,Jn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:Y 15974460 7503908 R8 (B 4087)=P9:=by decide +kernel
abbrev bD (k:ℕ) (s:J):Bool:=!T 15974460 7503908 8470552 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev eS:List J:=((a6 15974460 [] P9).filter (Z 0x7ffffffff 545392672 596519009 8)).map (fun l=>⟨0,Nat.sub 596519009 (X l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(13045760,4)]
abbrev Xy:List E:=Y 13045809 4329504 R9 (B 4087)
abbrev bE (k:ℕ) (s:J):Bool:=!T 13045809 4329504 8716305 0xfffff 32 k s.ls s.pz s.ws
abbrev eT:List J:=((a6 13045809 [] Xy).filter (Z 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(203840,4)]
abbrev Xz:List E:=Y 203889 136224 S0 (B 3061)
abbrev bF (k:ℕ) (s:J):Bool:=!T 203889 136224 67665 0xfffff 32 k s.ls s.pz s.ws
abbrev eU:List J:=((a6 203889 [] Xz).filter (Z 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(5058560,4)]
abbrev Ya:List E:=Y 5058579 4730882 S1 (B 4087)
abbrev bG (k:ℕ) (s:J):Bool:=!T 5058579 4730882 327697 0xfffff 32 k s.ls s.pz s.ws
abbrev eV:List J:=((a6 5058579 [] Ya).filter (Z 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(11811160779,6),(11995710144,6)]
abbrev Yb:List E:=Y 11995710155 3221226114 S2 (B 3573)
abbrev bH (k:ℕ) (s:J):Bool:=!T 11995710155 3221226114 8774484041 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev eW:List J:=((a6 11995710155 [] Yb).filter (Z 0x7ffffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (X l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(13107250,4)]
abbrev Yc:List E:=Y 13312050 4857890 S3 (B 4087)
abbrev bI (k:ℕ) (s:J):Bool:=!T 13312050 4857890 8454160 0x3ffff 32 k s.ls s.pz s.ws
abbrev eX:List J:=((a6 13312050 [] Yc).filter (Z 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(203889,8),(52613553216,8),(54525955250,8),(54526160000,8),(318846163,8),(20719862995,8),(79059,6),(208050,6)]
def D9:List E:=[Jo,Jp,Jq,Jr,Js,Jt,Ju]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:Y 55616683251 3221370018 S4 (B 3061)=D9:=by decide +kernel
abbrev u8 (k:ℕ) (s:J):Bool:=!T 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev V7:List J:=((a6 55616683251 [] D9).filter (Z 0x7ffffffffffffffffffffffff 142971416741920 165308519037155 11)).map (fun l=>⟨0,Nat.sub 165308519037155 (X l),l⟩)
abbrev x3:List J:=[127].map (fun m=>let l:=k9 D9 m;⟨0,Nat.sub 165308519037155 (X l),l⟩)
abbrev A3:List J:=x3.flatMap (g2 55616683251 0x7ffffffffffffffffffffffff 142971416741920 10)
abbrev S5:List (ℕ×ℕ):=[(13958696973,6),(47244820524,6),(53261,4),(47244820480,4)]
abbrev Yd:List E:=Y 48318566445 5368877092 S5 (B 3583)
abbrev bJ (k:ℕ) (s:J):Bool:=!T 48318566445 5368877092 42949689353 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev eY:List J:=((a6 48318566445 [] Yd).filter (Z 0x7ffffffff 8521760 9320545 7)).map (fun l=>⟨0,Nat.sub 9320545 (X l),l⟩)
abbrev S6:List (ℕ×ℕ):=[]
abbrev Ye:List E:=Y 44034162729 1075839008 S6 (B 4087)
abbrev bK (k:ℕ) (s:J):Bool:=!T 44034162729 1075839008 42958323721 0x3ffff 0 k s.ls s.pz s.ws
abbrev eZ:List J:=((a6 44034162729 [] Ye).filter (Z 0x3ffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(48318566445,8),(13958696973,6),(44023417449,6),(183084,6),(54093,6),(13958697792,6),(170601,6),(44023585344,6),(47244823296,6),(47244820524,6)]
def E0:List E:=[Jv,Jw,Jx,Jy,Jz,Ka,Kb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:Y 48318569325 5368877860 S7 (B 3583)=E0:=by decide +kernel
abbrev x0 (k:ℕ) (s:J):Bool:=!T 48318569325 5368877860 42949691465 0x7fffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev V8:List J:=((a6 48318569325 [] E0).filter (Z 0x7fffffffffffffff 585610922974906400 640511947003803873 9)).map (fun l=>⟨0,Nat.sub 640511947003803873 (X l),l⟩)
abbrev x4:List J:=[126,125,123,119,127].map (fun m=>let l:=k9 E0 m;⟨0,Nat.sub 640511947003803873 (X l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(149796,4)]
abbrev Yf:List E:=Y 738380588 164644 S8 (B 3567)
abbrev bL (k:ℕ) (s:J):Bool:=!T 738380588 164644 738215944 0xfffffffff 32 k s.ls s.pz s.ws
abbrev fA:List J:=((a6 738380588 [] Yf).filter (Z 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(14176801600,8),(14176800781,7),(218157901,7),(14176748365,7)]
def Q0:List E:=[Kc,Kd,Ke,Kf,Kg,Eo]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Y 14176801613 5368746756 S9 (B 3567)=Q0:=by decide +kernel
abbrev bM (k:ℕ) (s:J):Bool:=!T 14176801613 5368746756 8808054857 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev fB:List J:=((a6 14176801613 [] Q0).filter (Z 0xffffffffffffff 8521760 9054369 9)).map (fun l=>⟨0,Nat.sub 9054369 (X l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(233016,7),(170601,6),(104025,6),(3640,4)]
def Q1:List E:=[Ep,Eq,Er,Es,Et]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Y 237177 169504 T0 (B 3573)=Q1:=by decide +kernel
abbrev bN (k:ℕ) (s:J):Bool:=!T 237177 169504 67673 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev fC:List J:=((a6 237177 [] Q1).filter (Z 0xfffffffff 8521760 9578657 8)).map (fun l=>⟨0,Nat.sub 9578657 (X l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(180268,4)]
abbrev Yg:List E:=Y 183084 164644 T1 (B 3573)
abbrev bO (k:ℕ) (s:J):Bool:=!T 183084 164644 18440 0x3ffff 32 k s.ls s.pz s.ws
abbrev fD:List J:=((a6 183084 [] Yg).filter (Z 0x3ffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(54080,4)]
abbrev Yh:List E:=Y 54093 37636 T2 (B 3573)
abbrev bP (k:ℕ) (s:J):Bool:=!T 54093 37636 16457 0xfffff 32 k s.ls s.pz s.ws
abbrev fE:List J:=((a6 54093 [] Yh).filter (Z 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(54093,7)]
abbrev Yi:List E:=Y 120669 38660 T3 (B 3573)
abbrev bQ (k:ℕ) (s:J):Bool:=!T 120669 38660 82009 0xfffffffff 32 k s.ls s.pz s.ws
abbrev fF:List J:=((a6 120669 [] Yi).filter (Z 0xfffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(237177,9),(13958697792,8),(183084,8),(64424759040,8),(44023417449,6),(54093,7),(3640,4)]
def E1:List E:=[Eu,Ev,Ew,Ex,Ey,Ez,Fa]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Y 65498505085 5368878884 T4 (B 3573)=E1:=by decide +kernel
abbrev u9 (k:ℕ) (s:J):Bool:=!T 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev V9:List J:=((a6 65498505085 [] E1).filter (Z 0xfffffffffffffffffffffffff 2233928386592 2719344376034 11)).map (fun l=>⟨0,Nat.sub 2719344376034 (X l),l⟩)
abbrev x5:List J:=[127].map (fun m=>let l:=k9 E1 m;⟨0,Nat.sub 2719344376034 (X l),l⟩)
abbrev A4:List J:=x5.flatMap (g2 65498505085 0xfffffffffffffffffffffffff 2233928386592 10)
abbrev T5:List (ℕ×ℕ):=[(45097159338,6),(11811160779,6)]
def Q2:List E:=[Fb,Fc,J0,Fd,Fe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Y 46170901227 3221226146 T5 (B 3957)=Q2:=by decide +kernel
abbrev bR (k:ℕ) (s:J):Bool:=!T 46170901227 3221226146 42949675081 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev fG:List J:=((a6 46170901227 [] Q2).filter (Z 0xfffffffff 2080 2210 8)).map (fun l=>⟨0,Nat.sub 2210 (X l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(37580963875,4)]
abbrev Yj:List E:=Y 37580966115 3221225634 T6 (B 3966)
abbrev bS (k:ℕ) (s:J):Bool:=!T 37580966115 3221225634 34359740481 0xfffff 32 k s.ls s.pz s.ws
abbrev fH:List J:=((a6 37580966115 [] Yj).filter (Z 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(53687094450,6),(37580966115,6)]
def Q3:List E:=[Ff,Fg,J0,Fh,Fi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Y 54760836339 3221226658 T7 (B 3966)=Q3:=by decide +kernel
abbrev bT (k:ℕ) (s:J):Bool:=!T 54760836339 3221226658 51539609681 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev fI:List J:=((a6 54760836339 [] Q3).filter (Z 0xfffffffff 2080 2210 8)).map (fun l=>⟨0,Nat.sub 2210 (X l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(28679,4)]
abbrev Yk:List E:=Y 29127 12678 T8 (B 3711)
abbrev bU (k:ℕ) (s:J):Bool:=!T 29127 12678 16449 0x3ffff 32 k s.ls s.pz s.ws
abbrev fJ:List J:=((a6 29127 [] Yk).filter (Z 0x3ffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev T9:List (ℕ×ℕ):=[]
abbrev Yl:List E:=Y 145635 143522 T9 (B 1915)
abbrev bV (k:ℕ) (s:J):Bool:=!T 145635 143522 2113 0x3ffff 0 k s.ls s.pz s.ws
abbrev fK:List J:=((a6 145635 [] Yl).filter (Z 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (X l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(2730,4)]
abbrev Ym:List E:=Y 46170901227 3221226146 U0 (B 3967)
abbrev bW (k:ℕ) (s:J):Bool:=!T 46170901227 3221226146 42949675081 0xfffffffff 32 k s.ls s.pz s.ws
abbrev fL:List J:=((a6 46170901227 [] Ym).filter (Z 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (X l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(54760836339,8),(54761045184,7),(212211,7)]
abbrev Yn:List E:=Y 54761045235 3221370018 U1 (B 3967)
abbrev bX (k:ℕ) (s:J):Bool:=!T 54761045235 3221370018 51539675217 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev fM:List J:=((a6 54761045235 [] Yn).filter (Z 0x7fffffffffffffff 133152 137312 8)).map (fun l=>⟨0,Nat.sub 137312 (X l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(5368729605,4)]
abbrev Yo:List E:=Y 7516221447 7516205062 U2 (B 3966)
abbrev bY (k:ℕ) (s:J):Bool:=!T 7516221447 7516205062 16385 0x3fff 32 k s.ls s.pz s.ws
abbrev fN:List J:=((a6 7516221447 [] Yo).filter (Z 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(20805,4)]
abbrev Yp:List E:=Y 29127 12678 U3 F
abbrev bZ (k:ℕ) (s:J):Bool:=!T 29127 12678 16449 0x3ffff 32 k s.ls s.pz s.ws
abbrev fO:List J:=((a6 29127 [] Yp).filter (Z 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(7516221888,6),(20401173696,5)]
abbrev Yq:List E:=Y 24696157632 7516206464 U4 (B 3963)
abbrev cA (k:ℕ) (s:J):Bool:=!T 24696157632 7516206464 17179951168 0xffffffff 2080 k s.ls s.pz s.ws
abbrev fP:List J:=((a6 24696157632 [] Yq).filter (Z 0xffffffff 2080 2209 7)).map (fun l=>⟨0,Nat.sub 2209 (X l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(28679,4)]
abbrev Yr:List E:=Y 29127 12678 U5 (B 3963)
abbrev cB (k:ℕ) (s:J):Bool:=!T 29127 12678 16449 0x3ffff 32 k s.ls s.pz s.ws
abbrev fQ:List J:=((a6 29127 [] Yr).filter (Z 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(40802347392,6),(7516221888,6)]
abbrev Ys:List E:=Y 41876093376 7516336512 U6 (B 3963)
abbrev cC (k:ℕ) (s:J):Bool:=!T 41876093376 7516336512 34359756864 0xffffffff 2080 k s.ls s.pz s.ws
abbrev fR:List J:=((a6 41876093376 [] Ys).filter (Z 0xffffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (X l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(7516221447,6)]
abbrev Yt:List E:=Y 24696156183 7516205062 U7 (B 3966)
abbrev cD (k:ℕ) (s:J):Bool:=!T 24696156183 7516205062 17179951121 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev fS:List J:=((a6 24696156183 [] Yt).filter (Z 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev M3:List (ℕ×ℕ):=[(54760836339,9)]
abbrev Nh:List E:=Y 59056029175 7516337574 M3 (B 3966)
abbrev Nq (k:ℕ) (s:J):Bool:=!T 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Op:List J:=((a6 59056029175 [] Nh).filter (fun l=>d5 59056029175 [] l&&Z 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev M4:List (ℕ×ℕ):=[(29127,8)]
abbrev Ni:List E:=Y 59056029175 7516337574 M4 (B 3711)
abbrev Nr (k:ℕ) (s:J):Bool:=!T 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Oq:List J:=((a6 59056029175 [63] Ni).filter (fun l=>d5 59056029175 [63] l&&Z 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev M5:List (ℕ×ℕ):=[(145635,8)]
abbrev Nj:List E:=Y 59056029175 7516337574 M5 (B 1915)
abbrev Ns (k:ℕ) (s:J):Bool:=!T 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Os:List J:=((a6 59056029175 [4363141380,63] Nj).filter (fun l=>d5 59056029175 [4363141380,63] l&&Z 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev M6:List (ℕ×ℕ):=[(54761045235,9),(24696157632,8),(41876093376,8),(224694,8),(24696156183,7)]
abbrev Nk:List E:=Y 59056029175 7516337574 M6 (B 3963)
abbrev Nt (k:ℕ) (s:J):Bool:=!T 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Ot:List J:=((a6 59056029175 [34905131040,4363141380,63] Nk).filter (fun l=>d5 59056029175 [34905131040,4363141380,63] l&&Z 0xffffffffffffffffffffffff 545392672 596256929 10 l)).map (fun l=>⟨0,Nat.sub 596256929 (X l),l⟩)
abbrev M7:List (ℕ×ℕ):=[(54760836339,9)]
abbrev Nl:List E:=Y 59056029175 7516337574 M7 (B 3935)
abbrev Nu (k:ℕ) (s:J):Bool:=!T 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ou:List J:=((a6 59056029175 [258048,4363141380,63] Nl).filter (fun l=>d5 59056029175 [258048,4363141380,63] l&&Z 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev M8:List (ℕ×ℕ):=[(54760836339,8),(228855,9),(59056029120,9),(57982283136,7),(41876093376,7),(24696157632,7),(54761045235,9)]
def D1:List E:=[Fj,Fk,Fl,Fm,Fn,Fo,Fp,Fq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma El:Y 59056029175 7516337574 M8 (B 3967)=D1:=by decide +kernel
abbrev l4 (k:ℕ) (s:J):Bool:=!T 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev N7:List J:=((a6 59056029175 [67645734912,258048,4363141380,63] D1).filter (fun l=>d5 59056029175 [67645734912,258048,4363141380,63] l&&Z 0xffffffffffffffffffffffff 2233928386592 2305920211042 10 l)).map (fun l=>⟨0,Nat.sub 2305920211042 (X l),l⟩)
abbrev q1:List J:=[253,255].map (fun m=>let l:=k9 D1 m;⟨0,Nat.sub 2305920211042 (X l),l⟩)
abbrev z3:List J:=(q1.drop 1).flatMap (g2 59056029175 0xffffffffffffffffffffffff 2233928386592 9)
abbrev U8:List (ℕ×ℕ):=[(10117120,4)]
abbrev Yu:List E:=Y 10117158 1712166 U8 (B 4087)
abbrev cE (k:ℕ) (s:J):Bool:=!T 10117158 1712166 8404992 0x3fff 32 k s.ls s.pz s.ws
abbrev fT:List J:=((a6 10117158 [] Yu).filter (Z 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (X l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(13844532,7),(10117158,6),(13312050,6)]
abbrev Yv:List E:=Y 14377014 5906470 U9 (B 4087)
abbrev cF (k:ℕ) (s:J):Bool:=!T 14377014 5906470 8470544 0xffffffff 133152 k s.ls s.pz s.ws
abbrev fU:List J:=((a6 14377014 [] Yv).filter (Z 0xffffffff 133152 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (X l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(249660,9),(224694,8),(241338,8),(174762,6),(158118,6)]
def Q4:List E:=[Fr,Fs,Ft,Fu,Fv,Fw,Fx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Y 257982 173990 V0 (B 4085)=Q4:=by decide +kernel
abbrev cG (k:ℕ) (s:J):Bool:=!T 257982 173990 83992 0x3ffffffffffff 545392672 k s.ls s.pz s.ws
abbrev fV:List J:=((a6 257982 [] Q4).filter (Z 0x3ffffffffffff 545392672 596514912 9)).map (fun l=>⟨0,Nat.sub 596514912 (X l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(46170901227,9)]
abbrev Yw:List E:=Y 46892321515 3221226146 V1 (B 3957)
abbrev cH (k:ℕ) (s:J):Bool:=!T 46892321515 3221226146 43671095369 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev fW:List J:=((a6 46892321515 [] Yw).filter (Z 0xfffffffffffffff 32 32 9)).map (fun l=>⟨0,Nat.sub 32 (X l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(104000,4)]
abbrev Yx:List E:=Y 112347 46722 V2 (B 3967)
abbrev cI (k:ℕ) (s:J):Bool:=!T 112347 46722 65625 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev fX:List J:=((a6 112347 [] Yx).filter (Z 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (X l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(112347,7),(95703,7),(62415,7)]
def Q5:List E:=[Fy,Fz,Ga,Gb,Gc,Gd,Ge]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Y 128991 46982 V3 (B 3967)=Q5:=by decide +kernel
abbrev cJ (k:ℕ) (s:J):Bool:=!T 128991 46982 82009 0x3fffffffffffff 133152 k s.ls s.pz s.ws
abbrev fY:List J:=((a6 128991 [] Q5).filter (Z 0x3fffffffffffff 133152 137313 8)).map (fun l=>⟨0,Nat.sub 137313 (X l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(52613553216,7),(203889,7),(52613352561,6)]
def Q6:List E:=[K1,K2,K3,K4,Gf,K5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Y 52613553265 1073878048 V4 (B 4085)=Q6:=by decide +kernel
abbrev cK (k:ℕ) (s:J):Bool:=!T 52613553265 1073878048 51539675217 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev fZ:List J:=((a6 52613553265 [] Q6).filter (Z 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (X l),l⟩)
abbrev Qg:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qh:List (ℕ×ℕ):=[(59978776055,12)]
abbrev O0:List (ℕ×ℕ):=[(52626197617,8),(64424759040,9),(249660,9),(44034165353,8),(52613553216,7)]
abbrev Pv:List E:=Y 68719476735 7524235174 O0 (B 2037)
abbrev Qi:List (ℕ×ℕ):=[(15974460,9)]
abbrev Qj:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qk:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Ql:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qm:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qn:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qo:List (ℕ×ℕ):=[(59978776055,12)]
abbrev Qp:List (ℕ×ℕ):=[(55616683251,12)]
abbrev Qq:List (ℕ×ℕ):=[(15974460,9)]
abbrev Qr:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qs:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qt:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qu:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Qv:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Qw:List (ℕ×ℕ):=[(14176801613,10)]
abbrev Qx:List (ℕ×ℕ):=[(65498505085,12)]
abbrev Qy:List (ℕ×ℕ):=[(15974460,9)]
abbrev Qz:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Ra:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Rb:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Rc:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Rd:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Re:List (ℕ×ℕ):=[(59978776055,12)]
abbrev O1:List (ℕ×ℕ):=[(31146233856,9),(56908320117,9),(48318385005,9),(15974460,9)]
abbrev Pw:List E:=Y 68719476735 7524235174 O1 (B 3829)
abbrev Rf:List (ℕ×ℕ):=[(15974460,9)]
abbrev Rg:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Rh:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Ri:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Rj:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Rk:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Rl:List (ℕ×ℕ):=[(59978776055,12)]
abbrev O2:List (ℕ×ℕ):=[(257982,10),(33294249984,10),(55616474355,10),(46170901227,9),(63366475776,9),(241338,8)]
abbrev Px:List E:=Y 68719476735 7524235174 O2 (B 3957)
abbrev O3:List (ℕ×ℕ):=[(46182170667,8),(54774202419,8),(8253471,9),(63366475776,9),(14377014,8),(13312050,6)]
abbrev Py:List E:=Y 68719476735 7524235174 O3 (B 3959)
abbrev Rm:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Rn:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Ro:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Rp:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Rq:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Rr:List (ℕ×ℕ):=[(59978776055,12)]
abbrev O4:List (ℕ×ℕ):=[(31146233856,9),(48318569325,10),(52626197617,8),(7720989,9),(13045809,7)]
abbrev Pz:List E:=Y 68719476735 7524235174 O4 (B 4021)
abbrev Rs:List (ℕ×ℕ):=[(7720989,9)]
abbrev Rt:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Ru:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Rv:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Rw:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Rx:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Ry:List (ℕ×ℕ):=[(59978776055,12)]
abbrev O5:List (ℕ×ℕ):=[(249660,9),(31138633536,9),(48318569325,10),(52626395185,9),(14909496,7),(52613553216,7),(57797512565,8),(46892321515,8)]
def z7:List E:=[Gg,Gh,Gi,Gj,Gk,Gl,Gm,Gn,Go,Gp]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gu:Y 68719476735 7524235174 O5 (B 4085)=z7:=by decide +kernel
abbrev e0:List J:=g2 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 ⟨0,Nat.sub 165311790856484 (X z7),z7⟩
abbrev j5:List J:=((e0.drop 1).take 1).flatMap (g2 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11)
abbrev Rz:List (ℕ×ℕ):=[(15974460,9)]
abbrev Sa:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Sb:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Sc:List (ℕ×ℕ):=[(56908537205,10)]
abbrev Sd:List (ℕ×ℕ):=[(56908537205,10)]
lemma rE:a3 52613352561 1073742880 51539609681 0x3ffff 0 0 7 Bw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rF:a3 2730 674 2056 0xff 0 0 3 y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rG:a3 39728599077 5368844324 34359754753 0x3ffff 32 35 7 Bx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rH:a3 3640 1568 2072 0x1ff 0 0 3 By=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rI:a3 203889 136224 67665 0xfffff 32 34 6 Bz=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lB:a3 52613352561 1073742880 51539609681 0x3ffff 0 0 5 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lC:a3 52613553265 1073878048 51539675217 0x7ffffffff 133152 141409 8 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lD:a3 3640 1568 2072 0x1ff 0 0 3 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lE:a3 54093 37636 16457 0xfffff 32 33 5 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lF:a3 87381 5380 82001 0xfffff 32 33 5 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lG:a3 220533 136484 84049 0xfffffffff 142971416741920 156374986528865 7 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lH:a3 2730 674 2056 0xff 0 0 3 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lI:a3 183084 164644 18440 0x3ffff 32 33 5 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lJ:a3 39728449893 5368709412 34359740481 0xfffff 32 33 5 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lK:a3 87381 5380 82001 0xfffff 32 33 5 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lL:a3 104025 38400 65625 0xfffff 32 32 4 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lM:a3 56908533813 5368844324 51539689489 0xfffffffff 8521760 8788064 6 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lN:a3 153957 135460 18497 0xfffff 32 35 7 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lO:a3 56908320117 5368710436 51539609681 0xfffffffff 32 35 7 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lP:a3 153957 135460 18497 0xfffff 32 34 6 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:a3 39728601445 5368844580 34359756865 0x7ffffffff 2080 2080 7 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lR:a3 52613553265 1073878048 51539675217 0x7ffffffff 2080 2080 6 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 32 33 9 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 32 33 9 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 32 32 9 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 2233928386592 2374639696097 9 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 32 33 9 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 32 33 9 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 2233928386592 2441211680865 9 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 32 33 9 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ss:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 2233928386592 2442285430945 9 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 32 32 9 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sv:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 142971416741920 151976940550241 9 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:a3 29127 12678 16449 0x3ffff 32 32 4 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:a3 62415 45958 16457 0xffffffff 2080 2144 6 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:a3 31138631709 5368745988 25769885721 0x7ffffffff 2080 2144 6 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lV:a3 251720655 45958 251674697 0xffffffffffffffff 8521760 9054240 7 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:a3 318846163 13442 318832721 0x7ffffffff 32 33 6 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lX:a3 16357848015 7516238726 8841609289 0x7ffffffffffffffffffffffff 142971416741920 160842809747553 9 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:a3 95703 13702 82001 0x7ffffffff 32 32 6 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:a3 352408917 5380 352403537 0xffffffff 32 31 5 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mA:a3 385971671 13702 385957969 0x7fffffffffffffff 8521760 9050272 7 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mB:a3 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 142971416741920 156305210353761 9 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mC:a3 56908537205 5368845604 51539691601 0xffffffffffffffff 2080 2080 8 Ar=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mD:a3 46892321515 3221226146 43671095369 0xfffffffffffffff 133152 141474 7 As=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:a3 57797729653 5368845604 52428884049 0xffffffffffffffffffffffff 585610922974906400 640511877193541728 9 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yz:a3 228855 144806 84049 0x3fffffffffffff 545392672 562436192 8 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:a3 922975735 144806 922830929 0x7ffffffffffffffffffffffff 585610922974906400 658240542232418401 9 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zb:a3 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 34905131040 39234709601 9 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zc:a3 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 628794940589399504710666272 707394310450902844072925281 11 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zd:a3 44034165353 1075839520 42958325833 0xffffffff 32 35 7 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ze:a3 5591061 5246980 344081 0xfffff 32 34 6 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zf:a3 6656025 6328320 327705 0xfffff 32 33 5 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zg:a3 7720989 7376900 344089 0xfffffffff 133152 141473 8 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zh:a3 13844532 5373988 8470544 0xfffff 32 34 6 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zi:a3 3770 1698 2072 0x7fff 32 32 4 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:a3 15974460 7503908 8470552 0x7ffffffff 545392672 596519009 8 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zk:a3 13045809 4329504 8716305 0xfffff 32 34 6 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zl:a3 203889 136224 67665 0xfffff 32 35 7 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zm:a3 5058579 4730882 327697 0xfffff 32 33 5 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zn:a3 11995710155 3221226114 8774484041 0x7ffffffff 2080 2145 7 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zo:a3 13312050 4857890 8454160 0x3ffff 32 33 5 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zp:a3 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 142971416741920 165308519037155 11 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:a3 48318566445 5368877092 42949689353 0x7ffffffff 8521760 9320545 7 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zr:a3 44034162729 1075839008 42958323721 0x3ffff 0 0 5 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:a3 48318569325 5368877860 42949691465 0x7fffffffffffffff 585610922974906400 640511947003803873 9 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zt:a3 738380588 164644 738215944 0xfffffffff 32 35 7 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zu:a3 14176801613 5368746756 8808054857 0xffffffffffffff 8521760 9054369 9 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zv:a3 237177 169504 67673 0xfffffffff 8521760 9578657 8 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zw:a3 183084 164644 18440 0x3ffff 32 35 7 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zx:a3 54093 37636 16457 0xfffff 32 34 6 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:a3 120669 38660 82009 0xfffffffff 32 32 7 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:a3 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 2233928386592 2719344376034 11 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:a3 46170901227 3221226146 42949675081 0xfffffffff 2080 2210 8 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:a3 37580966115 3221225634 34359740481 0xfffff 32 33 5 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aC:a3 54760836339 3221226658 51539609681 0xfffffffff 2080 2210 8 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aD:a3 29127 12678 16449 0x3ffff 32 35 7 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:a3 145635 143522 2113 0x3ffff 0 0 7 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aF:a3 46170901227 3221226146 42949675081 0xfffffffff 32 35 7 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aG:a3 54761045235 3221370018 51539675217 0x7fffffffffffffff 133152 137312 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aH:a3 7516221447 7516205062 16385 0x3fff 32 33 5 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aI:a3 29127 12678 16449 0x3ffff 32 32 4 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aJ:a3 24696157632 7516206464 17179951168 0xffffffff 2080 2209 7 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aK:a3 29127 12678 16449 0x3ffff 32 33 5 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aL:a3 41876093376 7516336512 34359756864 0xffffffff 2080 2145 7 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aM:a3 24696156183 7516205062 17179951121 0x7ffffffff 32 32 6 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:a3 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 33 10 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:a3 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 34 10 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:a3 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 34 10 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:a3 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 545392672 596256929 10 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sp:a3 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 33 10 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sq:a3 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 2233928386592 2305920211042 10 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aN:a3 10117158 1712166 8404992 0x3fff 32 33 5 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aO:a3 14377014 5906470 8470544 0xffffffff 133152 137312 7 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aP:a3 257982 173990 83992 0x3ffffffffffff 545392672 596514912 9 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aQ:a3 46892321515 3221226146 43671095369 0xfffffffffffffff 32 32 9 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aR:a3 112347 46722 65625 0x7ffffffff 32 34 6 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aS:a3 128991 46982 82009 0x3fffffffffffff 133152 137313 8 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aT:a3 52613553265 1073878048 51539675217 0x7ffffffff 133152 141409 8 V4=true:=by decide +kernel
lemma Sf:a3 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647383333 13 O0=true:=by decide +kernel
lemma Sg:a3 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9586980 13 O1=true:=by decide +kernel
lemma Sh:a3 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40342010083 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:a3 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 42506275173 13 O3=true:=by decide +kernel
lemma Sj:a3 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647125220 13 O4=true:=by decide +kernel
lemma Sk:a3 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 165311790856484 13 O5=true:=by decide +kernel
lemma o9:(((N [(0,34),(5,30),(4,35),(5,10),(4,6),(0,11)] 52613352561 52613352561 (B 2015) (B 3070)&&N [(11,35),(9,32),(7,30),(5,17),(3,14),(1,12)] 39728599040 2730 F F)&&(N [(12,17),(5,30),(2,32),(0,35)] 39728599077 39728599077 (B 3999) (B 2046)&&N [(10,5),(5,17),(5,9),(4,3),(3,16)] 199728 3640 F F))&&((N [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] 52613553216 203889 (B 3071) (B 3071)&&N [(10,11),(11,15),(10,14),(9,12),(0,4),(2,5),(0,3)] 53261 3640 F F)&&(N [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(0,10),(3,8),(0,6),(3,5),(2,9),(0,4)] 216372 54093 F F&&N [(4,3),(3,16),(4,14),(4,9),(3,11),(5,12),(4,8),(3,6)] 87360 3640 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((N [(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] 203889 87381 F F&&N [(15,17),(3,11),(3,9),(3,5),(2,8),(0,6)] 153957 54093 F F)&&(N [(11,9),(11,4),(10,17),(9,14),(4,5),(5,12),(4,8),(3,6)] 153920 3640 F F&&N [(10,11),(11,9),(11,4),(10,5),(9,17),(5,16),(4,12),(3,6)] 203840 3640 F F))&&((N [(5,4),(4,3),(3,17),(3,9),(5,16),(4,14),(3,8)] 216320 3640 F F&&N [(0,5),(12,17),(6,11),(5,35),(4,34),(2,32),(0,30)] 56908537152 220533 F F)&&(N [(7,8),(1,2)] 2860 2730 F F&&N [(14,17),(17,15),(17,8),(15,35),(14,11),(8,9),(11,32),(9,30),(8,12),(2,5),(0,3)] 39728599077 183084 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((N [(7,9),(11,35),(9,32),(7,30),(2,1),(1,0),(0,3)] 39728447525 2730 F F&&N [(6,11),(5,30),(2,32),(0,35)] 39728449893 39728449893 (B 4063) (B 4094))&&(N [(4,3),(3,16),(4,14),(4,9),(3,11),(5,12),(4,8),(3,6)] 87360 3640 F F&&N [(0,4),(4,2),(2,12),(12,35),(0,6),(6,34),(4,32),(2,17),(0,11)] 55834791168 87381 F F))&&((N [(6,8),(6,9),(8,12),(12,35),(12,15),(9,32),(8,2),(6,3),(3,30),(2,17),(0,11)] 39728601408 54093 F F&&N [(6,8),(8,34),(6,3),(0,2),(0,12),(9,32),(8,15),(6,14),(3,30),(2,16),(0,10)] 22548665664 54093 F F)&&(N [(11,16),(9,5),(9,1),(7,15),(1,3),(5,12),(3,10),(1,6)] 104000 2730 F F&&N [(3,15),(15,34),(4,16),(3,10),(10,32),(9,30),(4,14),(4,0),(3,2),(2,12),(0,6)] 22548664341 104025 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((N [(16,4),(16,10),(4,15),(16,3),(15,35),(3,9),(10,34),(9,30),(4,17),(3,12),(4,0),(3,5),(0,6)] 52613550129 104025 F F&&N [(16,4),(16,12),(16,0),(4,35),(12,34),(10,32),(0,17),(6,14),(4,15),(4,3),(3,5),(0,9),(0,2)] 55834787892 104025 F F)&&(N [(17,32),(14,35),(12,30),(2,5)] 39728599077 39728599077 (B 3838) (B 2046)&&N [(7,11),(7,9),(11,17),(9,14),(7,12),(1,2),(2,5),(1,0),(0,3)] 151589 2730 F F))&&((N [(9,10),(7,8),(3,4),(1,2)] 3380 2730 F F&&N [(11,14),(5,12),(5,8),(8,10),(5,4),(5,6),(4,2),(2,9),(0,3)] 20805 3640 F F)&&(N [(0,5),(12,17),(6,11),(5,35),(2,32),(0,30)] 39728601408 153957 (B 3839) (B 3839)&&N [(4,0),(0,10),(4,6),(4,11),(10,35),(11,16),(10,12),(0,17),(6,34),(5,32),(4,14),(0,8)] 55834791168 203889 (B 2047) (B 3071))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((N [(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] 203889 87381 F F&&N [(34,35),(5,10),(4,11),(0,6)] 52613352561 52613352561 (B 2047) (B 3071))&&(N [(4,0),(4,2),(2,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(6,14),(4,30),(2,17),(0,11)] 52613553216 87381 F F&&((B 3039)).all (fun a=>((B 3071)).contains a)))&&((((B 4063)).all (fun a=>a==17452565520||((B 3039)).contains a)&&((B 4063)).all (fun a=>a==1090785345||((B 3999)).contains a))&&(((B 4063)).all (fun a=>a==34905131040||((B 2015)).contains a)&&((B 3839)).all (fun a=>a==258048||((B 3835)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((((B 3839)).all (fun a=>a==63||((B 3838)).contains a)&&((B 2047)).all (fun a=>a==63||((B 2046)).contains a))&&((F).all (fun a=>a==17452565520||((B 3071)).contains a)&&(F).all (fun a=>a==34905131040||((B 2047)).contains a)))&&(((F).all (fun a=>a==4363141380||((B 3839)).contains a)&&(F).all (fun a=>a==67645734912||((B 4063)).contains a))&&(N [(11,14),(5,12),(5,8),(8,10),(5,4),(5,6),(4,2),(2,9),(0,3)] 20805 3640 F F&&N [(6,9),(12,15),(9,33),(8,32),(6,30),(0,3)] 13958696973 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((N [(26,24),(27,34),(26,16),(24,4),(16,8),(8,32),(8,2),(9,30),(8,12),(4,0),(4,6),(0,33),(2,15),(0,3)] 218157901 31138631709 F F&&N [(4,3),(0,27),(3,12),(0,16),(3,15),(12,26),(4,25),(0,14),(3,13),(4,2),(3,6),(2,10),(0,9),(0,1)] 234938382 104025 F F)&&(N [(4,3),(3,0),(0,26),(4,25),(0,16),(4,15),(3,24),(0,14),(3,10),(0,9),(4,13),(3,8),(0,7)] 117469632 104025 F F&&N [(6,9),(24,27),(12,15),(9,33),(8,32),(7,31),(6,30),(0,3)] 16357847055 251720655 F F))&&((N [(33,35),(17,5),(27,34),(17,16),(16,4),(17,26),(16,24),(5,32),(4,30),(2,12),(5,15),(4,9),(2,8),(0,6)] 14176801600 56908533813 F F&&N [(4,3),(4,0),(3,28),(3,15),(0,25),(0,9),(4,24),(3,13),(0,7)] 318846144 104025 F F)&&(N [(16,13),(16,12),(13,33),(13,28),(12,25),(25,32),(16,30),(13,27),(12,26),(9,10),(7,8),(3,4),(1,2)] 14176748365 318846163 (B 4079) (B 4079)&&N [(16,13),(13,12),(12,33),(12,28),(16,31),(13,30),(12,27),(9,10),(3,4)] 11995710155 318846163 (B 4079) (B 4079))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((N [(4,0),(4,3),(16,33),(15,10),(3,6),(0,9),(12,32),(10,31),(9,27),(6,26),(4,25),(3,14),(0,13)] 15267323904 104025 F F&&N [(4,3),(3,0),(16,33),(15,31),(12,30),(0,27),(0,10),(0,9),(4,25),(3,24),(0,7)] 11995710144 104025 F F)&&(N [(33,35),(27,29),(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] 42530404839 16357848015 (B 4079) (B 4079)&&N [(4,3),(4,0),(3,26),(0,25),(3,16),(0,15),(4,24),(3,14),(0,13),(4,2),(3,1),(2,10),(1,9),(0,6)] 117469191 104025 F F))&&((N [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] 855850227 385971671 F F&&N [(4,2),(2,28),(28,24),(24,35),(24,26),(1,10),(0,6),(6,34),(10,8),(0,16),(10,12),(8,31),(7,13),(6,14),(4,30),(2,29),(1,17),(0,11)] 55616683200 385971671 F F)&&(N [(0,1),(4,28),(28,24),(24,35),(1,10),(0,6),(10,34),(0,16),(10,12),(7,13),(6,31),(4,29),(1,17),(0,11)] 54526160000 318846163 (B 4079) (B 4079)&&N [(16,13),(13,12),(12,28),(28,35),(16,31),(13,30),(12,29),(4,11),(4,10),(4,5),(1,7),(0,6)] 38168168675 318846163 (B 4079) (B 4079))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((N [(16,35),(15,31),(12,30),(4,29),(3,25),(0,24),(4,10),(4,5),(3,1),(1,9),(0,6)] 38168166435 104025 F F&&N [(4,0),(0,28),(28,24),(24,35),(4,34),(1,31),(0,29),(4,16),(0,12),(1,13),(4,11),(0,10),(4,6),(1,7),(0,5)] 54525955250 318846163 (B 4079) (B 4079))&&(N [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] 822287473 352408917 F F&&N [(0,3),(4,29),(3,27),(0,25),(4,16),(4,11),(0,12),(3,15),(3,7),(4,10),(4,5),(3,6),(0,9),(0,1)] 704645802 104025 F F))&&((N [(33,34),(31,32),(27,28),(25,26),(9,10),(7,8),(3,4),(1,2)] 57797512565 46892321515 F F&&N [(29,34),(17,32),(16,26),(5,30),(4,24),(2,12)] 40349356069 56908533813 F F)&&(N [(0,35),(0,29),(29,4),(4,34),(4,2),(16,26),(2,24),(12,32),(2,15),(0,33),(4,17),(3,11),(2,8),(0,6)] 40349358400 31138631709 F F&&N [(0,28),(28,30),(30,12),(28,4),(12,34),(4,16),(16,3),(12,26),(0,33),(12,15),(3,2),(2,32),(0,14),(4,24),(3,10),(2,8),(0,6)] 22900987200 31138631709 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((N [(24,17),(29,34),(26,16),(24,4),(17,32),(16,11),(11,33),(8,15),(4,3),(3,30),(4,6),(3,5),(2,12)] 620910949 31138631709 F F&&N [(29,26),(28,17),(29,16),(28,4),(26,34),(17,15),(16,3),(15,11),(11,33),(4,10),(11,14),(10,2),(3,32),(4,12),(4,0),(3,8),(2,30),(0,5)] 872631604 31138631709 F F)&&(N [(0,4),(4,2),(2,12),(12,35),(0,6),(6,34),(4,32),(2,17),(0,11)] 55834791168 87381 F F&&N [(4,0),(4,2),(2,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(6,14),(4,30),(2,17),(0,11)] 52613553216 87381 F F))&&((N [(27,29),(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] 654473703 251720655 F F&&N [(26,29),(26,27),(24,28),(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] 906194358 251720655 F F)&&(N [(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] 162279 62415 F F&&N [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] 224694 62415 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m6:(((N [(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] 212211 95703 F F&&N [(4,0),(0,29),(4,28),(3,25),(0,16),(3,12),(0,11),(4,15),(4,7),(3,10),(4,6),(3,5),(0,9),(0,1)] 838864050 104025 F F)&&(N [(3,12),(0,29),(4,26),(0,16),(4,15),(12,25),(4,6),(3,17),(0,14),(3,10),(0,9),(6,13),(4,11),(3,8),(0,7)] 637692288 104025 F F&&N [(0,5),(24,29),(12,17),(6,11),(5,35),(4,34),(2,32),(1,31),(0,30)] 59978776000 922975735 F F))&&((N [(6,9),(9,7),(6,8),(7,24),(24,34),(24,27),(24,26),(7,0),(8,32),(6,3),(7,1),(0,2),(0,12),(9,31),(8,15),(7,13),(6,14),(3,30),(2,28),(1,16),(0,10)] 25082033600 251720655 F F&&N [(16,13),(13,12),(12,25),(25,34),(16,32),(13,30),(12,26),(7,8),(1,2)] 22900901205 318846163 (B 4079) (B 4079))&&(N [(16,34),(13,31),(12,30)] 20719862995 318846163 (B 4079) (B 4079)&&N [(0,35),(24,29),(12,17),(6,11),(0,30),(4,34),(2,32),(1,31),(0,5)] 58888252854 25082033623 (B 4079) (B 4079))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m7:(((N [(5,10),(11,33),(10,30),(5,21),(4,18),(3,6)] 9666036288 3640 F F&&N [(3,34),(21,22),(18,23),(9,10),(6,11),(5,30),(3,33),(3,4),(0,35)] 52626197617 44034165353 (B 2037) (B 4021))&&(N [(10,4),(4,11),(11,20),(10,18),(4,14),(5,12),(4,2),(2,9),(0,3)] 1331205 3640 F F&&N [(9,7),(7,11),(3,1),(1,5),(11,22),(9,21),(7,18),(5,16),(3,15),(1,12)] 6656000 2730 F F))&&((N [(9,21),(8,20),(6,18)] 3461133 54093 F F&&((B 4023)).all (fun a=>((B 4087)).contains a))&&(N [(0,3),(4,2),(3,35),(2,34),(0,33),(4,32),(12,17),(4,18),(3,22),(2,21),(0,20),(4,11),(3,10),(2,9),(0,8)] 64424759040 7720989 (B 2037) (B 4023)&&N [(11,23),(10,22),(9,20),(5,17),(4,16),(3,14)] 13844480 3640 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m8:(((N [(20,21),(2,15),(5,17),(4,16),(2,14),(2,3)] 14909496 13844532 (B 4087) (B 4087)&&N [(17,8),(15,9),(14,11),(11,23),(9,21),(8,20),(2,5)] 11714604 183084 F F)&&(N [(7,9),(1,3),(11,23),(10,22),(9,21),(7,20),(5,17),(4,16),(3,15),(1,14)] 15974400 3770 F F&&N [(11,23),(10,22),(9,21),(7,20),(1,2)] 15728700 3770 F F))&&((N [(11,23),(10,22),(9,21),(8,20)] 249660 15974460 (B 4085) (B 4087)&&N [(18,23),(6,11),(5,30),(3,33),(0,35)] 44034165353 44034165353 (B 2037) (B 4021))&&(N [(5,10),(4,11),(3,9),(11,23),(10,22),(9,18),(5,17),(4,16),(3,12)] 13045760 3640 F F&&N [(0,35),(4,34),(5,30),(12,17),(5,18),(4,22),(0,23),(5,11),(4,10),(0,6)] 52613553216 13045809 (B 4085) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((N [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] 52613553216 203889 (B 3061) (B 3061)&&N [(9,7),(7,11),(3,1),(1,5),(11,22),(9,19),(7,18),(5,16),(3,13),(1,12)] 5058560 2730 F F)&&(N [(16,33),(13,31),(12,30),(16,9),(13,7),(12,6),(9,22),(7,19),(6,18),(3,4)] 11811160779 5058579 (B 4085) (B 4087)&&N [(16,4),(15,3),(12,0),(4,33),(3,31),(0,30),(16,27),(15,25),(12,24),(4,22),(3,21),(0,18),(4,9),(3,7),(0,6)] 11995710144 6656025 (B 4085) (B 4087)))&&((((B 3573)).all (fun a=>((B 4085)).contains a)&&((B 3573)).all (fun a=>((B 4085)).contains a))&&(N [(0,35),(3,34),(24,27),(27,29),(24,28),(6,9),(9,11),(6,10),(3,30),(0,33),(3,5),(1,31),(0,4)] 54525955250 11995710155 (B 3061) (B 3573)&&N [(0,3),(3,35),(3,1),(0,34),(24,27),(27,29),(24,28),(0,30),(1,33),(3,31),(1,6),(0,9),(9,17),(6,16),(3,13),(1,11),(0,10)] 54526160000 11995710155 (B 3061) (B 3573))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((N [(28,16),(28,13),(28,27),(27,12),(16,33),(13,31),(12,30),(9,10),(3,4)] 318846163 11995710155 (B 3061) (B 3573)&&N [(33,34),(27,28),(9,10),(3,4)] 20719862995 11995710155 (B 3061) (B 3573))&&(N [(10,22),(7,19),(6,18)] 79059 5058579 (B 4085) (B 4087)&&N [(11,23),(9,22),(7,19),(3,4)] 13107250 2730 F F))&&((N [(11,23),(10,22),(7,19)] 208050 13312050 (B 4085) (B 4087)&&((B 3061)).all (fun a=>((B 4085)).contains a))&&(((B 3061)).all (fun a=>((B 4085)).contains a)&&N [(3,15),(15,12),(12,35),(0,33),(2,32),(3,17),(0,9),(3,6),(2,8),(0,5)] 47244820524 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((N [(4,3),(4,5),(5,10),(4,9),(3,11),(11,35),(10,33),(9,32),(5,17),(4,15),(3,14)] 47244820480 3640 F F&&N [(23,11),(11,33),(9,21),(6,3),(5,30),(3,18)] 44023417449 44034162729 (B 3583) (B 4087))&&(N [(14,17),(17,33),(15,8),(14,11),(11,32),(9,2),(8,5),(2,3),(5,30),(3,12),(2,6)] 13958697792 183084 F F&&N [(17,11),(17,13),(11,9),(15,19),(13,6),(6,1),(11,16),(9,22),(6,4),(4,12),(4,5),(1,18),(1,3)] 170601 5058579 (B 3583) (B 4087)))&&((N [(18,12),(0,35),(12,33),(18,30),(0,1),(0,17),(12,19),(12,15),(12,13),(1,22),(0,16),(4,11),(1,9),(0,6)] 44023585344 5058579 (B 3583) (B 4087)&&N [(0,3),(3,2),(2,12),(12,35),(0,6),(6,33),(3,32),(2,17),(0,11)] 47244823296 54093 F F)&&(N [(9,17),(3,5),(5,14),(5,7),(3,8),(1,2)] 149796 2730 F F&&N [(3,5),(5,33),(5,29),(5,26),(3,32),(2,11),(3,8),(11,30),(9,15),(8,17),(2,14),(5,24),(3,12),(2,6)] 14176801600 738380588 (B 3567) (B 3567))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((N [(27,4),(4,34),(16,26),(12,32),(4,24),(2,15),(0,33)] 14176800781 31138631709 F F&&((B 3567)).all (fun a=>((B 4079)).contains a))&&(N [(15,11),(15,10),(15,2),(2,9),(11,23),(10,22),(9,20),(5,17),(4,16),(2,14),(2,3)] 233016 13844532 (B 4085) (B 4087)&&N [(10,22),(9,21),(6,18)] 104025 6656025 (B 4085) (B 4087)))&&((((B 3573)).all (fun a=>((B 4085)).contains a)&&((B 3573)).all (fun a=>((B 3583)).contains a))&&(((B 3573)).all (fun a=>((B 4085)).contains a)&&N [(7,11),(11,17),(9,15),(7,14),(1,5),(1,2)] 180268 2730 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((N [(3,33),(3,17),(2,32),(2,11),(5,30),(3,12),(2,6)] 13958697792 183084 (B 3573) (B 3573)&&N [(7,11),(11,15),(9,1),(1,5),(7,14),(1,3),(5,12),(3,8),(1,6)] 54080 2730 F F)&&(N [(0,4),(4,3),(3,2),(2,12),(12,35),(0,6),(6,34),(4,33),(3,32),(2,17),(0,11)] 64424759040 120669 (B 3573) (B 3573)&&((B 3573)).all (fun a=>((B 3583)).contains a)))&&((N [(16,14),(16,17),(14,34),(20,21),(14,23),(17,33),(16,4),(15,2),(14,3),(2,5),(5,32),(4,30),(3,18),(2,12)] 31146233856 15974460 (B 4085) (B 4087)&&N [(0,1),(1,35),(4,33),(0,31),(0,11),(1,9),(4,7),(11,18),(9,22),(7,19),(4,12),(4,5),(0,16),(1,13),(0,3)] 45097159338 5058579 (B 4085) (B 4087))&&(((B 3957)).all (fun a=>((B 4085)).contains a)&&((B 3957)).all (fun a=>((B 4085)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((N [(33,34),(31,32),(9,10),(7,8),(3,4),(1,2)] 56908320117 46170901227 (B 3829) (B 3957)&&N [(31,32),(7,8),(1,2)] 48318385005 46170901227 (B 3829) (B 3957))&&(N [(7,9),(11,35),(9,31),(7,30),(0,3)] 37580963875 2730 F F&&N [(6,34),(11,35),(6,30),(7,31),(6,10),(0,4)] 53687094450 37580966115 (B 3966) (B 3966)))&&((N [(7,9),(11,14),(9,13),(7,12),(2,5),(0,3)] 28679 2730 F F&&N [(33,34),(9,10),(3,4)] 54760836339 46170901227 (B 3967) (B 3967))&&(N [(4,0),(4,1),(1,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(7,13),(6,14),(4,31),(2,30),(1,17),(0,11)] 54761045184 95703 F F&&N [(7,11),(11,32),(1,30),(7,14),(5,12),(1,2),(2,9),(1,0),(0,3)] 5368729605 2730 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((N [(30,32),(2,12),(1,13),(0,14),(2,8),(1,7),(0,6)] 7516221888 7516221447 (B 3963) (B 3966)&&N [(7,8),(7,0),(6,34),(7,1),(0,2),(0,12),(8,31),(7,13),(6,14),(2,30),(1,16),(0,10)] 20401173696 29127 F F)&&(N [(6,8),(8,7),(7,12),(12,35),(8,2),(7,1),(6,32),(2,31),(1,17),(0,11)] 40802347392 29127 (B 3963) (B 3963)&&N [(17,11),(11,5),(5,4),(17,12),(12,2),(11,6),(6,1),(5,30),(4,34),(2,32),(1,31)] 224694 24696157632 (B 3963) (B 3963)))&&((N [(30,32),(4,16),(2,12),(1,13),(0,14)] 24696156183 24696156183 (B 3963) (B 3966)&&N [(0,34),(5,30),(1,31),(4,35),(5,10),(4,6),(1,7),(0,11)] 54760836339 54760836339 (B 3935) (B 3966))&&(N [(0,5),(12,17),(6,11),(5,35),(4,34),(2,32),(1,31),(0,30)] 59056029120 228855 F F&&N [(0,4),(4,2),(2,1),(1,12),(12,35),(0,6),(6,34),(4,32),(2,31),(1,17),(0,11)] 57982283136 95703 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((N [(6,7),(8,9),(7,12),(12,35),(12,15),(9,32),(8,2),(7,1),(6,3),(3,31),(2,30),(1,17),(0,11)] 41876093376 62415 F F&&N [(6,7),(7,8),(7,0),(8,34),(6,3),(7,1),(0,2),(0,12),(9,32),(8,15),(7,13),(6,14),(3,31),(2,30),(1,16),(0,10)] 24696157632 62415 F F)&&(((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3963)).all (fun a=>a==34905131040||((B 1915)).contains a)))&&((((B 3967)).all (fun a=>a==67645734912||((B 3935)).contains a)&&((B 3967)).all (fun a=>a==258048||((B 3963)).contains a))&&(((B 3967)).all (fun a=>a==4363141380||((B 3711)).contains a)&&((B 3967)).all (fun a=>a==63||((B 3966)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((N [(11,23),(9,20),(7,19),(5,17),(3,14),(1,13)] 10117120 2730 F F&&N [(11,23),(10,22),(8,20),(7,19)] 224694 14377014 (B 4085) (B 4087))&&(N [(15,11),(15,10),(15,9),(15,2),(2,7),(11,23),(10,22),(9,20),(7,19),(5,17),(4,16),(2,14),(2,3),(1,13)] 241338 14377014 (B 4085) (B 4087)&&N [(15,11),(15,9),(15,2),(2,7),(11,23),(9,20),(7,19),(5,17),(2,14),(2,3),(1,13)] 174762 10117158 (B 4085) (B 4087)))&&((N [(11,23),(8,20),(7,19)] 158118 10117158 (B 4085) (B 4087)&&N [(14,15),(16,13),(13,17),(14,10),(13,8),(16,9),(14,7),(15,11),(17,34),(16,4),(15,2),(14,3),(13,1),(1,5),(11,33),(10,32),(9,31),(8,30),(7,22),(5,21),(4,20),(3,19),(2,18),(1,12)] 33294249984 257982 (B 4085) (B 4085))&&(N [(33,34),(27,28),(9,10),(3,4)] 55616474355 46892321515 (B 3957) (B 3957)&&N [(4,1),(4,12),(3,15),(2,13),(1,14),(0,10),(16,6),(15,9),(14,35),(13,7),(12,8),(10,34),(9,33),(8,31),(7,30),(6,23),(4,22),(3,21),(2,19),(1,18),(0,17)] 63366475776 128991 (B 3967) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((N [(11,23),(9,21),(7,19),(6,18)] 46182170667 46170901227 (B 3967) (B 3967)&&N [(33,34),(11,23),(9,22),(7,19),(6,18),(3,4)] 54774202419 46170901227 (B 3967) (B 3967))&&(N [(10,22),(9,21),(8,20),(7,19),(6,18)] 8253471 128991 (B 3967) (B 3967)&&N [(17,32),(11,33),(8,15),(5,30),(3,6),(2,12)] 48318569325 48318569325 (B 4085) (B 3583)))&&((N [(33,34),(21,22),(9,10),(3,4)] 52626197617 44034165353 (B 4021) (B 4021)&&N [(16,14),(14,15),(16,17),(15,34),(17,33),(14,32),(16,30),(17,12),(16,4),(15,2),(14,3),(12,5),(5,22),(4,20),(3,21),(2,23),(5,10),(4,9),(3,8),(2,6)] 31138633536 15974460 (B 4085) (B 4087))&&(N [(11,23),(10,22),(6,18)] 203889 13045809 (B 4085) (B 4087)&&N [(33,34),(11,23),(10,21),(6,18),(3,4)] 52613352561 44034162729 (B 4085) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((N [(11,23),(10,22),(6,18)] 52626395185 52613553265 (B 4085) (B 4085)&&((B 2031)).all (fun a=>((B 4079)).contains a))&&(((B 2037)).all (fun a=>((B 4085)).contains a)&&((B 2037)).all (fun a=>((B 4085)).contains a)))&&((((B 2039)).all (fun a=>((B 4087)).contains a)&&((B 3055)).all (fun a=>((B 4079)).contains a))&&(((B 3063)).all (fun a=>((B 4087)).contains a)&&((B 3551)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((((B 3575)).all (fun a=>((B 4087)).contains a)&&((B 3579)).all (fun a=>((B 3583)).contains a))&&(((B 3581)).all (fun a=>((B 3583)).contains a)&&((B 3582)).all (fun a=>((B 3583)).contains a)))&&((((B 3823)).all (fun a=>((B 4079)).contains a)&&((B 3829)).all (fun a=>((B 4085)).contains a))&&(((B 3829)).all (fun a=>((B 4087)).contains a)&&((B 3831)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((((B 3935)).all (fun a=>((B 3967)).contains a)&&((B 3951)).all (fun a=>((B 4079)).contains a))&&(((B 3957)).all (fun a=>((B 4085)).contains a)&&((B 3957)).all (fun a=>((B 4085)).contains a)))&&((((B 3957)).all (fun a=>((B 3967)).contains a)&&((B 3957)).all (fun a=>((B 4085)).contains a))&&(((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))&&(((B 3959)).all (fun a=>((B 4087)).contains a)&&((B 3959)).all (fun a=>((B 4087)).contains a)))&&((((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3965)).all (fun a=>((B 3967)).contains a))&&(((B 3966)).all (fun a=>((B 3967)).contains a)&&((B 4015)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u3:((((B 4021)).all (fun a=>((B 4085)).contains a)&&(((B 4021)).all (fun a=>((B 4085)).contains a)&&((B 4021)).all (fun a=>((B 4023)).contains a)))&&(((B 4021)).all (fun a=>((B 4087)).contains a)&&(((B 4085)).all (fun a=>((B 4087)).contains a)&&!g1 7524235174 z7)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rO:b9.all (rJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rP:q5.all (rK 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rQ:rT.all (rL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rR:rU.all (rM 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rS:rV.all (rN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nH:oK.all (mE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nI:oL.all (mF 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nJ:oM.all (mG 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nK:oN.all (mH 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nL:oO.all (mI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nM:oP.all (mJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nN:oQ.all (mK 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nO:oR.all (mL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nP:oS.all (mM 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nQ:oT.all (mN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nR:oU.all (mO 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nS:oV.all (mP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nT:oW.all (mQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nU:oX.all (mR 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:oY.all (mS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:oZ.all (mT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nX:pA.all (mU 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:Ub.all (Sw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:Uc.all (Sx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tv:Ud.all (Sy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tw:Ue.all (Sz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tx:Uf.all (Ta 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ty:Ug.all (Tb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tz:Uh.all (Tc 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:Ov.all (Nv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:Ow.all (Nw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:Ox.all (Nx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:N8=j2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:(j2.take 1).all (i3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lj:((j2.drop 1).take 3).all (i3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:((j2.drop 4).take 3).all (i3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:(j2.drop 7).all (fun s=>!g1 5368845604 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ei:(z4.take 33).all (i3 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:(z4.drop 33).all (i3 8)=true:=by decide +kernel
lemma Ko:z4.all (i3 8)=true:=j8 z4 (i3 8) 33 Ei Ej
lemma Ll:(j2.drop 7).all (i3 9)=true:=t8 56908537205 5368845604 51539691601 0xffffffffffffffff 142971416741920 6 (j2.drop 7) Lc Ko
lemma Na:j2.all (i3 9)=true:=j8 j2 (i3 9) 1 Li (f5 j2 (i3 9) 1 3 Lj (f5 j2 (i3 9) 4 3 Lk Ll))
lemma Oo:N8.all (i3 9)=true:=q9 Mi Na
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nY:pB.all (mV 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nZ:pC.all (mW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:pD.all (mX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oB:pE.all (mY 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:pF.all (mZ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:pG.all (nA 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oE:pH.all (nB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oF:pI.all (nC 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oG:pJ.all (nD 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oH:pK.all (nE 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oI:pL.all (nF 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oJ:pM.all (nG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:eJ.all (aU 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:eK.all (aV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:eL.all (aW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:V5=x2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Te:(x2.take 4).all (w9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tf:(x2.drop 4).all (w9 9)=true:=by decide +kernel
lemma Xn:x2.all (w9 9)=true:=j8 x2 (w9 9) 4 Te Tf
lemma cQ:V5.all (w9 9)=true:=q9 Xf Xn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:V6=l8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tg:(l8.take 3).all (l7 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:((l8.drop 3).take 1).all (l7 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ti:((l8.drop 4).take 1).all (l7 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tj:(l8.drop 5).all (l7 11)=true:=by decide +kernel
lemma Xo:l8.all (l7 11)=true:=j8 l8 (l7 11) 3 Tg (f5 l8 (l7 11) 3 1 Th (f5 l8 (l7 11) 4 1 Ti Tj))
lemma cR:V6.all (l7 11)=true:=q9 Xg Xo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cS:eM.all (aX 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:eN.all (aY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:eO.all (aZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:eP.all (bA 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cW:eQ.all (bB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:eR.all (bC 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:eS.all (bD 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:eT.all (bE 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:eU.all (bF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:eV.all (bG 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:eW.all (bH 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:eX.all (bI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:V7=x3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:x3.all (fun s=>!g1 3221370018 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:(A3.take 6).all (u8 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:(A3.drop 6).all (u8 10)=true:=by decide +kernel
lemma Xl:A3.all (u8 10)=true:=j8 A3 (u8 10) 6 Nz Oa
lemma Xp:x3.all (u8 11)=true:=t8 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 142971416741920 8 x3 cL Xl
lemma dE:V7.all (u8 11)=true:=q9 Xh Xp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:eY.all (bJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dG:eZ.all (bK 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:V8=x4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:(x4.take 2).all (x0 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tl:(x4.drop 2).all (x0 9)=true:=by decide +kernel
lemma Xq:x4.all (x0 9)=true:=j8 x4 (x0 9) 2 Tk Tl
lemma dH:V8.all (x0 9)=true:=q9 Xi Xq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:fA.all (bL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:fB.all (bM 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:fC.all (bN 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:fD.all (bO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:fE.all (bP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:fF.all (bQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:V9=x5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:x5.all (fun s=>!g1 5368878884 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:(A4.take 3).all (u9 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:(A4.drop 3).all (u9 10)=true:=by decide +kernel
lemma Xm:A4.all (u9 10)=true:=j8 A4 (u9 10) 3 Ob Oc
lemma Xr:x5.all (u9 11)=true:=t8 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 2233928386592 8 x5 cM Xm
lemma dO:V9.all (u9 11)=true:=q9 Xj Xr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dP:fG.all (bR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:fH.all (bS 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:fI.all (bT 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:fJ.all (bU 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:fK.all (bV 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dU:fL.all (bW 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:fM.all (bX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dW:fN.all (bY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dX:fO.all (bZ 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dY:fP.all (cA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dZ:fQ.all (cB 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eA:fR.all (cC 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eB:fS.all (cD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:Op.all (Nq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:Oq.all (Nr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:Os.all (Ns 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:Ot.all (Nt 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:Ou.all (Nu 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:N7=q1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:(q1.take 1).all (l4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:(q1.drop 1).all (fun s=>!g1 7516337574 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:(z3.take 18).all (l4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:(z3.drop 18).all (l4 9)=true:=by decide +kernel
lemma Kn:z3.all (l4 9)=true:=j8 z3 (l4 9) 18 Eg Eh
lemma Lh:(q1.drop 1).all (l4 10)=true:=t8 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 2233928386592 7 (q1.drop 1) Lb Kn
lemma Mz:q1.all (l4 10)=true:=j8 q1 (l4 10) 1 Lg Lh
lemma Ok:N7.all (l4 10)=true:=q9 Mh Mz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eC:fT.all (cE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eD:fU.all (cF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:fV.all (cG 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eF:fW.all (cH 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:fX.all (cI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eH:fY.all (cJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eI:fZ.all (cK 8)=true:=by decide +kernel
lemma Tn:(let inpw:=Pv;if Z 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647383333 13 inpw then !T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 647383333 (X inpw)) inpw else true)=true:=by decide +kernel
lemma To:(let inpw:=Pw;if Z 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9586980 13 inpw then !T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9586980 (X inpw)) inpw else true)=true:=by decide +kernel
lemma Tp:(let inpw:=Px;if Z 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40342010083 13 inpw then !T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 13 0 (Nat.sub 40342010083 (X inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:(let inpw:=Py;if Z 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 42506275173 13 inpw then !T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 13 0 (Nat.sub 42506275173 (X inpw)) inpw else true)=true:=by decide +kernel
lemma Tr:(let inpw:=Pz;if Z 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 647125220 13 inpw then !T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 647125220 (X inpw)) inpw else true)=true:=by decide +kernel
lemma Mn:(e0.take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:((e0.drop 1).take 1).all (fun s=>!g1 7524235174 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ea:(j5.take 8).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:((j5.drop 8).take 8).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:((j5.drop 16).take 8).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:((j5.drop 24).take 8).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:((j5.drop 32).take 8).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:(j5.drop 40).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Mo:((e0.drop 1).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=t8 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 9 ((e0.drop 1).take 1) Kk (j8 j5 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws) 8 Ea (f5 j5 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws) 8 8 Eb (f5 j5 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws) 16 8 Ec (f5 j5 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws) 24 8 Ed (f5 j5 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11 s.ls s.pz s.ws) 32 8 Ee Ef)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:((e0.drop 2).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:((e0.drop 3).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:((e0.drop 4).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:((e0.drop 5).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:((e0.drop 6).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:((e0.drop 7).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:((e0.drop 8).take 1).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:((e0.drop 9).take 5).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:((e0.drop 14).take 4).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:(e0.drop 18).all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Ts:e0.all (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws)=true:=j8 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 1 Mn (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 1 1 Mo (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 2 1 Mp (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 3 1 Mq (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 4 1 Mr (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 5 1 Ms (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 6 1 Mt (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 7 1 Mu (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 8 1 Mv (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 9 5 Mw (f5 e0 (fun s=>!T 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 12 s.ls s.pz s.ws) 14 4 Le Lf))))))))))
lemma s0:H 52613352561 (B 3070) 7:=a9 rE U rO
lemma s1:H 52613352561 (B 2015) 7:=V (M':=52613352561) (A':=(B 3070)) [(0,34),(5,30),(4,35),(5,10),(4,6),(0,11)] (a4 (b5 o9)) s0
lemma e2:H 2730 F 3:=a9 rF U rP
lemma rW:H 39728599040 F 3:=V (M':=2730) (A':=F) [(11,35),(9,32),(7,30),(5,17),(3,14),(1,12)] (a5 (b5 o9)) e2
lemma G1:H 39728599077 (B 2046) 7:=a9 rG (G (a2 2046 (a1 rW)) U) rQ
lemma rX:H 39728599077 (B 3999) 7:=V (M':=39728599077) (A':=(B 2046)) [(12,17),(5,30),(2,32),(0,35)] (a4 (b3 o9)) G1
lemma G2:H 3640 F 3:=a9 rH U rR
lemma rY:H 199728 F 3:=V (M':=3640) (A':=F) [(10,5),(5,17),(5,9),(4,3),(3,16)] (a5 (b3 o9)) G2
lemma G3:H 203889 (B 3071) 6:=a9 rI (G (a2 3071 (a1 rY)) U) rS
lemma rZ:H 52613553216 (B 3071) 6:=V (M':=203889) (A':=(B 3071)) [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] (a4 (b6 o9)) G3
lemma At:H 52613352561 (B 3071) 5:=a9 lB U nH
lemma Au:H 52613553265 (B 3071) 8:=f3 Nf lC (G rZ (G G3 (G At U))) nI
lemma h8:H 3640 F 3:=a9 lD U nJ
lemma Av:H 53261 F 3:=V (M':=3640) (A':=F) [(10,11),(11,15),(10,14),(9,12),(0,4),(2,5),(0,3)] (a5 (b6 o9)) h8
lemma k5:H 54093 F 5:=a9 lE (G Av U) nK
lemma F6:H 216372 F 5:=V (M':=54093) (A':=F) [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(0,10),(3,8),(0,6),(3,5),(2,9),(0,4)] (a4 (b4 o9)) k5
lemma Aw:H 87360 F 3:=V (M':=3640) (A':=F) [(4,3),(3,16),(4,14),(4,9),(3,11),(5,12),(4,8),(3,6)] (a5 (b4 o9)) h8
lemma q3:H 87381 F 5:=a9 lF (G Aw U) nL
lemma Ax:H 203889 F 5:=V (M':=87381) (A':=F) [(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] (a4 (b5 p0)) q3
lemma F7:H 153957 F 5:=V (M':=54093) (A':=F) [(15,17),(3,11),(3,9),(3,5),(2,8),(0,6)] (a5 (b5 p0)) k5
lemma pN:H 153920 F 3:=V (M':=3640) (A':=F) [(11,9),(11,4),(10,17),(9,14),(4,5),(5,12),(4,8),(3,6)] (a4 (b3 p0)) h8
lemma Ay:H 203840 F 3:=V (M':=3640) (A':=F) [(10,11),(11,9),(11,4),(10,5),(9,17),(5,16),(4,12),(3,6)] (a5 (b3 p0)) h8
lemma pO:H 216320 F 3:=V (M':=3640) (A':=F) [(5,4),(4,3),(3,17),(3,9),(5,16),(4,14),(3,8)] (a4 (b6 p0)) h8
lemma v4:H 220533 F 7:=a9 lG (G F6 (G Ax (G q3 (G F7 (G pN (G Ay (G pO (G Aw U)))))))) nM
lemma A9:H 56908537152 F 7:=V (M':=220533) (A':=F) [(0,5),(12,17),(6,11),(5,35),(4,34),(2,32),(0,30)] (a5 (b6 p0)) v4
lemma k6:H 2730 F 3:=a9 lH U nN
lemma pP:H 2860 F 3:=V (M':=2730) (A':=F) [(7,8),(1,2)] (a4 (b4 p0)) k6
lemma B0:H 183084 F 5:=a9 lI (G pP U) nO
lemma F8:H 39728599077 F 5:=V (M':=183084) (A':=F) [(14,17),(17,15),(17,8),(15,35),(14,11),(8,9),(11,32),(9,30),(8,12),(2,5),(0,3)] (a5 (b4 p0)) B0
lemma pQ:H 39728447525 F 3:=V (M':=2730) (A':=F) [(7,9),(11,35),(9,32),(7,30),(2,1),(1,0),(0,3)] (a4 (b5 p3)) e2
lemma pR:H 39728449893 (B 4094) 5:=a9 lJ (G (a2 4094 (a1 pQ)) U) nP
lemma pS:H 39728449893 (B 4063) 5:=V (M':=39728449893) (A':=(B 4094)) [(6,11),(5,30),(2,32),(0,35)] (a5 (b5 p3)) pR
lemma pT:H 87360 F 3:=V (M':=3640) (A':=F) [(4,3),(3,16),(4,14),(4,9),(3,11),(5,12),(4,8),(3,6)] (a4 (b3 p3)) G2
lemma B1:H 87381 F 5:=a9 lK (G pT U) nQ
lemma Az:H 55834791168 F 5:=V (M':=87381) (A':=F) [(0,4),(4,2),(2,12),(12,35),(0,6),(6,34),(4,32),(2,17),(0,11)] (a5 (b3 p3)) B1
lemma pU:H 39728601408 F 5:=V (M':=54093) (A':=F) [(6,8),(6,9),(8,12),(12,35),(12,15),(9,32),(8,2),(6,3),(3,30),(2,17),(0,11)] (a4 (b6 p3)) k5
lemma pV:H 22548665664 F 5:=V (M':=54093) (A':=F) [(6,8),(8,34),(6,3),(0,2),(0,12),(9,32),(8,15),(6,14),(3,30),(2,16),(0,10)] (a5 (b6 p3)) k5
lemma Ba:H 104000 F 3:=V (M':=2730) (A':=F) [(11,16),(9,5),(9,1),(7,15),(1,3),(5,12),(3,10),(1,6)] (a4 (b4 p3)) k6
lemma i5:H 104025 F 4:=a9 lL (G Ba U) nR
lemma Bb:H 22548664341 F 4:=V (M':=104025) (A':=F) [(3,15),(15,34),(4,16),(3,10),(10,32),(9,30),(4,14),(4,0),(3,2),(2,12),(0,6)] (a5 (b4 p3)) i5
lemma pW:H 52613550129 F 4:=V (M':=104025) (A':=F) [(16,4),(16,10),(4,15),(16,3),(15,35),(3,9),(10,34),(9,30),(4,17),(3,12),(4,0),(3,5),(0,6)] (a4 (b5 p4)) i5
lemma pX:H 55834787892 F 4:=V (M':=104025) (A':=F) [(16,4),(16,12),(16,0),(4,35),(12,34),(10,32),(0,17),(6,14),(4,15),(4,3),(3,5),(0,9),(0,2)] (a5 (b5 p4)) i5
lemma B2:H 56908533813 F 6:=a9 lM (G F8 (G Bb (G pW (G pX U)))) nS
lemma pY:H 39728599077 (B 3838) 7:=V (M':=39728599077) (A':=(B 2046)) [(17,32),(14,35),(12,30),(2,5)] (a4 (b3 p4)) G1
lemma pZ:H 151589 F 3:=V (M':=2730) (A':=F) [(7,11),(7,9),(11,17),(9,14),(7,12),(1,2),(2,5),(1,0),(0,3)] (a5 (b3 p4)) e2
lemma qA:H 153957 (B 3835) 7:=a9 lN (G (a2 3835 (a1 pZ)) U) nT
lemma qB:H 3380 F 3:=V (M':=2730) (A':=F) [(9,10),(7,8),(3,4),(1,2)] (a4 (b6 p4)) e2
lemma qC:H 56908320117 (B 3839) 7:=a9 lO (G (a2 3839 (a1 qB)) U) nU
lemma Bc:H 20805 F 3:=V (M':=3640) (A':=F) [(11,14),(5,12),(5,8),(8,10),(5,4),(5,6),(4,2),(2,9),(0,3)] (a5 (b6 p4)) G2
lemma Bd:H 153957 (B 3839) 6:=a9 lP (G (a2 3839 (a1 Bc)) U) nV
lemma qD:H 39728601408 (B 3839) 6:=V (M':=153957) (A':=(B 3839)) [(0,5),(12,17),(6,11),(5,35),(2,32),(0,30)] (a4 (b4 p4)) Bd
lemma qE:H 39728601445 (B 3839) 7:=a9 lQ (G Bd (G qD U)) nW
lemma qF:H 55834791168 (B 2047) 6:=V (M':=203889) (A':=(B 3071)) [(4,0),(0,10),(4,6),(4,11),(10,35),(11,16),(10,12),(0,17),(6,34),(5,32),(4,14),(0,8)] (a5 (b4 p4)) G3
lemma Be:H 203889 F 5:=V (M':=87381) (A':=F) [(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] (a4 (b5 p5)) B1
lemma qG:H 52613352561 (B 2047) 5:=V (M':=52613352561) (A':=(B 3071)) [(34,35),(5,10),(4,11),(0,6)] (a5 (b5 p5)) At
lemma Bf:H 52613553216 F 5:=V (M':=87381) (A':=F) [(4,0),(4,2),(2,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(6,14),(4,30),(2,17),(0,11)] (a4 (b3 p5)) B1
lemma qH:H 52613553265 F 6:=a9 lR (G Bf (G Be U)) nX
lemma Wn:O 56908537205 (B 2015) 9 []:=g5 Wy (G s1 U) Tt
lemma Wo:O 56908537205 (B 3999) 9 [34905131040]:=g5 Wz (G rX U) Tu
lemma Wp:O 56908537205 (B 3039) 9 [1090785345,34905131040]:=g5 Xa (G (b7 (a5 (b3 p5)) Au) U) Tv
lemma Wq:O 56908537205 (B 4063) 9 [17452565520,1090785345,34905131040]:=y3 Gv Xb (G (a2 4063 (a1 A9)) (G (a2 4063 (a1 F8)) (G pS (G (a2 4063 (a1 Az)) (G (a2 4063 (a1 pU)) (G (a2 4063 (a1 pV)) (G (a2 4063 (a1 B2)) U))))))) Tw
lemma Wr:O 56908537205 (B 4063) 9 [1090785345,34905131040]:=g6 17452565520 (a4 (b6 p5)) Wp Wq
lemma Ws:O 56908537205 (B 4063) 9 [34905131040]:=g6 1090785345 (a5 (b6 p5)) Wo Wr
lemma Wt:O 56908537205 (B 4063) 9 []:=g6 34905131040 (a4 (b4 p5)) Wn Ws
lemma Wu:O 56908537205 (B 3838) 9 [67645734912]:=g5 Xc (G pY U) Tx
lemma Wv:O 56908537205 (B 3835) 9 [63,67645734912]:=g5 Xd (G qA U) Ty
lemma Ww:O 56908537205 (B 3839) 9 [258048,63,67645734912]:=g5 Xe (G (a2 3839 (a1 A9)) (G (a2 3839 (a1 v4)) (G qC (G (a2 3839 (a1 Az)) (G (a2 3839 (a1 B1)) (G qE (G (a2 3839 (a1 F6)) U))))))) Tz
lemma Pi:O 56908537205 (B 3839) 9 [63,67645734912]:=g6 258048 (a5 (b4 p5)) Wv Ww
lemma Pj:O 56908537205 (B 3839) 9 [67645734912]:=g6 63 (a4 (b5 p6)) Wu Pi
lemma Pk:O 56908537205 (B 2046) 9 [4363141380,67645734912]:=g5 Sr (G G1 U) Ol
lemma Pl:O 56908537205 (B 2047) 9 [63,4363141380,67645734912]:=y3 Em Ss (G (a2 2047 (a1 v4)) (G qF (G (a2 2047 (a1 Be)) (G qG (G (a2 2047 (a1 F7)) (G (a2 2047 (a1 B2)) (G (a2 2047 (a1 Bf)) U))))))) Om
lemma Pm:O 56908537205 (B 2047) 9 [4363141380,67645734912]:=g6 63 (a5 (b5 p6)) Pk Pl
lemma Pn:O 56908537205 (B 3071) 9 [34905131040,4363141380,67645734912]:=g5 Su (G Au U) On
lemma Po:O 56908537205 F 9 [17452565520,34905131040,4363141380,67645734912]:=y3 En Sv (G v4 (G A9 (G F7 (G Ax (G q3 (G F8 (G F6 (G qH U)))))))) Oo
lemma Pp:O 56908537205 F 9 [34905131040,4363141380,67645734912]:=g6 17452565520 (a4 (b3 p6)) Pn Po
lemma Pq:O 56908537205 F 9 [4363141380,67645734912]:=g6 34905131040 (a5 (b3 p6)) Pm Pp
lemma Pr:O 56908537205 F 9 [67645734912]:=g6 4363141380 (a4 (b6 p6)) Pj Pq
lemma Ps:O 56908537205 F 9 []:=g6 67645734912 (a5 (b6 p6)) Wt Pr
lemma e5:H 56908537205 F 9:=y2 Ps
lemma qI:H 20805 F 3:=V (M':=3640) (A':=F) [(11,14),(5,12),(5,8),(8,10),(5,4),(5,6),(4,2),(2,9),(0,3)] (a4 (b4 p6)) h8
lemma qJ:H 29127 F 4:=a9 lS (G qI U) nY
lemma v5:H 62415 F 6:=a9 lT (G k5 (G qJ U)) nZ
lemma F9:H 13958696973 F 5:=V (M':=54093) (A':=F) [(6,9),(12,15),(9,33),(8,32),(6,30),(0,3)] (a5 (b4 p6)) k5
lemma v6:H 31138631709 F 6:=a9 lU (G F9 (G Bb U)) oA
lemma Bg:H 218157901 F 6:=V (M':=31138631709) (A':=F) [(26,24),(27,34),(26,16),(24,4),(16,8),(8,32),(8,2),(9,30),(8,12),(4,0),(4,6),(0,33),(2,15),(0,3)] (a4 (b5 p7)) v6
lemma qK:H 234938382 F 4:=V (M':=104025) (A':=F) [(4,3),(0,27),(3,12),(0,16),(3,15),(12,26),(4,25),(0,14),(3,13),(4,2),(3,6),(2,10),(0,9),(0,1)] (a5 (b5 p7)) i5
lemma G0:H 117469632 F 4:=V (M':=104025) (A':=F) [(4,3),(3,0),(0,26),(4,25),(0,16),(4,15),(3,24),(0,14),(3,10),(0,9),(4,13),(3,8),(0,7)] (a4 (b3 p7)) i5
lemma x8:H 251720655 F 7:=a9 lV (G v5 (G Bg (G qK (G G0 U)))) oB
lemma qL:H 16357847055 F 7:=V (M':=251720655) (A':=F) [(6,9),(24,27),(12,15),(9,33),(8,32),(7,31),(6,30),(0,3)] (a5 (b3 p7)) x8
lemma qM:H 14176801600 F 6:=V (M':=56908533813) (A':=F) [(33,35),(17,5),(27,34),(17,16),(16,4),(17,26),(16,24),(5,32),(4,30),(2,12),(5,15),(4,9),(2,8),(0,6)] (a4 (b6 p7)) B2
lemma Bh:H 318846144 F 4:=V (M':=104025) (A':=F) [(4,3),(4,0),(3,28),(3,15),(0,25),(0,9),(4,24),(3,13),(0,7)] (a5 (b6 p7)) i5
lemma q4:H 318846163 (B 4079) 6:=a9 lW (G (a2 4079 (a1 Bh)) U) oC
lemma Bi:H 14176748365 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,13),(16,12),(13,33),(13,28),(12,25),(25,32),(16,30),(13,27),(12,26),(9,10),(7,8),(3,4),(1,2)] (a4 (b4 p7)) q4
lemma qN:H 11995710155 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,13),(13,12),(12,33),(12,28),(16,31),(13,30),(12,27),(9,10),(3,4)] (a5 (b4 p7)) q4
lemma qO:H 15267323904 F 4:=V (M':=104025) (A':=F) [(4,0),(4,3),(16,33),(15,10),(3,6),(0,9),(12,32),(10,31),(9,27),(6,26),(4,25),(3,14),(0,13)] (a4 (b5 p8)) i5
lemma Bj:H 11995710144 F 4:=V (M':=104025) (A':=F) [(4,3),(3,0),(16,33),(15,31),(12,30),(0,27),(0,10),(0,9),(4,25),(3,24),(0,7)] (a5 (b5 p8)) i5
lemma qP:H 16357848015 (B 4079) 9:=a9 lX (G (a2 4079 (a1 qL)) (G (a2 4079 (a1 x8)) (G (a2 4079 (a1 qM)) (G Bi (G qN (G (a2 4079 (a1 G0)) (G (a2 4079 (a1 qO)) (G (a2 4079 (a1 Bj)) U)))))))) oD
lemma qQ:H 42530404839 (B 4079) 9:=V (M':=16357848015) (A':=(B 4079)) [(33,35),(27,29),(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] (a4 (b3 p8)) qP
lemma v7:H 95703 F 6:=a9 lY (G q3 U) oE
lemma B3:H 117469191 F 4:=V (M':=104025) (A':=F) [(4,3),(4,0),(3,26),(0,25),(3,16),(0,15),(4,24),(3,14),(0,13),(4,2),(3,1),(2,10),(1,9),(0,6)] (a5 (b3 p8)) i5
lemma Bk:H 352408917 F 5:=a9 lZ (G q3 U) oF
lemma x9:H 385971671 F 7:=a9 mA (G v7 (G B3 (G Bk (G Bh U)))) oG
lemma Bl:H 855850227 F 7:=V (M':=385971671) (A':=F) [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] (a4 (b6 p8)) x9
lemma qR:H 55616683200 F 7:=V (M':=385971671) (A':=F) [(4,2),(2,28),(28,24),(24,35),(24,26),(1,10),(0,6),(6,34),(10,8),(0,16),(10,12),(8,31),(7,13),(6,14),(4,30),(2,29),(1,17),(0,11)] (a5 (b6 p8)) x9
lemma Bm:H 54526160000 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(0,1),(4,28),(28,24),(24,35),(1,10),(0,6),(10,34),(0,16),(10,12),(7,13),(6,31),(4,29),(1,17),(0,11)] (a4 (b4 p8)) q4
lemma Bn:H 38168168675 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,13),(13,12),(12,28),(28,35),(16,31),(13,30),(12,29),(4,11),(4,10),(4,5),(1,7),(0,6)] (a5 (b4 p8)) q4
lemma Bo:H 38168166435 F 4:=V (M':=104025) (A':=F) [(16,35),(15,31),(12,30),(4,29),(3,25),(0,24),(4,10),(4,5),(3,1),(1,9),(0,6)] (a4 (b5 p9)) i5
lemma Bp:H 54525955250 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(4,0),(0,28),(28,24),(24,35),(4,34),(1,31),(0,29),(4,16),(0,12),(1,13),(4,11),(0,10),(4,6),(1,7),(0,5)] (a5 (b5 p9)) q4
lemma qS:H 822287473 F 5:=V (M':=352408917) (A':=F) [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] (a4 (b3 p9)) Bk
lemma qT:H 55616683251 (B 4079) 9:=f3 Ng mB (G (a2 4079 (a1 Bl)) (G (a2 4079 (a1 qR)) (G Bm (G Bn (G (a2 4079 (a1 Bo)) (G q4 (G Bp (G (a2 4079 (a1 qS)) U)))))))) oH
lemma qU:H 56908537205 F 8:=a9 mC (G v4 (G A9 U)) oI
lemma qV:H 704645802 F 4:=V (M':=104025) (A':=F) [(0,3),(4,29),(3,27),(0,25),(4,16),(4,11),(0,12),(3,15),(3,7),(4,10),(4,5),(3,6),(0,9),(0,1)] (a5 (b3 p9)) i5
lemma Bq:H 46892321515 F 7:=a9 mD (G Bj (G Bo (G qV U))) oJ
lemma Br:H 57797512565 F 7:=V (M':=46892321515) (A':=F) [(33,34),(31,32),(27,28),(25,26),(9,10),(7,8),(3,4),(1,2)] (a4 (b6 p9)) Bq
lemma Bs:H 40349356069 F 6:=V (M':=56908533813) (A':=F) [(29,34),(17,32),(16,26),(5,30),(4,24),(2,12)] (a5 (b6 p9)) B2
lemma Bt:H 40349358400 F 6:=V (M':=31138631709) (A':=F) [(0,35),(0,29),(29,4),(4,34),(4,2),(16,26),(2,24),(12,32),(2,15),(0,33),(4,17),(3,11),(2,8),(0,6)] (a4 (b4 p9)) v6
lemma qW:H 22900987200 F 6:=V (M':=31138631709) (A':=F) [(0,28),(28,30),(30,12),(28,4),(12,34),(4,16),(16,3),(12,26),(0,33),(12,15),(3,2),(2,32),(0,14),(4,24),(3,10),(2,8),(0,6)] (a5 (b4 p9)) v6
lemma Bu:H 620910949 F 6:=V (M':=31138631709) (A':=F) [(24,17),(29,34),(26,16),(24,4),(17,32),(16,11),(11,33),(8,15),(4,3),(3,30),(4,6),(3,5),(2,12)] (a4 (b5 q0)) v6
lemma Bv:H 872631604 F 6:=V (M':=31138631709) (A':=F) [(29,26),(28,17),(29,16),(28,4),(26,34),(17,15),(16,3),(15,11),(11,33),(4,10),(11,14),(10,2),(3,32),(4,12),(4,0),(3,8),(2,30),(0,5)] (a5 (b5 q0)) v6
lemma qX:H 55834791168 F 5:=V (M':=87381) (A':=F) [(0,4),(4,2),(2,12),(12,35),(0,6),(6,34),(4,32),(2,17),(0,11)] (a4 (b3 q0)) q3
lemma qY:H 52613553216 F 5:=V (M':=87381) (A':=F) [(4,0),(4,2),(2,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(6,14),(4,30),(2,17),(0,11)] (a5 (b3 q0)) q3
lemma gA:H 57797729653 F 9:=f3 Lo Yy (G qU (G Br (G Bs (G Bt (G qW (G Bu (G Bv (G qX (G q3 (G qY U)))))))))) cN
lemma gB:H 654473703 F 7:=V (M':=251720655) (A':=F) [(27,29),(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] (a4 (b6 q0)) x8
lemma gC:H 906194358 F 7:=V (M':=251720655) (A':=F) [(26,29),(26,27),(24,28),(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] (a5 (b6 q0)) x8
lemma gD:H 162279 F 6:=V (M':=62415) (A':=F) [(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] (a4 (b4 q0)) v5
lemma gE:H 224694 F 6:=V (M':=62415) (A':=F) [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] (a5 (b4 q0)) v5
lemma W0:H 212211 F 6:=V (M':=95703) (A':=F) [(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] (a4 (b5 m6)) v7
lemma E3:H 228855 F 8:=a9 Yz (G v4 (G gD (G gE (G v7 (G W0 U))))) cO
lemma gF:H 838864050 F 4:=V (M':=104025) (A':=F) [(4,0),(0,29),(4,28),(3,25),(0,16),(3,12),(0,11),(4,15),(4,7),(3,10),(4,6),(3,5),(0,9),(0,1)] (a5 (b5 m6)) i5
lemma gG:H 637692288 F 4:=V (M':=104025) (A':=F) [(3,12),(0,29),(4,26),(0,16),(4,15),(12,25),(4,6),(3,17),(0,14),(3,10),(0,9),(6,13),(4,11),(3,8),(0,7)] (a4 (b3 m6)) i5
lemma W1:H 922975735 F 9:=f3 Lp Za (G gB (G gC (G Bl (G x9 (G E3 (G gF (G B3 (G Bu (G Bv (G gG U)))))))))) cP
lemma gH:H 59978776000 F 9:=V (M':=922975735) (A':=F) [(0,5),(24,29),(12,17),(6,11),(5,35),(4,34),(2,32),(1,31),(0,30)] (a5 (b3 m6)) W1
lemma gI:H 25082033600 F 7:=V (M':=251720655) (A':=F) [(6,9),(9,7),(6,8),(7,24),(24,34),(24,27),(24,26),(7,0),(8,32),(6,3),(7,1),(0,2),(0,12),(9,31),(8,15),(7,13),(6,14),(3,30),(2,28),(1,16),(0,10)] (a4 (b6 m6)) x8
lemma W2:H 22900901205 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,13),(13,12),(12,25),(25,34),(16,32),(13,30),(12,26),(7,8),(1,2)] (a5 (b6 m6)) q4
lemma gJ:H 20719862995 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,34),(13,31),(12,30)] (a4 (b4 m6)) q4
lemma W3:H 25082033623 (B 4079) 9:=f3 Lq Zb (G (a2 4079 (a1 gI)) (G (a2 4079 (a1 x9)) (G W2 (G (a2 4079 (a1 B3)) (G gJ (G (a2 4079 (a1 G0)) U)))))) cQ
lemma gK:H 58888252854 (B 4079) 9:=V (M':=25082033623) (A':=(B 4079)) [(0,35),(24,29),(12,17),(6,11),(0,30),(4,34),(2,32),(1,31),(0,5)] (a5 (b4 m6)) W3
lemma v0:H 59978776055 (B 4079) 11:=f3 Lr Zc (G qQ (G qT (G (a2 4079 (a1 gA)) (G (a2 4079 (a1 gH)) (G (a2 4079 (a1 W1)) (G W3 (G gK (G Bn (G (a2 4079 (a1 Bs)) (G (a2 4079 (a1 x9)) (G (a2 4079 (a1 B3)) (G Bm (G Bp (G (a2 4079 (a1 Bt)) (G W2 U))))))))))))))) cR
lemma gL:H 9666036288 F 3:=V (M':=3640) (A':=F) [(5,10),(11,33),(10,30),(5,21),(4,18),(3,6)] (a4 (b5 m7)) h8
lemma E4:H 44034165353 (B 4021) 7:=a9 Zd (G (a2 4021 (a1 gL)) U) cS
lemma gM:H 52626197617 (B 2037) 7:=V (M':=44034165353) (A':=(B 4021)) [(3,34),(21,22),(18,23),(9,10),(6,11),(5,30),(3,33),(3,4),(0,35)] (a5 (b5 m7)) E4
lemma gN:H 1331205 F 3:=V (M':=3640) (A':=F) [(10,4),(4,11),(11,20),(10,18),(4,14),(5,12),(4,2),(2,9),(0,3)] (a4 (b3 m7)) h8
lemma gO:H 5591061 (B 4023) 6:=a9 Ze (G (a2 4023 (a1 gN)) U) cT
lemma gP:H 6656000 F 3:=V (M':=2730) (A':=F) [(9,7),(7,11),(3,1),(1,5),(11,22),(9,21),(7,18),(5,16),(3,15),(1,12)] (a5 (b3 m7)) k6
lemma E5:H 6656025 (B 4087) 5:=a9 Zf (G (a2 4087 (a1 gP)) U) cU
lemma gQ:H 3461133 F 5:=V (M':=54093) (A':=F) [(9,21),(8,20),(6,18)] (a4 (b6 m7)) k5
lemma E6:H 7720989 (B 4023) 8:=f3 Ls Zg (G gO (G (b7 (a5 (b6 m7)) E5) (G (a2 4023 (a1 gQ)) U))) cV
lemma gR:H 64424759040 (B 2037) 8:=V (M':=7720989) (A':=(B 4023)) [(0,3),(4,2),(3,35),(2,34),(0,33),(4,32),(12,17),(4,18),(3,22),(2,21),(0,20),(4,11),(3,10),(2,9),(0,8)] (a4 (b4 m7)) E6
lemma gS:H 13844480 F 3:=V (M':=3640) (A':=F) [(11,23),(10,22),(9,20),(5,17),(4,16),(3,14)] (a5 (b4 m7)) h8
lemma A5:H 13844532 (B 4087) 6:=a9 Zh (G (a2 4087 (a1 gS)) U) cW
lemma W4:H 14909496 (B 4087) 6:=V (M':=13844532) (A':=(B 4087)) [(20,21),(2,15),(5,17),(4,16),(2,14),(2,3)] (a4 (b5 m8)) A5
lemma gT:H 11714604 F 5:=V (M':=183084) (A':=F) [(17,8),(15,9),(14,11),(11,23),(9,21),(8,20),(2,5)] (a5 (b5 m8)) B0
lemma W5:H 3770 F 4:=a9 Zi (G h8 U) cX
lemma gU:H 15974400 F 4:=V (M':=3770) (A':=F) [(7,9),(1,3),(11,23),(10,22),(9,21),(7,20),(5,17),(4,16),(3,15),(1,14)] (a4 (b3 m8)) W5
lemma gV:H 15728700 F 4:=V (M':=3770) (A':=F) [(11,23),(10,22),(9,21),(7,20),(1,2)] (a5 (b3 m8)) W5
lemma l9:H 15974460 (B 4087) 8:=f3 Lt Zj (G W4 (G A5 (G (a2 4087 (a1 gT)) (G (a2 4087 (a1 gU)) (G (a2 4087 (a1 gV)) U))))) cY
lemma E7:H 249660 (B 4085) 8:=V (M':=15974460) (A':=(B 4087)) [(11,23),(10,22),(9,21),(8,20)] (a4 (b6 m8)) l9
lemma gW:H 44034165353 (B 2037) 7:=V (M':=44034165353) (A':=(B 4021)) [(18,23),(6,11),(5,30),(3,33),(0,35)] (a5 (b6 m8)) E4
lemma gX:H 13045760 F 3:=V (M':=3640) (A':=F) [(5,10),(4,11),(3,9),(11,23),(10,22),(9,18),(5,17),(4,16),(3,12)] (a4 (b4 m8)) h8
lemma E8:H 13045809 (B 4087) 6:=a9 Zk (G (a2 4087 (a1 gX)) U) cZ
lemma E9:H 52613553216 (B 4085) 6:=V (M':=13045809) (A':=(B 4087)) [(0,35),(4,34),(5,30),(12,17),(5,18),(4,22),(0,23),(5,11),(4,10),(0,6)] (a5 (b4 m8)) E8
lemma W6:H 203889 (B 3061) 7:=a9 Zl (G (a2 3061 (a1 Ay)) U) dA
lemma gY:H 52613553216 (B 3061) 7:=V (M':=203889) (A':=(B 3061)) [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] (a4 (b5 m9)) W6
lemma gZ:H 5058560 F 3:=V (M':=2730) (A':=F) [(9,7),(7,11),(3,1),(1,5),(11,22),(9,19),(7,18),(5,16),(3,13),(1,12)] (a5 (b5 m9)) k6
lemma x6:H 5058579 (B 4087) 5:=a9 Zm (G (a2 4087 (a1 gZ)) U) dB
lemma W7:H 11811160779 (B 4085) 5:=V (M':=5058579) (A':=(B 4087)) [(16,33),(13,31),(12,30),(16,9),(13,7),(12,6),(9,22),(7,19),(6,18),(3,4)] (a4 (b3 m9)) x6
lemma hB:H 11995710144 (B 4085) 5:=V (M':=6656025) (A':=(B 4087)) [(16,4),(15,3),(12,0),(4,33),(3,31),(0,30),(16,27),(15,25),(12,24),(4,22),(3,21),(0,18),(4,9),(3,7),(0,6)] (a5 (b3 m9)) E5
lemma A6:H 11995710155 (B 3573) 7:=a9 Zn (G (b7 (a4 (b6 m9)) W7) (G (b7 (a5 (b6 m9)) hB) U)) dC
lemma hC:H 54525955250 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(0,35),(3,34),(24,27),(27,29),(24,28),(6,9),(9,11),(6,10),(3,30),(0,33),(3,5),(1,31),(0,4)] (a4 (b4 m9)) A6
lemma hE:H 54526160000 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(0,3),(3,35),(3,1),(0,34),(24,27),(27,29),(24,28),(0,30),(1,33),(3,31),(1,6),(0,9),(9,17),(6,16),(3,13),(1,11),(0,10)] (a5 (b4 m9)) A6
lemma hG:H 318846163 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(28,16),(28,13),(28,27),(27,12),(16,33),(13,31),(12,30),(9,10),(3,4)] (a4 (b5 n0)) A6
lemma hH:H 20719862995 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(33,34),(27,28),(9,10),(3,4)] (a5 (b5 n0)) A6
lemma hI:H 79059 (B 4085) 5:=V (M':=5058579) (A':=(B 4087)) [(10,22),(7,19),(6,18)] (a4 (b3 n0)) x6
lemma hJ:H 13107250 F 3:=V (M':=2730) (A':=F) [(11,23),(9,22),(7,19),(3,4)] (a5 (b3 n0)) k6
lemma F0:H 13312050 (B 4087) 5:=a9 Zo (G (a2 4087 (a1 hJ)) U) dD
lemma hO:H 208050 (B 4085) 5:=V (M':=13312050) (A':=(B 4087)) [(11,23),(10,22),(7,19)] (a4 (b6 n0)) F0
lemma hQ:H 55616683251 (B 3061) 11:=f3 Lu Zp (G W6 (G gY (G hC (G hE (G hG (G hH (G (b7 (a5 (b6 n0)) hI) (G (b7 (a4 (b4 n0)) hO) U)))))))) dE
lemma W8:H 47244820524 F 5:=V (M':=54093) (A':=F) [(3,15),(15,12),(12,35),(0,33),(2,32),(3,17),(0,9),(3,6),(2,8),(0,5)] (a5 (b4 n0)) k5
lemma hU:H 47244820480 F 3:=V (M':=3640) (A':=F) [(4,3),(4,5),(5,10),(4,9),(3,11),(11,35),(10,33),(9,32),(5,17),(4,15),(3,14)] (a4 (b5 n1)) h8
lemma hV:H 48318566445 (B 3583) 7:=a9 Zq (G (a2 3583 (a1 F9)) (G (a2 3583 (a1 W8)) (G (a2 3583 (a1 Av)) (G (a2 3583 (a1 hU)) U)))) dF
lemma W9:H 44034162729 (B 4087) 5:=a9 Zr U dG
lemma X0:H 44023417449 (B 3583) 5:=V (M':=44034162729) (A':=(B 4087)) [(23,11),(11,33),(9,21),(6,3),(5,30),(3,18)] (a5 (b5 n1)) W9
lemma hW:H 13958697792 F 5:=V (M':=183084) (A':=F) [(14,17),(17,33),(15,8),(14,11),(11,32),(9,2),(8,5),(2,3),(5,30),(3,12),(2,6)] (a4 (b3 n1)) B0
lemma X1:H 170601 (B 3583) 5:=V (M':=5058579) (A':=(B 4087)) [(17,11),(17,13),(11,9),(15,19),(13,6),(6,1),(11,16),(9,22),(6,4),(4,12),(4,5),(1,18),(1,3)] (a5 (b3 n1)) x6
lemma hX:H 44023585344 (B 3583) 5:=V (M':=5058579) (A':=(B 4087)) [(18,12),(0,35),(12,33),(18,30),(0,1),(0,17),(12,19),(12,15),(12,13),(1,22),(0,16),(4,11),(1,9),(0,6)] (a4 (b6 n1)) x6
lemma hY:H 47244823296 F 5:=V (M':=54093) (A':=F) [(0,3),(3,2),(2,12),(12,35),(0,6),(6,33),(3,32),(2,17),(0,11)] (a5 (b6 n1)) k5
lemma v2:H 48318569325 (B 3583) 9:=f3 Lv Zs (G hV (G (a2 3583 (a1 F9)) (G X0 (G (a2 3583 (a1 B0)) (G (a2 3583 (a1 k5)) (G (a2 3583 (a1 hW)) (G X1 (G hX (G (a2 3583 (a1 hY)) (G (a2 3583 (a1 W8)) U)))))))))) dH
lemma hZ:H 149796 F 3:=V (M':=2730) (A':=F) [(9,17),(3,5),(5,14),(5,7),(3,8),(1,2)] (a4 (b4 n1)) k6
lemma iA:H 738380588 (B 3567) 7:=a9 Zt (G (a2 3567 (a1 hZ)) U) dI
lemma iB:H 14176801600 (B 3567) 7:=V (M':=738380588) (A':=(B 3567)) [(3,5),(5,33),(5,29),(5,26),(3,32),(2,11),(3,8),(11,30),(9,15),(8,17),(2,14),(5,24),(3,12),(2,6)] (a5 (b4 n1)) iA
lemma iC:H 14176800781 F 6:=V (M':=31138631709) (A':=F) [(27,4),(4,34),(16,26),(12,32),(4,24),(2,15),(0,33)] (a4 (b5 n2)) v6
lemma iD:H 14176801613 (B 3567) 9:=f3 Lw Zu (G iB (G (a2 3567 (a1 iC)) (G (a2 3567 (a1 Bg)) (G (b7 (a5 (b5 n2)) Bi) U)))) dJ
lemma iE:H 233016 (B 4085) 6:=V (M':=13844532) (A':=(B 4087)) [(15,11),(15,10),(15,2),(2,9),(11,23),(10,22),(9,20),(5,17),(4,16),(2,14),(2,3)] (a4 (b3 n2)) A5
lemma iF:H 104025 (B 4085) 5:=V (M':=6656025) (A':=(B 4087)) [(10,22),(9,21),(6,18)] (a5 (b3 n2)) E5
lemma iG:H 237177 (B 3573) 8:=f3 Lx Zv (G (b7 (a4 (b6 n2)) iE) (G (b7 (a5 (b6 n2)) X1) (G (b7 (a4 (b4 n2)) iF) (G (a2 3573 (a1 h8)) U)))) dK
lemma iH:H 180268 F 3:=V (M':=2730) (A':=F) [(7,11),(11,17),(9,15),(7,14),(1,5),(1,2)] (a5 (b4 n2)) k6
lemma X2:H 183084 (B 3573) 7:=a9 Zw (G (a2 3573 (a1 iH)) U) dL
lemma iI:H 13958697792 (B 3573) 7:=V (M':=183084) (A':=(B 3573)) [(3,33),(3,17),(2,32),(2,11),(5,30),(3,12),(2,6)] (a4 (b5 n3)) X2
lemma iJ:H 54080 F 3:=V (M':=2730) (A':=F) [(7,11),(11,15),(9,1),(1,5),(7,14),(1,3),(5,12),(3,8),(1,6)] (a5 (b5 n3)) k6
lemma X3:H 54093 (B 3573) 6:=a9 Zx (G (a2 3573 (a1 iJ)) U) dM
lemma iK:H 120669 (B 3573) 7:=a9 Zy (G X3 U) dN
lemma iL:H 64424759040 (B 3573) 7:=V (M':=120669) (A':=(B 3573)) [(0,4),(4,3),(3,2),(2,12),(12,35),(0,6),(6,34),(4,33),(3,32),(2,17),(0,11)] (a4 (b3 n3)) iK
lemma iM:H 65498505085 (B 3573) 11:=f3 Ly Zz (G iG (G iI (G X2 (G iL (G (b7 (a5 (b3 n3)) X0) (G X3 (G (a2 3573 (a1 h8)) U))))))) dO
lemma X4:H 31146233856 (B 4085) 8:=V (M':=15974460) (A':=(B 4087)) [(16,14),(16,17),(14,34),(20,21),(14,23),(17,33),(16,4),(15,2),(14,3),(2,5),(5,32),(4,30),(3,18),(2,12)] (a4 (b6 n3)) l9
lemma iN:H 45097159338 (B 4085) 5:=V (M':=5058579) (A':=(B 4087)) [(0,1),(1,35),(4,33),(0,31),(0,11),(1,9),(4,7),(11,18),(9,22),(7,19),(4,12),(4,5),(0,16),(1,13),(0,3)] (a5 (b6 n3)) x6
lemma A7:H 46170901227 (B 3957) 8:=f3 Lz aA (G (b7 (a4 (b4 n3)) iN) (G (b7 (a5 (b4 n3)) W7) U)) dP
lemma iO:H 56908320117 (B 3829) 8:=V (M':=46170901227) (A':=(B 3957)) [(33,34),(31,32),(9,10),(7,8),(3,4),(1,2)] (a4 (b5 n4)) A7
lemma iP:H 48318385005 (B 3829) 8:=V (M':=46170901227) (A':=(B 3957)) [(31,32),(7,8),(1,2)] (a5 (b5 n4)) A7
lemma iQ:H 37580963875 F 3:=V (M':=2730) (A':=F) [(7,9),(11,35),(9,31),(7,30),(0,3)] (a4 (b3 n4)) e2
lemma X5:H 37580966115 (B 3966) 5:=a9 aB (G (a2 3966 (a1 iQ)) U) dQ
lemma iR:H 53687094450 (B 3966) 5:=V (M':=37580966115) (A':=(B 3966)) [(6,34),(11,35),(6,30),(7,31),(6,10),(0,4)] (a5 (b3 n4)) X5
lemma X6:H 54760836339 (B 3966) 8:=f3 Ma aC (G iR (G X5 U)) dR
lemma X7:H 28679 F 3:=V (M':=2730) (A':=F) [(7,9),(11,14),(9,13),(7,12),(2,5),(0,3)] (a4 (b6 n4)) e2
lemma iS:H 29127 (B 3711) 7:=a9 aD (G (a2 3711 (a1 X7)) U) dS
lemma iT:H 145635 (B 1915) 7:=a9 aE U dT
lemma F1:H 46170901227 (B 3967) 7:=a9 aF (G (a2 3967 (a1 k6)) U) dU
lemma X8:H 54760836339 (B 3967) 7:=V (M':=46170901227) (A':=(B 3967)) [(33,34),(9,10),(3,4)] (a5 (b6 n4)) F1
lemma iU:H 54761045184 F 6:=V (M':=95703) (A':=F) [(4,0),(4,1),(1,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(7,13),(6,14),(4,31),(2,30),(1,17),(0,11)] (a4 (b4 n4)) v7
lemma X9:H 54761045235 (B 3967) 8:=a9 aG (G X8 (G (a2 3967 (a1 iU)) (G (a2 3967 (a1 W0)) U))) dV
lemma iV:H 5368729605 F 3:=V (M':=2730) (A':=F) [(7,11),(11,32),(1,30),(7,14),(5,12),(1,2),(2,9),(1,0),(0,3)] (a5 (b4 n4)) e2
lemma Y0:H 7516221447 (B 3966) 5:=a9 aH (G (a2 3966 (a1 iV)) U) dW
lemma Y1:H 7516221888 (B 3963) 5:=V (M':=7516221447) (A':=(B 3966)) [(30,32),(2,12),(1,13),(0,14),(2,8),(1,7),(0,6)] (a4 (b5 n5)) Y0
lemma iW:H 29127 F 4:=a9 aI (G Bc U) dX
lemma iX:H 20401173696 F 4:=V (M':=29127) (A':=F) [(7,8),(7,0),(6,34),(7,1),(0,2),(0,12),(8,31),(7,13),(6,14),(2,30),(1,16),(0,10)] (a5 (b5 n5)) iW
lemma Y2:H 24696157632 (B 3963) 7:=a9 aJ (G Y1 (G (a2 3963 (a1 iX)) U)) dY
lemma iY:H 29127 (B 3963) 5:=a9 aK (G (a2 3963 (a1 X7)) U) dZ
lemma iZ:H 40802347392 (B 3963) 5:=V (M':=29127) (A':=(B 3963)) [(6,8),(8,7),(7,12),(12,35),(8,2),(7,1),(6,32),(2,31),(1,17),(0,11)] (a4 (b3 n5)) iY
lemma jA:H 41876093376 (B 3963) 7:=a9 aL (G iZ (G Y1 U)) eA
lemma jB:H 224694 (B 3963) 7:=V (M':=24696157632) (A':=(B 3963)) [(17,11),(11,5),(5,4),(17,12),(12,2),(11,6),(6,1),(5,30),(4,34),(2,32),(1,31)] (a5 (b3 n5)) Y2
lemma jC:H 24696156183 (B 3966) 6:=a9 aM (G Y0 U) eB
lemma jD:H 24696156183 (B 3963) 6:=V (M':=24696156183) (A':=(B 3966)) [(30,32),(4,16),(2,12),(1,13),(0,14)] (a4 (b6 n5)) jC
lemma jE:H 54760836339 (B 3935) 8:=V (M':=54760836339) (A':=(B 3966)) [(0,34),(5,30),(1,31),(4,35),(5,10),(4,6),(1,7),(0,11)] (a5 (b6 n5)) X6
lemma jF:H 59056029120 F 8:=V (M':=228855) (A':=F) [(0,5),(12,17),(6,11),(5,35),(4,34),(2,32),(1,31),(0,30)] (a4 (b4 n5)) E3
lemma jG:H 57982283136 F 6:=V (M':=95703) (A':=F) [(0,4),(4,2),(2,1),(1,12),(12,35),(0,6),(6,34),(4,32),(2,31),(1,17),(0,11)] (a5 (b4 n5)) v7
lemma jH:H 41876093376 F 6:=V (M':=62415) (A':=F) [(6,7),(8,9),(7,12),(12,35),(12,15),(9,32),(8,2),(7,1),(6,3),(3,31),(2,30),(1,17),(0,11)] (a4 (b5 n6)) v5
lemma jI:H 24696157632 F 6:=V (M':=62415) (A':=F) [(6,7),(7,8),(7,0),(8,34),(6,3),(7,1),(0,2),(0,12),(9,32),(8,15),(7,13),(6,14),(3,31),(2,30),(1,16),(0,10)] (a5 (b5 n6)) v5
lemma Oy:O 59056029175 (B 3966) 10 []:=g5 Sl (G X6 U) Of
lemma Oz:O 59056029175 (B 3711) 10 [63]:=g5 Sm (G iS U) Og
lemma Pa:O 59056029175 (B 1915) 10 [4363141380,63]:=g5 Sn (G iT U) Oh
lemma Pb:O 59056029175 (B 3963) 10 [34905131040,4363141380,63]:=g5 So (G (b7 (a4 (b3 n6)) X9) (G Y2 (G jA (G jB (G jD U))))) Oi
lemma Pc:O 59056029175 (B 3963) 10 [4363141380,63]:=g6 34905131040 (a5 (b3 n6)) Pa Pb
lemma Pd:O 59056029175 (B 3935) 10 [258048,4363141380,63]:=g5 Sp (G jE U) Oj
lemma Pe:O 59056029175 (B 3967) 10 [67645734912,258048,4363141380,63]:=y3 El Sq (G X8 (G (a2 3967 (a1 E3)) (G (a2 3967 (a1 jF)) (G (a2 3967 (a1 jG)) (G (a2 3967 (a1 jH)) (G (a2 3967 (a1 jI)) (G X9 U))))))) Ok
lemma Pf:O 59056029175 (B 3967) 10 [258048,4363141380,63]:=g6 67645734912 (a4 (b6 n6)) Pd Pe
lemma Pg:O 59056029175 (B 3967) 10 [4363141380,63]:=g6 258048 (a5 (b6 n6)) Pc Pf
lemma Ph:O 59056029175 (B 3967) 10 [63]:=g6 4363141380 (a4 (b4 n6)) Oz Pg
lemma Nc:O 59056029175 (B 3967) 10 []:=g6 63 (a5 (b4 n6)) Oy Ph
lemma x7:H 59056029175 (B 3967) 10:=y2 Nc
lemma jJ:H 10117120 F 3:=V (M':=2730) (A':=F) [(11,23),(9,20),(7,19),(5,17),(3,14),(1,13)] (a4 (b5 n7)) k6
lemma F2:H 10117158 (B 4087) 5:=a9 aN (G (a2 4087 (a1 jJ)) U) eC
lemma F3:H 14377014 (B 4087) 7:=a9 aO (G A5 (G F2 (G F0 U))) eD
lemma jK:H 224694 (B 4085) 7:=V (M':=14377014) (A':=(B 4087)) [(11,23),(10,22),(8,20),(7,19)] (a5 (b5 n7)) F3
lemma Y3:H 241338 (B 4085) 7:=V (M':=14377014) (A':=(B 4087)) [(15,11),(15,10),(15,9),(15,2),(2,7),(11,23),(10,22),(9,20),(7,19),(5,17),(4,16),(2,14),(2,3),(1,13)] (a4 (b3 n7)) F3
lemma jL:H 174762 (B 4085) 5:=V (M':=10117158) (A':=(B 4087)) [(15,11),(15,9),(15,2),(2,7),(11,23),(9,20),(7,19),(5,17),(2,14),(2,3),(1,13)] (a5 (b3 n7)) F2
lemma jM:H 158118 (B 4085) 5:=V (M':=10117158) (A':=(B 4087)) [(11,23),(8,20),(7,19)] (a4 (b6 n7)) F2
lemma Y4:H 257982 (B 4085) 9:=f3 Mb aP (G E7 (G jK (G Y3 (G jL (G jM U))))) eE
lemma jN:H 33294249984 (B 4085) 9:=V (M':=257982) (A':=(B 4085)) [(14,15),(16,13),(13,17),(14,10),(13,8),(16,9),(14,7),(15,11),(17,34),(16,4),(15,2),(14,3),(13,1),(1,5),(11,33),(10,32),(9,31),(8,30),(7,22),(5,21),(4,20),(3,19),(2,18),(1,12)] (a5 (b6 n7)) Y4
lemma jO:H 46892321515 (B 3957) 9:=a9 aQ (G A7 U) eF
lemma jP:H 55616474355 (B 3957) 9:=V (M':=46892321515) (A':=(B 3957)) [(33,34),(27,28),(9,10),(3,4)] (a4 (b4 n7)) jO
lemma jQ:H 112347 (B 3967) 6:=a9 aR (G (a2 3967 (a1 Ba)) U) eG
lemma Y5:H 128991 (B 3967) 8:=f3 Mc aS (G jQ (G (a2 3967 (a1 v7)) (G (a2 3967 (a1 v5)) U))) eH
lemma Y6:H 63366475776 (B 3967) 8:=V (M':=128991) (A':=(B 3967)) [(4,1),(4,12),(3,15),(2,13),(1,14),(0,10),(16,6),(15,9),(14,35),(13,7),(12,8),(10,34),(9,33),(8,31),(7,30),(6,23),(4,22),(3,21),(2,19),(1,18),(0,17)] (a5 (b4 n7)) Y5
lemma jR:H 46182170667 (B 3967) 7:=V (M':=46170901227) (A':=(B 3967)) [(11,23),(9,21),(7,19),(6,18)] (a4 (b5 n8)) F1
lemma jS:H 54774202419 (B 3967) 7:=V (M':=46170901227) (A':=(B 3967)) [(33,34),(11,23),(9,22),(7,19),(6,18),(3,4)] (a5 (b5 n8)) F1
lemma jT:H 8253471 (B 3967) 8:=V (M':=128991) (A':=(B 3967)) [(10,22),(9,21),(8,20),(7,19),(6,18)] (a4 (b3 n8)) Y5
lemma Y7:H 48318569325 (B 4085) 9:=V (M':=48318569325) (A':=(B 3583)) [(17,32),(11,33),(8,15),(5,30),(3,6),(2,12)] (a5 (b3 n8)) v2
lemma jU:H 52626197617 (B 4021) 7:=V (M':=44034165353) (A':=(B 4021)) [(33,34),(21,22),(9,10),(3,4)] (a4 (b6 n8)) E4
lemma jV:H 31138633536 (B 4085) 8:=V (M':=15974460) (A':=(B 4087)) [(16,14),(14,15),(16,17),(15,34),(17,33),(14,32),(16,30),(17,12),(16,4),(15,2),(14,3),(12,5),(5,22),(4,20),(3,21),(2,23),(5,10),(4,9),(3,8),(2,6)] (a5 (b6 n8)) l9
lemma jW:H 203889 (B 4085) 6:=V (M':=13045809) (A':=(B 4087)) [(11,23),(10,22),(6,18)] (a4 (b4 n8)) E8
lemma jX:H 52613352561 (B 4085) 5:=V (M':=44034162729) (A':=(B 4087)) [(33,34),(11,23),(10,21),(6,18),(3,4)] (a5 (b4 n8)) W9
lemma jY:H 52613553265 (B 4085) 8:=f3 Md aT (G E9 (G jW (G jX U))) eI
lemma jZ:H 52626395185 (B 4085) 8:=V (M':=52613553265) (A':=(B 4085)) [(11,23),(10,22),(6,18)] (a4 (b5 n9)) jY
lemma Uj:O 68719476735 (B 2015) 13 (B 2015):=b8 (D:=56908537205) (k:=9) (lanes:=Qg) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 2015 (a1 e5)) U)
lemma Uk:O 68719476735 (B 2031) 13 (B 2031):=b8 (D:=59978776055) (k:=11) (lanes:=Qh) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b5 n9)) v0) U)
lemma Ul:O 68719476735 (B 2037) 13 (B 2037):=t4 Sf (G gM (G gR (G (b7 (a4 (b3 n9)) E7) (G gW (G (b7 (a5 (b3 n9)) E9) U))))) Tn
lemma Um:O 68719476735 (B 2039) 13 (B 2039):=b8 (D:=15974460) (k:=8) (lanes:=Qi) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b6 n9)) l9) U)
lemma Un:O 68719476735 (B 2043) 13 (B 2043):=b8 (D:=56908537205) (k:=9) (lanes:=Qj) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 2043 (a1 e5)) U)
lemma Uo:O 68719476735 (B 2045) 13 (B 2045):=b8 (D:=56908537205) (k:=9) (lanes:=Qk) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 2045 (a1 e5)) U)
lemma Up:O 68719476735 (B 2046) 13 (B 2046):=b8 (D:=56908537205) (k:=9) (lanes:=Ql) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 2046 (a1 e5)) U)
lemma Uq:O 68719476735 (B 2047) 13 (B 2047):=b8 (D:=56908537205) (k:=9) (lanes:=Qm) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 2047 (a1 e5)) U)
lemma Ur:O 68719476735 (B 3039) 13 (B 3039):=b8 (D:=56908537205) (k:=9) (lanes:=Qn) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3039 (a1 e5)) U)
lemma Us:O 68719476735 (B 3055) 13 (B 3055):=b8 (D:=59978776055) (k:=11) (lanes:=Qo) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b6 n9)) v0) U)
lemma Ut:O 68719476735 (B 3061) 13 (B 3061):=b8 (D:=55616683251) (k:=11) (lanes:=Qp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G hQ U)
lemma Uu:O 68719476735 (B 3063) 13 (B 3063):=b8 (D:=15974460) (k:=8) (lanes:=Qq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b4 n9)) l9) U)
lemma Uv:O 68719476735 (B 3067) 13 (B 3067):=b8 (D:=56908537205) (k:=9) (lanes:=Qr) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3067 (a1 e5)) U)
lemma Uw:O 68719476735 (B 3069) 13 (B 3069):=b8 (D:=56908537205) (k:=9) (lanes:=Qs) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3069 (a1 e5)) U)
lemma Ux:O 68719476735 (B 3070) 13 (B 3070):=b8 (D:=56908537205) (k:=9) (lanes:=Qt) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3070 (a1 e5)) U)
lemma Uy:O 68719476735 (B 3071) 13 (B 3071):=b8 (D:=56908537205) (k:=9) (lanes:=Qu) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3071 (a1 e5)) U)
lemma Uz:O 68719476735 (B 3551) 13 (B 3551):=b8 (D:=48318569325) (k:=9) (lanes:=Qv) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b4 n9)) v2) U)
lemma Va:O 68719476735 (B 3567) 13 (B 3567):=b8 (D:=14176801613) (k:=9) (lanes:=Qw) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G iD U)
lemma Vb:O 68719476735 (B 3573) 13 (B 3573):=b8 (D:=65498505085) (k:=11) (lanes:=Qx) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G iM U)
lemma Vc:O 68719476735 (B 3575) 13 (B 3575):=b8 (D:=15974460) (k:=8) (lanes:=Qy) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b5 o1)) l9) U)
lemma Vd:O 68719476735 (B 3579) 13 (B 3579):=b8 (D:=48318569325) (k:=9) (lanes:=Qz) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b5 o1)) v2) U)
lemma Ve:O 68719476735 (B 3581) 13 (B 3581):=b8 (D:=48318569325) (k:=9) (lanes:=Ra) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b3 o1)) v2) U)
lemma Vf:O 68719476735 (B 3582) 13 (B 3582):=b8 (D:=48318569325) (k:=9) (lanes:=Rb) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b3 o1)) v2) U)
lemma Vg:O 68719476735 (B 3583) 13 (B 3583):=b8 (D:=48318569325) (k:=9) (lanes:=Rc) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G v2 U)
lemma Vh:O 68719476735 (B 3807) 13 (B 3807):=b8 (D:=56908537205) (k:=9) (lanes:=Rd) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3807 (a1 e5)) U)
lemma Vi:O 68719476735 (B 3823) 13 (B 3823):=b8 (D:=59978776055) (k:=11) (lanes:=Re) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b6 o1)) v0) U)
lemma Vj:O 68719476735 (B 3829) 13 (B 3829):=t4 Sg (G (b7 (a5 (b6 o1)) X4) (G iO (G iP (G (b7 (a4 (b4 o1)) l9) U)))) To
lemma Vk:O 68719476735 (B 3831) 13 (B 3831):=b8 (D:=15974460) (k:=8) (lanes:=Rf) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b4 o1)) l9) U)
lemma Vl:O 68719476735 (B 3835) 13 (B 3835):=b8 (D:=56908537205) (k:=9) (lanes:=Rg) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3835 (a1 e5)) U)
lemma Vm:O 68719476735 (B 3837) 13 (B 3837):=b8 (D:=56908537205) (k:=9) (lanes:=Rh) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3837 (a1 e5)) U)
lemma Vn:O 68719476735 (B 3838) 13 (B 3838):=b8 (D:=56908537205) (k:=9) (lanes:=Ri) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3838 (a1 e5)) U)
lemma Vo:O 68719476735 (B 3839) 13 (B 3839):=b8 (D:=56908537205) (k:=9) (lanes:=Rj) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3839 (a1 e5)) U)
lemma Vp:O 68719476735 (B 3935) 13 (B 3935):=b8 (D:=59056029175) (k:=10) (lanes:=Rk) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b5 o3)) x7) U)
lemma Vq:O 68719476735 (B 3951) 13 (B 3951):=b8 (D:=59978776055) (k:=11) (lanes:=Rl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b5 o3)) v0) U)
lemma Vr:O 68719476735 (B 3957) 13 (B 3957):=t4 Sh (G (b7 (a4 (b3 o3)) Y4) (G (b7 (a5 (b3 o3)) jN) (G jP (G A7 (G (b7 (a4 (b6 o3)) Y6) (G (b7 (a5 (b6 o3)) Y3) U)))))) Tp
lemma Vs:O 68719476735 (B 3959) 13 (B 3959):=t4 Si (G (b7 (a4 (b4 o3)) jR) (G (b7 (a5 (b4 o3)) jS) (G (b7 (a4 (b5 o5)) jT) (G (b7 (a5 (b5 o5)) Y6) (G (b7 (a4 (b3 o5)) F3) (G (b7 (a5 (b3 o5)) F0) U)))))) Tq
lemma Vt:O 68719476735 (B 3963) 13 (B 3963):=b8 (D:=59056029175) (k:=10) (lanes:=Rm) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b6 o5)) x7) U)
lemma Vu:O 68719476735 (B 3965) 13 (B 3965):=b8 (D:=59056029175) (k:=10) (lanes:=Rn) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b6 o5)) x7) U)
lemma Vv:O 68719476735 (B 3966) 13 (B 3966):=b8 (D:=59056029175) (k:=10) (lanes:=Ro) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a4 (b4 o5)) x7) U)
lemma Vw:O 68719476735 (B 3967) 13 (B 3967):=b8 (D:=59056029175) (k:=10) (lanes:=Rp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G x7 U)
lemma Vx:O 68719476735 (B 3999) 13 (B 3999):=b8 (D:=56908537205) (k:=9) (lanes:=Rq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 3999 (a1 e5)) U)
lemma Vy:O 68719476735 (B 4015) 13 (B 4015):=b8 (D:=59978776055) (k:=11) (lanes:=Rr) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b7 (a5 (b4 o5)) v0) U)
lemma Vz:O 68719476735 (B 4021) 13 (B 4021):=t4 Sj (G (b7 (b5 u3) X4) (G (b7 (a4 (b3 u3)) Y7) (G jU (G (b7 (a5 (b3 u3)) E6) (G (b7 (b6 u3) E8) U))))) Tr
lemma Wa:O 68719476735 (B 4023) 13 (B 4023):=b8 (D:=7720989) (k:=8) (lanes:=Rs) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G E6 U)
lemma Wb:O 68719476735 (B 4027) 13 (B 4027):=b8 (D:=56908537205) (k:=9) (lanes:=Rt) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4027 (a1 e5)) U)
lemma Wc:O 68719476735 (B 4029) 13 (B 4029):=b8 (D:=56908537205) (k:=9) (lanes:=Ru) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4029 (a1 e5)) U)
lemma Wd:O 68719476735 (B 4030) 13 (B 4030):=b8 (D:=56908537205) (k:=9) (lanes:=Rv) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4030 (a1 e5)) U)
lemma We:O 68719476735 (B 4031) 13 (B 4031):=b8 (D:=56908537205) (k:=9) (lanes:=Rw) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4031 (a1 e5)) U)
lemma Wf:O 68719476735 (B 4063) 13 (B 4063):=b8 (D:=56908537205) (k:=9) (lanes:=Rx) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4063 (a1 e5)) U)
lemma Wg:O 68719476735 (B 4079) 13 (B 4079):=b8 (D:=59978776055) (k:=11) (lanes:=Ry) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G v0 U)
lemma Wh:O 68719476735 (B 4085) 13 (B 4085):=Ca (k:=10) Gu Sk (G E7 (G jV (G Y7 (G jZ (G (b7 (a4 (b4 u3)) W4) (G E9 (G (a2 4085 (a1 Br)) (G (a2 4085 (a1 Bq)) U)))))))) (a5 (b4 u3)) Ts
lemma Wi:O 68719476735 (B 4087) 13 (B 4087):=b8 (D:=15974460) (k:=8) (lanes:=Rz) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G l9 U)
lemma Wj:O 68719476735 (B 4091) 13 (B 4091):=b8 (D:=56908537205) (k:=9) (lanes:=Sa) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4091 (a1 e5)) U)
lemma Wk:O 68719476735 (B 4093) 13 (B 4093):=b8 (D:=56908537205) (k:=9) (lanes:=Sb) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4093 (a1 e5)) U)
lemma Wl:O 68719476735 (B 4094) 13 (B 4094):=b8 (D:=56908537205) (k:=9) (lanes:=Sc) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (a2 4094 (a1 e5)) U)
lemma Wm:O 68719476735 (B 4095) 13 (B 4095):=b8 (D:=56908537205) (k:=9) (lanes:=Sd) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G e5 U)
abbrev L9:List ℕ:=[2015,2031,2037,2039,2043,2045,2046,2047,3039,3055,3061,3063,3067,3069,3070,3071,3551,3567,3573,3575,3579,3581,3582,3583,3807,3823,3829,3831,3835,3837,3838,3839,3935,3951,3957,3959,3963,3965,3966,3967,3999,4015,4021,4023,4027,4029,4030,4031,4063,4079,4085,4087,4091,4093,4094,4095]
abbrev Me:List E:=Y 68719476735 7524235174 [] F
abbrev Ks:List (List E):=Me.sublists.filter (fun l=>d5 68719476735 [] l&&Z 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:Ks.all (fun l=>L9.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Cm {m:ℕ} (h:O 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length ≤ 13) :
  ¬i4 (b2 68719476735) (d2 68719476735) 7524235174 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Dh x (I7 F m x hx)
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
theorem Kj
  (every:∀ m ∈ L9,O 68719476735 (B m) 13 (B m)):z5 68719476735 13:=by
 apply a1
 apply y2
 have chk:a3 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Dw (B8 (A:=F) chk) U
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Ek l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Cm (every m hm) zs hz hp
lemma Gs:z5 68719476735 13:=Kj (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uj (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uk (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ul (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Um (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Un (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uo (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Up (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uq (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ur (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Us (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ut (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uu (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uv (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uw (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ux (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uy (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Uz (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Va (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vb (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vc (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vd (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ve (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vf (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vg (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vh (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vi (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vj (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vk (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vl (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vm (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vn (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vo (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vp (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vq (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vr (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vs (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vt (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vu (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vv (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vw (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vx (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vy (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Vz (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wa (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wb (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wc (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wd (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) We (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wf (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wg (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wh (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wi (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wj (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wk (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wl (G (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Wm U))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,D4 g) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7524235174:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d8 d0 (F5 d0) (c3 l5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Mk i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c3 l5 i=0
      . exact Or.inl hx0
      . by_cases hx1:c3 l5 i=d0
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Kh N5 (Nat.le_of_not_lt h))
 have hfin:c3 (w7 C.gates l5) C.output=d9:=by
  rw [← Mj,c3,Kp,List.map_map]
  congr 1;unfold l5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=C5 (Ln C.gates hF B7.1 B7.2.1 12 l5 (F5 d0) N5 Td hinv C.output hfin) hs
 rw [← B7.2.2] at hb
 exact Gs hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Xk (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7524235174:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125348__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def D6:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,11]⟩,⟨.or,[1,10]⟩,⟨.or,[8,10]⟩,⟨.or,[5,6]⟩,⟨.or,[9,13]⟩,⟨.or,[3,16]⟩,⟨.and,[15,17]⟩,⟨.or,[4,18]⟩,⟨.or,[15,17]⟩,⟨.and,[12,20]⟩,⟨.and,[2,14]⟩,⟨.or,[19,22]⟩,⟨.or,[21,23]⟩,⟨.not,[24]⟩],25⟩
theorem Wx:PEqualNP.MetaComplexity.FanInTwo D6:=by
 intro g hg
 simp only [D6,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125348__k14_aux
open PEqualNP.Outside.V_meta_125348__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125348__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7524235174 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7524235174 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨D6, Wx, ?_, ?_, ?_⟩, fun C hb hrb hr => Xk C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
