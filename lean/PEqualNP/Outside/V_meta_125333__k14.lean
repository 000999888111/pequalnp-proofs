import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125333__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e6:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>e6 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e6 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,e6 k (insert z av))
def e9:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>e9 u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e9 u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,e9 u (insert z av0) av)
def Ab (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def j2 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ab bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e4:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',j2 bop uop s z s'/\e4 zs s'
variable {bop uop goal}
theorem M0 {k n:ℕ} {av:Finset α} (h:e6 bop uop goal k av) (hle:k<=n) :
  e6 bop uop goal n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem A9 {k:ℕ} {av1 av2:Finset α} (h:e6 bop uop goal k av1) (hsub:av1 ⊆ av2) :
  e6 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem D5 {u:ℕ} {av0 av1 av2:Finset α}
  (h:e9 bop uop u av0 av1) (hsub:av2 ⊆ av1):e9 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem K6 {u m:ℕ} {av0 av:Finset α}
  (hr:e9 bop uop u av0 av) (hb:e6 bop uop goal m av) :
  e6 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using A9 hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem J3 {u:ℕ} {av0 av:Finset α} (h:e9 bop uop u av0 av) :
  e9 bop uop (u+1) av0 av:=Or.inl h
theorem J7 {u:ℕ} {av0 av:Finset α} (h:e9 bop uop u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e9 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem J8 {u:ℕ} {av0 av:Finset α} (h:e9 bop uop u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e9 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem Id {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e9 bop uop u av0 s) (hs:j2 bop uop s z s') :
  e9 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact D5 (J7 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact D5 (J8 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem K1 {k:ℕ} {av:Finset α} (h:e6 bop uop goal k av) :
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
theorem Hr {zs:List α} {s:Finset α} (h:e4 bop uop goal zs s) :
  e6 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
  have hb:=ih htl
  have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,A9 hb hsub⟩)
  . exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,A9 hb hsub⟩)
theorem n2 {zs:List α} {s:Finset α} (h:e4 bop uop goal zs s) :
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
theorem Hm (D:α->Prop) (hd:D goal)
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
theorem D8 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e4 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=n2 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def E5 (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Ab bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i6:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',E5 bop uop ls s z s'/\i6 z zs s'
variable {bop uop goal}
theorem v6 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i6 bop uop goal ls zs s) :
  e4 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Iu {s0 s1 e0:Finset ℕ} {z1 z2:ℕ}
  (h1:j2 bop uop s0 z1 s1) (h2:j2 bop uop s1 z2 e0)
  (hnot:¬ E5 bop uop z1 s1 z2 e0) :
  (∃ s' ⊆ s0,j2 bop uop s' z1 e0) \/
  (z2 < z1/\∃ sm,j2 bop uop s0 z2 sm/\j2 bop uop sm z1 e0):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,t9,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,t9,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ t9:=by
  have hm:z1 ∈ A2 ∪ t9:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=t9.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 t9
 have hr2_eq:t9=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
def x0:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\x0 xs ys)
 | _,_=>False
lemma Hl (pfx:List ℕ) {xs ys:List ℕ} (h:x0 xs ys) :
  x0 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Iy:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ x0 ys xs:=by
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
def g2 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,j2 bop uop s0 z sm/\g2 bop uop zs sm s
lemma Ib {p q:List ℕ} {s0 s1 e0:Finset ℕ}
  (h1:g2 bop uop p s0 s1) (h2:g2 bop uop q s1 e0) :
  g2 bop uop (p++q) s0 e0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Iv {p:List ℕ} {s0 s1 e0:Finset ℕ} {z:ℕ}
  (h1:g2 bop uop p s0 s1) (h2:j2 bop uop s1 z e0) :
  g2 bop uop (p++[z]) s0 e0 :=
 Ib h1 ⟨e0,h2,rfl⟩
lemma Hc {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:g2 bop uop p s0 s1) (h2:e4 bop uop goal q s1) :
  e4 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Hw {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:g2 bop uop p s0 s) :
  e9 bop uop p.length av0 s:=by
 have h0:e9 bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 e0:Finset ℕ),
   e9 bop uop u av0 s1->g2 bop uop p s1 e0->e9 bop uop (u+p.length) av0 e0:=by
  intro p;induction p with
  | nil=>intro u s1 e0 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 e0 hr ⟨sm,hst,htr⟩
   have hr':=Id hr hst
   have res:=ih (u+1) sm e0 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Ia {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e4 bop uop goal ys s')->¬ x0 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   g2 bop uop pfx s0 s ->
   e4 bop uop goal sfx s ->
   i6 bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next,hst2,htr_tl⟩
  have hpor2:E5 bop uop (pfx.getLastD 0) s z2 s_next:=by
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
    have hsplit:∃ s_prev,g2 bop uop prev_rev.reverse s0 s_prev/\j2 bop uop s_prev z1 s:=by
     rw [hp] at hreach
     have go:∀ L s_cur,g2 bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,g2 bop uop L s_cur s_prev/\j2 bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold g2 at hr
       rcases hr with ⟨sm,hs1,hsm⟩
       unfold g2 at hsm;subst hsm
       exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm,j2 bop uop s_cur u sm/\g2 bop uop (us++[z1]) sm s at hr
       rcases hr with ⟨sm,hsu,htr_u⟩
       obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
       exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
    rcases Iu hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:e9 bop uop prev_rev.reverse.length av0 s' :=
       D5 (Hw hs0 hr_prev) hs'sub
      have htr_short:e4 bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:e6 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Hr htr_short
      have hb_all:e6 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       K6 hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=K1 hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:e4 bop uop goal ys s0 :=
       Hc hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:x0 ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact Hl prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':g2 bop uop (pfx++[z2]) s0 s_next:=Iv hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem Iz {k:ℕ} {av0:Finset ℕ} (h:e6 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,i6 bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=K1 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Iy t (fun xs=>∃ s ⊆ av0,e4 bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ia hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem w4 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem f7 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Z {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Kq {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem A6 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma N0 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma d9 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma u8 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d7 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a8 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma B0 (x l:ℕ):a8 x l=(x/64^l) % 64:=by
 unfold a8
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma h8 (x:ℕ):a8 x 0=x % 64:=by rw [B0];simp
lemma h7 (x l:ℕ):a8 x (l+1)=a8 (x/64) l:=by
 rw [B0,B0,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma n3 (x y l:ℕ):a8 (x&&&y) l=a8 x l&&&a8 y l:=by
 unfold a8
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma y2 (x y l:ℕ):a8 (x|||y) l=a8 x l|||a8 y l:=by
 unfold a8
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma I9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 x l+a8 y l < 64) ->
  x+y < 64^L/\∀ l < L,a8 (x+y) l=a8 x l+a8 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [h8] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a8 (x/64) l+a8 (y/64) l < 64:=fun l hl=>by
   simpa [h7] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [h8,h8,h8,hmod]
    | succ l=>rw [h7,h7,h7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 y l<=a8 x l) ->
  x - y < 64^L/\∀ l < L,a8 (x - y) l=a8 x l - a8 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [h8] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a8 (y/64) l<=a8 (x/64) l:=fun l hl=>by
   simpa [h7] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a8 b l<=a8 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [h8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [h7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [h8,h8,h8,hmod]
  | succ l=>rw [h7,h7,h7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def k0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k0 K rest
lemma v5:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32<=a8 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g1]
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
  unfold g1
  have hm:(32+64*g1 L) % 64=32:=by omega
  have hd:(32+64*g1 L)/64=g1 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [h8];exact h0
    | succ l=>rw [h7];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [h8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [h7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma J2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  k0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a8 (k0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [h8];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [h7]
     have hdiv:((32+K - p.2)+64*k0 K rest)/64=k0 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma x7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma F5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma F0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Jb {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ic {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Il {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Jc {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Jg {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma u2 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def c3 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d6 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e2 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma M7 (M a b:ℕ):c3 M a b=c3 M b a:=by
 simp [c3,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma h9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma i4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma y1 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma n4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma J4 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e2 M' av (a&&&M')) (hb:e2 M' av (b&&&M'))
  (hz:z ∈ c3 M a b) :
  e2 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c3 M' a' b'):=by
 simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [h9] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,h9];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [i4] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,n4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,n4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma J5 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e2 M' av (a&&&M')) (hz:z ∈ d6 M a) :
  e2 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d6 M' a'):=by
 simp only [d6,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [y1 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d3 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma j0 (M' w:ℕ):d3 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d3;simp
theorem He {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e4 (c3 M) (d6 M) target zs s ->
   (∀ w ∈ s,e2 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d3 M' w=true)).card<=zs.length /\
    e6 (c3 M') (d6 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d3 M' target=false:=by
   cases h:d3 M' target
   . rfl
   . rcases (j0 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d3 M' w=true)=∅:=by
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
  have hinv_rest:∀ w ∈ rest,e2 M' av (w&&&M'):=fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d3 M' w=true)).card <=
      (rest.filter (fun w=>d3 M' w=true)).card +
      (if d3 M' a=true then 1 else 0)+(if d3 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d3 M' w=true))
      (rest.filter (fun w=>d3 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d3 M' w=true)).card <=
       (if d3 M' a=true then 1 else 0)+(if d3 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d3 M' w=true)).card =
      (rest.filter (fun w=>d3 M' w=true)).card+(if d3 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d3 M' a=true->d3 M' b=true->d3 M' z=true:=by
     intro hfa hfb
     rw [j0] at hfa hfb ⊢
     simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [h9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [i4]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d3 M' a=true\/d3 M' b=true\/d3 M' z=true
    . have hz_in:e2 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (j0 M' a).mp hfa with h0 | h1
         . simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h9,h0];left;simp
           . rw [i4,h0,Nat.zero_or];exact hb_inv
         . simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [i4,h1,Nat.or_comm,n4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j0 M' b).mp hfb with h0 | h1
         . simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h9,h0];left;simp
           . rw [i4,h0,Nat.or_zero];exact ha_inv
         . simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h9,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [i4,h1,n4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (j0 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e2 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d3 M' a <;> cases hfb:d3 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d3 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d3 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d3 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases J4 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e2 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hflat_eq:d3 M' z=d3 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,j0,j0,y1 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d3 M' w=true)).card <=
      (rest.filter (fun w=>d3 M' w=true)).card+(if d3 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d3 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d3 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d3 M' w=true)).card =
      (rest.filter (fun w=>d3 M' w=true)).card+(if d3 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d3 M' a=true
    . have hz_in:e2 M' av (z&&&M'):=by
       rcases (j0 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e2 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases J5 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
      . have hinv':∀ w ∈ insert z rest,e2 M' (insert (z&&&M') av) (w&&&M'):=by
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
def m9:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m9 l
theorem E6 (l:List Bool) (i:ℕ):(m9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m9]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m9,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m9];cases b
   . simp
   . simp;omega
def i8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m9 (pairs.map fun pq=>w.testBit pq.1)
def i7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m9 (pairs.map fun pq=>w.testBit pq.2)
lemma K4 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [i8,E6,K4]
lemma i2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [i7,E6,K4]
lemma Mg (pairs:List (ℕ×ℕ)) (a b:ℕ):i8 pairs (a&&&b)=i8 pairs a&&&i8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Tk (pairs:List (ℕ×ℕ)) (a b:ℕ):i8 pairs (a|||b)=i8 pairs a|||i8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Me (pairs:List (ℕ×ℕ)) (a b:ℕ):i7 pairs (a&&&b)=i7 pairs a&&&i7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i2,i2,i2]
 split_ifs <;> simp
lemma Tj (pairs:List (ℕ×ℕ)) (a b:ℕ):i7 pairs (a|||b)=i7 pairs a|||i7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i2,i2,i2]
 split_ifs <;> simp
lemma Mh {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  i8 pairs (M^^^a)=(2^pairs.length - 1)^^^i8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Mf {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  i7 pairs (M^^^a)=(2^pairs.length - 1)^^^i7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i2,i2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def y3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def F1 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def l3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>F1 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!F1 (p,q)).map fun q=>(p,q))
lemma D9 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ l3 M target cells<->pq ∈ y3 M target cells:=by
 simp only [l3,y3,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:F1 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma K8 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ l3 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [D9] at hpq
 simp only [y3,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def b7:ℕ:=9223372036854775807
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
def f9 (w:E):Prop :=
 w.lo0=w.lo&&&b7/\w.hi0=w.hi&&&b7/\w.s00=w.s0&&&b7
lemma k5 (x y:ℕ):(x&&&b7)&&&(y&&&b7)=(x&&&y)&&&b7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases b7.testBit r <;> rfl
lemma j4 (x y:ℕ):(x&&&b7)|||(y&&&b7)=(x|||y)&&&b7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases b7.testBit r <;> rfl
lemma m5 (x y:ℕ):(x&&&b7)^^^(y&&&b7)=(x^^^y)&&&b7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases b7.testBit r <;> rfl
structure H where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def b9 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def x6 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k7 (n:ℕ) (f:ℕ->Bool):b9 n f=f n:=by cases n <;> rfl
theorem u7 {α:Type} (n:ℕ) (f:ℕ->α):x6 n f=f n:=by cases n <;> rfl
def e1 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem g9 (x y:Bool):e1 x y=(x||y):=by cases x <;> rfl
def i0 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def u6 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Mu (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i0 ls a b s=true:=by
 unfold i0;simp only [d7]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Lc (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):u6 ls a s=true:=by
 unfold u6;simp only [d7]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d1 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b5 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d1 d w) ih) ws
theorem u3 (d:Bool):b5 d []=0:=rfl
theorem k3 (d:Bool) (w:E) (ws:List E):b5 d (w::ws)=(d1 d w)|||b5 d ws:=rfl
theorem L4 (d:Bool) (l1 l2:List E):b5 d (l1++l2)=b5 d l1|||b5 d l2:=by
 induction l1 with
 | nil=>simp [u3]
 | cons x xs ih=>simp [k3,ih,Nat.or_assoc]
theorem E3 (d:Bool) (ws:List E) (r:ℕ) :
  (b5 d ws).testBit r=ws.any (fun w=>(d1 d w).testBit r):=by
 induction ws with
 | nil=>simp [u3]
 | cons w ws ih=>simp [k3,ih]
def w3 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun c7 sA=>Nat.beq (Nat.lor c7 sA) m60)
  (fun w tl ih =>
   x6 (Nat.land w.hi w.s1) (fun wA =>
   x6 (b5 true tl) (fun suf =>
   fun c7 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b9 (Nat.lor c7 w.s0) (fun r1 =>
      b9 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e1
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) m60))
        (Nat.beq r1 c7))))
     true (Nat.beq (Nat.lor c7 sA) m60))))
  ws
def w5 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (w3 m60 ws 0 0) true (Nat.beq (b5 false ws) m60)
def F9 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Tl (z:ℕ) (ws:List E):F9 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (F9 z xs) true (Nat.beq z x.tt)=_
  rw [d7,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def f4 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (F9 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem K5 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  f4 cell z ws=true:=by
 unfold f4;simp only [d7,Tl]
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
def m8 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem z3 (xs:List E):∀ acc k,m8 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change m8 xs (x::acc) k=_;rw [ih];simp
def g8 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem M3 (target:ℕ) (ws:List E):g8 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g8];rfl
  | cons _ _=>simp [g8]
def k6 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e1 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e1 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def u5 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e1 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b9 (Nat.land a.tt b.tt) fun ab =>
     b9 (Nat.lor a.tt b.tt) fun aob =>
      e1 (Nat.beq a.tt target)
      (e1 (Nat.beq b.tt target)
      (e1 (Nat.beq ab target)
      (e1 (Nat.beq aob target)
      (e1 (Nat.beq ab ngoal)
      (e1 (Nat.beq aob ngoal)
       (b9 (Nat.xor cell a.tt) fun na =>
       b9 (Nat.xor cell b.tt) fun nb =>
        e1 (Nat.beq (Nat.land na b.tt) target)
        (e1 (Nat.beq (Nat.lor na b.tt) target)
        (e1 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b9 (Nat.land a.tt b.tt) fun ab =>
      b9 (Nat.lor a.tt b.tt) fun aob =>
       e1 (Nat.beq a.tt target)
       (e1 (Nat.beq b.tt target)
       (e1 (Nat.beq c.tt target)
       (e1 (Nat.beq (Nat.land ab c.tt) target)
       (e1 (Nat.beq (Nat.lor aob c.tt) target)
       (e1 (Nat.beq (Nat.lor ab c.tt) target)
       (e1 (Nat.beq (Nat.land aob c.tt) target)
       (e1 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (e1 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (e1 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def x3 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem U2 (ws:List E):x3 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change x3 _+1=_+1;rw [ih]
def r6 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (w5 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b5 false c) m60))
  chkT
def c5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def B8 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def d0 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem n8 (ws:List E):c5 ws=b5 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (c5 ws)=Nat.lor w.s0 (b5 false ws);rw [ih]
theorem M9 (ws:List E):B8 ws=b5 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (B8 ws)=Nat.lor w.s1 (b5 true ws);rw [ih]
theorem E9 {ws:List E} (h:∀ w ∈ ws,f9 w) :
  d0 ws=c5 ws&&&b7:=by
 induction ws with
 | nil=>simp [d0,c5]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||d0 ws)=(w.s0|||c5 ws)&&&b7
  rw [hw.2.2,htl,j4]
def E7 (m60 m63:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 b9 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    b9 (Nat.xor zlo zhi) fun zs1 =>
    b9 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (m8 mid post fun m=>m8 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (c5 pre) (c5 mid)) (c5 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (d0 post)) zs00) m63)
def E8 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b9 (Nat.lor x y) fun zc =>
 b9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (E7 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (f4 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def k9 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (E8 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i0 ls a.tt b.tt tt)
def n7 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (k9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (k9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def w2 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (n7 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def J9 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b9 (Nat.xor zlo zhi) fun zs1 =>
 b9 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    b9 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     m8 mid post fun m=>m8 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (c5 post)) zs0) m60)
def K0 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b9 (Nat.lor x y) fun zc =>
 b9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (J9 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (f4 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (K0 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i0 ls a.tt b.tt tt)
def A7 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (v8 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (v8 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def D6 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (A7 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def T9 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b9 (Nat.xor zlo zhi) fun zs1 =>
 b9 (Nat.lor (Nat.lor pmCut (B8 post)) zs1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b9 (Nat.land zlo zs1) fun zs0 =>
   b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b9 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m8 mid post fun m=>m8 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  e1
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>r6 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e1
   (Bool.rec (motive:=fun _=>Bool) false
    (b9 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>r6 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e1
   (Bool.rec (motive:=fun _=>Bool) false
    (b9 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>r6 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>r6 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def U0 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b9 (Nat.lor x y) fun zc =>
 b9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (T9 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (f4 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def x1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (U0 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i0 ls a.tt b.tt tt)
def B6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def F4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (B6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Ac (m60 m63 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a:E) (preCut:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 b9 (Nat.lor (Nat.lor preCut (B8 post)) a.s1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b9 (Nat.xor m60 a.lo) fun zlo =>
   b9 (Nat.xor m60 a.hi) fun zhi =>
   b9 (Nat.land a.hi a.s1) fun zs0 =>
   b9 (Nat.xor m63 a.lo0) fun zlo0 =>
   b9 (Nat.xor m63 a.hi0) fun zhi0 =>
   b9 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m8 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  e1
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>r6 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b9 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>r6 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pza (nw::a::r))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))
def Ad (cell m60 m63 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 b9 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ac m60 m63 guard maxNext sz next a preCut pre post tt pz0)
    (f4 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def C9 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E):Bool :=
 b9 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Ad cell m60 m63 guard maxNext sz pz next ws a preCut pre post tt)
   (u6 ls a.tt tt)
def H2 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (C9 cell m60 m63 guard maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def y4:ℕ:=1267650600228229401496703205375
def Gw {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma B9 {α:Type} (b:Bool) (f:Bool->α):Gw b f=f b:=by
 cases b <;> rfl
def u9 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b9 (x3 ws) fun sz =>
  b9 (Nat.succ nk) fun maxNext =>
   e1 (g8 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (e1 (F4 cell m60 guard maxNext sz ls pz next ws ws [] 0)
        (H2 cell m60 m63 guard maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (w2 cell m60 m63 guard ls pz next ws ws [] 0)
       (D6 cell m60 guard ls pz next ws ws [] 0)
       isSmall)
      (Nat.beq (c5 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def N (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 x6 (Nat.land m60 b7) fun m63 =>
  Gw (Nat.ble m60 y4) fun isSmall =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
    (fun _ _ ws=>g8 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
      (fun _ _ ws=>k6 target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
        (fun _ _ ws=>u5 cell target ngoal ws)
        (fun k2 _=>u9 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih)
        k1)
      k)
def f5 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def i5 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List H :=
 if chkT then (if Nat.beq (b5 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if w5 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem M1 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  r6 m60 chkT chkS next ls pz c=(i5 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold r6 i5;simp only [d7]
 cases chkT <;> cases chkS <;> cases Nat.beq (b5 false c) m60 <;> cases w5 m60 c <;> simp
def f3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List H :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i0 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f4 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b5 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then i5 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then i5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then i5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then i5 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def g5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List H
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d1 d b
  let r:=f5 pre mid post
  f3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  f3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  g5 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def f6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List H
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d1 d a
  g5 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  f6 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def u4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r post:List E):List H :=
 let tt:=Nat.xor cell a.tt
 if !u6 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f4 cell tt ws then [] else
 let m63:=Nat.land m60 b7
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let zlo0:=Nat.xor m63 a.lo0
 let zhi0:=Nat.xor m63 a.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩
 let baseZ:=Nat.lor (Nat.lor preCut (b5 d post)) (if d then a.s1 else zs0)
 (if Nat.ble sz maxNext&&Nat.beq baseZ m60
  then i5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then i5 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def m7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List H
 | [],_,_=>[]
 | a::post,pre,preCut =>
  u4 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  m7 cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (d1 d a))
def h5 (cell m60 guard:ℕ) (nk:ℕ) (st0:H):List H :=
 let sz:=x3 st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b5 false st0.ws) m60 then f6 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  f6 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  m7 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma E4 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem M6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold x1 U0 T9 f3 f5
 simp only [k7,d7,z3,g9,M1,M9,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i0 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f4 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          E4,hd,Bool.and_assoc]
 . cases i0 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f4 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          E4,hd,Bool.and_assoc]
theorem Jm (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   B6 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g5 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (B6 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d7,d7,ih,M6,M6]
  simp only [g5,d1,d7,List.any_append]
  cases (f3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f5 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f5 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem L5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   F4 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (f6 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (F4 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (B6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d7,ih,Jm]
  simp only [f6,d1,d7,List.any_append]
  cases (g5 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Zo (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut:ℕ) (pre post:List E) :
  C9 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next ws a preCut pre post =
   (u4 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold C9 Ad Ac u4
 simp only [k7,d7,z3,g9,M1,M9,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases u6 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases f4 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,E4,hd,Bool.and_assoc]
theorem U3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   H2 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next ws rem pre preCut =
    (m7 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (H2 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut a.s1)) true
   (C9 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next ws a preCut pre post)=_
  rw [d7,ih,Zo]
  simp only [m7,d1,d7,List.any_append]
  cases (u4 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem K3 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) :
  k9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (c5 pre) (c5 mid)) (f5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold k9 E8 E7 f3 f5
 simp only [k7,d7,z3,n8,i5,Bool.false_and]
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
theorem Ij (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut0,
   n7 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (c5 pre) (c5 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [n7] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (n7 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (k9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (k9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [d7,d7] at h
  simp only [g5,d1,d7,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact K3 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact K3 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (c5 pre) (c5 mid)) b.s0=Nat.lor (c5 pre) (c5 (b::mid)):=by
     change ((c5 pre|||c5 mid)|||b.s0)=(c5 pre|||(b.s0|||c5 mid))
     rw [Nat.or_assoc,Nat.or_comm (c5 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Ik (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   w2 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c5 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [w2] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (w2 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (n7 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [d7] at h
  simp only [f6,d1,d7,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (c5 pre) (c5 [])=c5 pre:=by
     change c5 pre|||0=c5 pre;simp
    rw [← h0]
    exact Ij cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (c5 pre) a.s0=c5 (a::pre):=by
     change c5 pre|||a.s0=a.s0|||c5 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem J1 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pre mid post:List E) (isOr:Bool)
  (ha:f9 a) (hb:f9 b) (hpre:∀ w ∈ pre,f9 w) (hmid:∀ w ∈ mid,f9 w)
  (hpost:∀ w ∈ post,f9 w) :
  (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (c5 pre) (c5 mid)) (f5 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  k9 cell m60 (Nat.land m60 b7) guard ls pz next ws a b
   (Nat.lor (d0 pre) (d0 mid)) pre mid post isOr=true:=by
 unfold k9 E8 E7 f3 f5
 simp only [k7,d7,z3,n8,i5,Bool.false_and]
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
 have hpm0:Nat.lor (d0 pre) (d0 mid)=(Nat.lor (b5 false pre) (b5 false mid))&&&b7:=by
  change d0 pre|||d0 mid=(b5 false pre|||b5 false mid)&&&b7
  rw [E9 hpre,E9 hmid,n8,n8,j4]
 have hpost0:d0 post=b5 false post&&&b7:=by
  rw [E9 hpost,n8]
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil] at h ⊢
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0)) =
       (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))&&&b7:=by
      change (a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)) =
       ((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&b7
      rw [ha.1,hb.1,ha.2.1,hb.2.1,k5,k5,m5,k5]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d0 pre) (d0 mid)) (d0 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 b7)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b5 false pre|||b5 false mid)&&&b7)|||(b5 false post&&&b7)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&b7)=m60&&&b7
      rw [j4,j4];exact congrArg (·&&&b7) hm60'
     have hp':i0 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':f4 cell (Nat.land a.tt b.tt) ws=true:=by
      simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0)) =
       (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))&&&b7:=by
      change (a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)) =
       ((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&b7
      rw [ha.1,hb.1,ha.2.1,hb.2.1,j4,j4,m5,k5]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d0 pre) (d0 mid)) (d0 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 b7)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b5 false pre|||b5 false mid)&&&b7)|||(b5 false post&&&b7)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&b7)=m60&&&b7
      rw [j4,j4];exact congrArg (·&&&b7) hm60'
     have hp':i0 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':f4 cell (Nat.lor a.tt b.tt) ws=true:=by
      simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Hh (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) (ha:f9 a) (hpre:∀ w ∈ pre,f9 w) :
  ∀ rem mid,(∀ w ∈ rem,f9 w)->(∀ w ∈ mid,f9 w) ->
   (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (c5 pre) (c5 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   n7 cell m60 (Nat.land m60 b7) guard ls pz next ws a pre rem mid
    (Nat.lor (d0 pre) (d0 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g5] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:f9 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,f9 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g5,d1,d7,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (n7 cell m60 (Nat.land m60 b7) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (d0 pre) (d0 mid)) b.s00)) true
    (k9 cell m60 (Nat.land m60 b7) guard ls pz next ws a b (Nat.lor (d0 pre) (d0 mid)) pre mid post true))
   true
   (k9 cell m60 (Nat.land m60 b7) guard ls pz next ws a b (Nat.lor (d0 pre) (d0 mid)) pre mid post false)=true
  rw [d7,d7]
  rcases h with (hf | ht) | hr
  . rw [J1 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [J1 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (c5 pre) (c5 mid)) b.s0=Nat.lor (c5 pre) (c5 (b::mid)):=by
     change ((c5 pre|||c5 mid)|||b.s0)=(c5 pre|||(b.s0|||c5 mid))
     rw [Nat.or_assoc,Nat.or_comm (c5 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (d0 pre) (d0 mid)) b.s00=Nat.lor (d0 pre) (d0 (b::mid)):=by
     change ((d0 pre|||d0 mid)|||b.s00)=(d0 pre|||(b.s00|||d0 mid))
     rw [Nat.or_assoc,Nat.or_comm (d0 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Hi (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre,(∀ w ∈ rem,f9 w)->(∀ w ∈ pre,f9 w) ->
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c5 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   w2 cell m60 (Nat.land m60 b7) guard ls pz next ws rem pre (d0 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [f6] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:f9 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,f9 w:=fun w hw=>hrem w (by simp [hw])
  simp only [f6,d1,d7,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (w2 cell m60 (Nat.land m60 b7) guard ls pz next ws rest (a::pre) (Nat.lor (d0 pre) a.s00)) true
   (n7 cell m60 (Nat.land m60 b7) guard ls pz next ws a pre rest [] (d0 pre))=true
  rw [d7]
  rcases h with hi | hr
  . have h0:Nat.lor (c5 pre) (c5 [])=c5 pre:=by change c5 pre|||0=c5 pre;simp
    have h00:Nat.lor (d0 pre) (d0 [])=d0 pre:=by change d0 pre|||0=d0 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Hh cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (c5 pre) a.s0=c5 (a::pre):=by
     change c5 pre|||a.s0=a.s0|||c5 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (d0 pre) a.s00=d0 (a::pre):=by
     change d0 pre|||a.s00=a.s00|||d0 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem J0 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  v8 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold v8 K0 J9 f3 f5
 simp only [k7,d7,z3,n8,i5,Bool.false_and]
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
 . cases i0 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f4 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b5 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i0 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f4 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b5 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Hg (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   A7 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (A7 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (v8 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (v8 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [d7,d7,ih,J0 cell m60 guard maxNext,J0 cell m60 guard maxNext]
  simp only [g5,d1,d7,List.any_append]
  cases (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f5 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f5 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem I6 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   D6 cell m60 guard ls pz next ws rem pre preCut =
    (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (D6 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (A7 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [d7,ih,Hg cell m60 guard maxNext]
  simp only [f6,d1,d7,List.any_append]
  cases (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Ld (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:H) :
  u9 cell target m60 (Nat.land m60 b7) isSmall guard nk next st0.ls st0.pz st0.ws=true ->
   (g8 target st0.ws||(h5 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true:=by
 unfold u9 h5
 simp only [k7,g9,d7,L5,U3,n8,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (x3 st0.ws) (Nat.succ (Nat.succ nk))
   . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,Bool.or_eq_true] at hrest ⊢
     exact hrest
   . simp only [hsz,↓reduceIte] at hrest ⊢
     cases hc:Nat.beq (b5 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte] at hrest ⊢
       have hlen:=Nat.beq_eq.mp hsz
       rw [hlen]
       cases isSmall
       . simp only [↓reduceIte,Bool.false_eq_true] at hrest
         exact Ik cell m60 (Nat.land m60 b7) guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] 0 hrest
       . simp only [↓reduceIte] at hrest
         rw [I6 cell m60 guard (Nat.succ nk)] at hrest
         exact hrest
theorem Jf (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:H)
  (hlow:∀ w ∈ st0.ws,f9 w) :
  (g8 target st0.ws||(h5 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true ->
   u9 cell target m60 (Nat.land m60 b7) isSmall guard nk next st0.ls st0.pz st0.ws=true:=by
 unfold u9 h5
 simp only [k7,g9,d7,L5,U3,n8,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (x3 st0.ws) (Nat.succ (Nat.succ nk))
   . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,Bool.or_eq_true] at hrest ⊢
     exact hrest
   . simp only [hsz,↓reduceIte] at hrest ⊢
     cases hc:Nat.beq (b5 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte] at hrest ⊢
       have hlen:=Nat.beq_eq.mp hsz
       rw [hlen] at hrest
       cases isSmall
       . simp only [↓reduceIte,Bool.false_eq_true]
         exact Hi cell m60 guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
       . simp only [↓reduceIte]
         rw [I6 cell m60 guard (Nat.succ nk)]
         exact hrest
theorem L9 (cell target ngoal m60 guard k:ℕ) (ls pz:ℕ) (ws:List E) :
  N cell target ngoal m60 guard (k+3) ls pz ws =
   u9 cell target m60 (Nat.land m60 b7) (Nat.ble m60 y4) guard (k+2)
    (N cell target ngoal m60 guard (k+2)) ls pz ws:=by
 unfold N;rw [u7,B9]
theorem w1 (cell target ngoal m60 guard k:ℕ) (L:List H)
  (h1:L.all (fun s=>!g8 target s.ws)=true)
  (h2:(L.flatMap (h5 cell m60 guard (k+2))).all
   (fun s=>!N cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!N cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [L9]
 have hng:g8 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [Bool.not_eq_true']
 cases h:u9 cell target m60 (Nat.land m60 b7) (Nat.ble m60 y4) guard (k+2)
   (N cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws
 . rfl
 . exfalso
   have himp:=Ld cell target m60 (Nat.ble m60 y4) guard (k+2)
    (N cell target ngoal m60 guard (k+2)) s h
   rw [hng,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨c,hc,hnc⟩:=himp
   have hm:c ∈ L.flatMap (h5 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def O (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def V (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (O l)) guard) guard &&
 Nat.beq (b5 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then w5 m60 l else true)
end FastEval
section Soundness
def y9 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a8 x l<=1/\(a8 x l=1->P l)
structure c9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=i8 pairs w.tt
 hhi:w.hi=i7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&b7
 hhi0:w.hi0=w.hi&&&b7
 hs00:w.s00=w.s0&&&b7
 ha:y9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:y9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Ko {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c9 M pairs lanes w):f9 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c9 M pairs lanes w) :
  y9 w.c lanes.length (fun l=>d3 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ u2 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,y2]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=F5 ha1 hb1
 refine ⟨h1,fun he=>(j0 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma v7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma A8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Qz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c9 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0&&&b.lo0,a.hi0&&&b.hi0,(a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [h9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Mg]
 . rw [ha.hhi,hb.hhi,Me]
 . dsimp only;rw [ha.hlo0,hb.hlo0,k5]
 . dsimp only;rw [ha.hhi0,hb.hhi0,k5]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,k5,k5,m5,k5]
 . refine ⟨u2 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [y2]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=F5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h9]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨x7 ha.hb.1,fun l hl=>?_⟩
   rw [n3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=F0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h9,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma bT {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c9 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0|||b.lo0,a.hi0|||b.hi0,(a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [i4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Tk]
 . rw [ha.hhi,hb.hhi,Tj]
 . dsimp only;rw [ha.hlo0,hb.hlo0,j4]
 . dsimp only;rw [ha.hhi0,hb.hhi0,j4]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,j4,j4,m5,k5]
 . refine ⟨x7 ha.ha.1,fun l hl=>?_⟩
   rw [n3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=F0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u2 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [y2]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=F5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i4]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,n4 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,n4 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ra {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&b7
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  let lo0:=m63^^^a.lo0
  let hi0:=m63^^^a.hi0
  c9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,lo0,hi0,lo0&&&(lo0^^^hi0),a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Mh (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Mf (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i2]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . dsimp only;rw [ha.hlo0,m5]
 . dsimp only;rw [ha.hhi0,m5]
 . dsimp only;rw [ha.hlo0,ha.hhi0,m5,m5,m5,k5]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i2]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases b7.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [y1 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [y1 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Ho {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a8 (a.c&&&b.c) l<=a8 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,n3,y2]
 . exact Ic h1 h2 h3 h4
 . exact Il h1 h2 h3 h4
lemma Lp (M p q a b z:ℕ) (hz:z ∈ c3 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Pc (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d6 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d6,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma y5 (M p q a b z:ℕ) (hz:z ∈ c3 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Kr (M p q a b z:ℕ) (hz:z ∈ c3 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma u0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (h:e4 (c3 M) (d6 M) target zs (ws.map E.tt).toFinset) :
  b5 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [E3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Hm (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Lp M pairs[r].1 pairs[r].2) (Pc M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [x9 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [x9 (hwf w hw)] at hwr;simp [hr] at hwr
lemma v9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (h:e4 (c3 M) (d6 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  b5 false ws=2^pairs.length - 1:=by
 have hcard_le:=n2 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [E3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=D8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (y5 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [v7 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [v7 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Hd {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),e4 (c3 M) (d6 M) target zs s->s.card=zs.length ->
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
  have htcard:=n2 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=D8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (y5 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases y5 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases y5 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Kr M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=D8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (y5 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma B1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c9 M pairs lanes w)
  (R S:Finset ℕ) (c7 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),c7.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->c7.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor c7 sA) (b5 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d9,d9]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,E3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x9 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x9 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d1 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d1 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [x9 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Hj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (c7 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),c7.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->c7.testBit r=false/\sA.testBit r=false) ->
   w3 (2^pairs.length - 1) ws c7 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S c7 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor c7 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d9];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S c7 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (x6 (Nat.land w.hi w.s1) (fun wA=>x6 (b5 true rest) (fun suf =>
   fun c7 sA=>Bool.rec (b9 (Nat.lor c7 w.s0) (fun r1=>b9 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e1
     (Bool.rec false (w3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (w3 (2^pairs.length - 1) rest c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (w3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (w3 (2^pairs.length - 1) rest c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 c7))))
    true (Nat.beq (Nat.lor c7 sA) (2^pairs.length - 1))))) c7 sA=true
  simp only [u7,k7,d7]
  by_cases hdone:Nat.beq (Nat.lor c7 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor c7 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d9,Nat.testBit_lor,v7 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->c7.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d9,Nat.testBit_lor,e5,A8 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor c7 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d9,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d9,Nat.testBit_lor,v7 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),c7.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d9,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d9,Nat.testBit_lor,e5,A8 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor c7 w.s0) c7=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor c7 w.s0=c7:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),c7.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d9,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d9,Nat.testBit_lor,v7 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d9,Nat.testBit_lor,e5,A8 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=B1 rest hwf_r (R.erase w.tt) (S.erase w.tt) c7 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) c7 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor c7 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d9,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d9,Nat.testBit_lor,v7 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d9,Nat.testBit_lor,e5,A8 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=B1 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c7 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c7 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,g9,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=B1 rest hwf_r R (S.erase w.tt) c7 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) c7 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=B1 rest hwf_r (R.erase w.tt) S (Nat.lor c7 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor c7 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma D7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (h:e4 (c3 M) (d6 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  w5 (2^pairs.length - 1) ws=true:=by
 unfold w5;rw [d7]
 by_cases h0:Nat.beq (b5 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=n2 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=v9 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Hd hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Hj ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma J6 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e4 (c3 M) (d6 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k6 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=A6 hnd h
  simp [k6,g9,ha]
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
     simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k6,g9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k6,g9,Bool.or_eq_true,Nat.beq_eq,e5];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k6,g9,Bool.or_eq_true,Nat.beq_eq,d9];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=A6 hnd hs'
    simp only [d6,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k6,g9,hx,hae]
lemma Ih {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e4 (c3 M) (d6 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  u5 M target (M^^^target) ws=true:=by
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
 . have hr1:=J6 hnd h h1
   cases ws with
   | nil=>simp [k6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [u5,k6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k6,g9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [u5,k7,g9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k6] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=n2 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e0,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [u5,g9,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [u5,k7,g9,Bool.or_eq_true,Nat.beq_eq,e5,d9,u8]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [c3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [u5,k7,g9,Bool.or_eq_true,Nat.beq_eq,e5,d9]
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
def d5 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a8 w.c l).sum
lemma Hv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d5 ws l<=((ws.map E.tt).toFinset.filter (fun t=>d3 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d5]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l5 hwf_w).2 l hl
  simp only [d5,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>d3 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d3 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d5 at iht;omega
  . have hc0:a8 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a8 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e9 (c3 M_l) (d6 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,e2 M_l av (w.tt&&&M_l)) /\
   a8 pz l+lb_l+d5 ws l=32+u+k
lemma y0 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (c3 p.1) (d6 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (hinv:j3 avM_fn lanes k pz ws)
  (htr:e4 (c3 M) (d6 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [v5 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e2 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=He hsub_l ht0_l ht1_l zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=K6 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (M0 hb_all (by omega))
 have hfc:=Hv hnd hwf hl
 omega
lemma Hs {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:H),
   (c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (b5 d l1)) (f5 pre (l1.reverse++acc) post) post false \/
    c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (b5 d l1)) (f5 pre (l1.reverse++acc) post) post true) ->
   c ∈ g5 cell m60 guard d maxNext sz ls pz ws a (d1 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,g5,List.mem_append,List.reverse_nil,u3,d9,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,g5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k3,d9,Nat.or_assoc] using hc
lemma Ht {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:H),
   (c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (b5 d l0)) (b5 d l1)) (f5 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ f3 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (b5 d l0)) (b5 d l1)) (f5 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ f6 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,f6,List.mem_append,List.reverse_nil,u3,d9,Nat.or_zero] at hc ⊢
  left;exact Hs l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,f6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,k3,d9,Nat.or_assoc] using hc
lemma Je {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:H),
   c ∈ u4 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (b5 d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ m7 cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m7,List.mem_append,List.reverse_nil,u3,d9,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m7,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k3,d9,Nat.or_assoc] using hc
lemma K7 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d5 l1 l=d5 l2 l :=
 (hp.map _).sum_eq
lemma Hk {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c9 M pairs lanes a) (hwf_b:c9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ c3 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j3 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a8 pz l)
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
  j3 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a8 pz0 l<=62 /\
   a8 pz0 l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l):=by
 have hac_bl:=l5 hwf_a
 have hbc_bl:=l5 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=x7 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact u2 (u2 hwf_a.ha.1 hwf_b.ha.1) (x7 hwf_a.hb.1)
  . exact u2 (x7 hwf_a.ha.1) (u2 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a8 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,n3,y2]
  . exact Jc h1 h2 h3 h4
  . exact Jg h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a8 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [n3]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (F0 h1 h2).1
 have hadd:=I9 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h6 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Ho hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a8 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a8 ((pz+(a.c&&&b.c)) - nw.c) l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:a8 (a.c&&&b.c) l<=a8 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e9 (c3 M_l) (d6 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e2 M_l av' (w.tt&&&M_l)) /\
    a8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d5 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d5 ws l=a8 a.c l+a8 b.c l+d5 r l:=by
   rw [K7 hperm l];simp only [d5,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d5 (nw::r) l=a8 nw.c l+d5 r l:=by
   simp only [d5,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a8 a.c l=0/\a8 b.c l=0
  . rcases J4 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,J3 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a8 (a.c&&&b.c) l=0:=by rw [n3,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,J7 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a8 (a.c&&&b.c) l=0:=by rw [n3,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a8 a.c l=1\/a8 b.c l=1:=by omega
    have hz_in:e2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (j0 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h9,h0];left;simp
         . rw [i4,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [i4,h1,Nat.or_comm,n4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (j0 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h9,h0];left;simp
         . rw [i4,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h9,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [i4,h1,n4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Jb hca1 hcb1).2 hone
      rw [n3] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d5 (nw::b::r) l=a8 b.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d5 (nw::a::r) l=a8 a.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d5 (nw::a::b::r) l=a8 a.c l+a8 b.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Hq {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d6 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j3 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a8 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j3 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a8 pz0 l<=62/\a8 pz0 l=a8 pz l - a8 a.c l):=by
 have hac_bl:=l5 hwf_a
 have hsub0:=h6 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e9 (c3 M_l) (d6 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e2 M_l av' (w.tt&&&M_l)) /\
    a8 (pz - a.c) l+lb_l+d5 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d5 ws l=a8 a.c l+d5 r l:=by
   rw [K7 hperm l];simp only [d5,List.map_cons,List.sum_cons]
  have hsum_nwr:d5 (nw::r) l=a8 a.c l+d5 r l:=by
   simp only [d5,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a8 a.c l=0
  . rcases J5 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,J3 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,J8 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a8 a.c l=1:=by omega
    have hz_in:e2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,y1 (hL_sub _ hmem)]
     rcases (j0 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=h6 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d5 (nw::a::r) l=a8 a.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Kl {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (c3 p.1) (d6 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (hinv:j3 avM_fn lanes (k+3) pz ws)
  (hpor:i6 (c3 M) (d6 M) target ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ h5 M (2^pairs.length - 1) (g1 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c9 M pairs lanes w) /\
    j3 avM_fn lanes (k+2) c.pz c.ws /\
    i6 (c3 M) (d6 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=v6 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=A6 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=v6 htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=n2 htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32<=a8 pz l :=
   (v5 lanes.length pz hinv.1).mp (y0 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g1 lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ i5 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold i5;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=D7 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=v9 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
      z ∈ c3 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b5 d cws=m60) ->
      ∃ c ∈ f6 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c9 M pairs lanes w) /\
        j3 avM_fn lanes (k+2) c.pz c.ws /\
        i6 (c3 M) (d6 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:c9 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c9 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:f4 M z ws=true :=
      K5 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i0 ls a.tt b.tt z=true:=Mu ls a.tt b.tt z hpor_ab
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
     have hwf_nw:c9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 zlo0 zhi0 zs00 za zb zc nw ⊢
      . subst hz_eq;exact Qz hwf_a hwf_b
      . subst hz_eq;exact bT hwf_a hwf_b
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
     have hli:=Hk (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c9 M pairs lanes w) /\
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
     have hstep_inv':j3 avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=y0 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [v5 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(v5 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a8 cpz l<=a8 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=l5 hwf_a;have hbc_bl:=l5 hwf_b
       have h31:∀ j < lanes.length,31<=a8 pz0 j:=by
        intro j hj
        have hq:a8 pz0 j+a8 nw.c j=a8 pz j+a8 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(l5 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(h6 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(h6 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=h6 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=h6 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b5 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) (b5 d post)=b5 d r:=by
      simp [r,L4,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ f3 M m60 gd d (k+3) ws.length ls pz ws a b (d1 d a) (d1 d b)
       (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) r post isOr:=by
      unfold f3
      have hpor':i0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e5,d9,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,e5,d9,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':f4 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e5,d9,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) (b5 d post)) (if d then zs1 else zs0) =
        d1 d nw|||b5 d r:=by
       rw [hbase_cut,d9,Nat.or_comm];cases d <;> rfl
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
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) (b5 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d1 d nw|||b5 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e5,d9,u8] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d1 d nw|||b5 d r) m60=true:=by simpa [Nat.beq_eq,k3] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||b5 d r) (d1 d b)) m60=true:=by
         rw [Nat.beq_eq,d9,← hcut,k3,k3]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (d1 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||b5 d r) (d1 d a)) m60=true:=by
         rw [Nat.beq_eq,d9,← hcut,k3,k3]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (d1 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ f6 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ f6 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Ht l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:f5 (l0.reverse++[]) l1.reverse post=r:=by simp [f5,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold h5;simp only [U2]
    split_ifs with htight hcut0
    . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b5 false cws=m60:=by
       intro cws hnc hwfc hfc
       have hwr:ws.length<=rest.card+2:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
        have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
        have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
       have hclen:cws.length=k+3:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
       exact v9 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
      have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=N0 hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (M7 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
    . exfalso
      have h0:=v9 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      simp [h0] at hcut0
    . have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=N0 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>u0 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (M7 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>u0 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:f4 M z ws=true :=
     K5 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:u6 ls a.tt z=true:=Lc ls a.tt z (by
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
    have hwf_a:c9 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let m63:=m60&&&b7
    let zlo0:=m63^^^a.lo0
    let zhi0:=m63^^^a.hi0
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
    have hwf_nw:c9 M pairs lanes nw:=by
     subst hzeq
     exact Ra (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Hq (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,c9 M pairs lanes w:=by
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
    have hcpz_gd:cpz&&&gd=gd:=y0 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [v5 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(v5 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l5 hwf_a
       have hsa:=h6 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:b5 true cws=m60:=u0 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (b5 true l0)) (b5 true post)=b5 true r:=by
     simp [r,L4]
    have hun:⟨z,cpz,cws⟩ ∈ u4 M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (b5 true l0)) r post:=by
     unfold u4
     have hpor':u6 ls a.tt (Nat.xor M a.tt)=true:=by simpa [u8,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':f4 M (Nat.xor M a.tt) ws=true:=by simpa [u8,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
       Nat.xor (Nat.land m60 b7) a.lo0,Nat.xor (Nat.land m60 b7) a.hi0,
       Nat.land (Nat.xor (Nat.land m60 b7) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 b7) a.lo0) (Nat.xor (Nat.land m60 b7) a.hi0)),
       a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq,m63,zlo0,zhi0]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b5 true l0)) (b5 true post)) a.s1=d1 true nw|||b5 true r:=by
      rw [hbase_cut,d9,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d1 true nw|||b5 true r) m60=true:=by simpa [Nat.beq_eq,k3] using hcut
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
    have hmem_un:⟨z,cpz,cws⟩ ∈ m7 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ m7 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Je l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold h5;simp only [U2]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Ja {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (c3 p.1) (d6 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c9 M pairs lanes w) ->
   j3 avM_fn lanes k pz ws ->
   i6 (c3 M) (d6 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   N M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=A6 hnd hpor
  simp [N,u7,B9,M3,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   unfold N;rw [u7,B9]
   exact J6 hnd (v6 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    unfold N;rw [u7,B9]
    exact Ih hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (v6 hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    rw [L9]
    apply Jf M target (2^pairs.length - 1) (Nat.ble (2^pairs.length - 1) y4) (g1 lanes.length) (k+2)
     (N M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) (k+2)) ⟨ls,pz,ws⟩
     (fun w hw=>Ko (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [M3,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Kl hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def l7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*l7 tt rest
def l8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*l8 tt rest
lemma Hx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  y9 (l7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [l7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold l7
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*l7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [h7]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*l7 tt rest)/64 =
       l7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Hy (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  y9 (l8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [l8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold l8
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [h7]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l8 tt rest)/64 =
       l8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma M5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c9 M pairs lanes w) (hlen:ws.length<=63) :
  O ws < 64^lanes.length /\
  ∀ l < lanes.length,a8 (O ws) l=d5 ws l/\d5 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [O,d5,B0],by simp [d5]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l5 hwf_w
  have hadd:=I9 lanes.length w.c (O rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a8 (w.c+O rest) l=a8 w.c l+d5 rest l /\
   a8 w.c l+d5 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def d8:ℕ:=36
def d4:ℕ:=68719476735
def e3:ℕ:=6594475654
lemma Kv:d4=2^d8 - 1:=by decide +kernel
lemma n6 (r:ℕ):d4.testBit r=decide (r < d8):=by
 rw [Kv,Nat.testBit_two_pow_sub_one]
def O5:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def iR (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def m6:List (List Bool):=O5.map iR
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def H3 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def B2 (M k:ℕ):Prop:=¬ e6 (c3 M) (d6 M) (e3&&&M) k (H3 M)
def x2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (i8 pairs w.tt)&&Nat.beq w.hi (i7 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo b7)&&Nat.beq w.hi0 (Nat.land w.hi b7) &&
 Nat.beq w.s00 (Nat.land w.s0 b7) &&
 Nat.beq w.a (l7 w.tt lanes)&&Nat.beq w.b (l8 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v4 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=i8 pairs w
 let hi:=i7 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo b7
 let hi0:=Nat.land hi b7
 let s00:=Nat.land s0 b7
 let a:=l7 w lanes
 let b:=l8 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def j1:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j1 xs acc else j1 xs (x::acc)
lemma M2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:x2 M pairs lanes w=true):c9 M pairs lanes w:=by
 unfold x2 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e5,d9,u8] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Hx w.tt lanes
 . rw [hb];exact Hy w.tt lanes
def g0 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d2 (E:List (List Bool)) (i:ℕ):ℕ:=m9 (E.map fun w=>w.getD i false)
theorem Ji (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j9 (E:List (List Bool)) (i r:ℕ) :
  (d2 E i).testBit r=(E.getD r []).getD i false:=by
 rw [d2,E6,Ji]
theorem F3 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem F2 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Jk {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g0 w g).getD i false=w.getD i false:=by
 simp only [g0,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Jj {w:List Bool} {g:Gate} :
  (g0 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g0,List.getD_eq_getElem?_getD]
theorem L6 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g0 w g)).getD r []=if r < E.length then g0 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem F6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d2 (E.map (fun w=>g0 w g)) i=d2 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,j9,L6]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Jk (by rw [hl _ (F3 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [F2 (Nat.le_of_not_lt h)]
theorem Jz {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):d2 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (F3 h)];exact hi)
 . rw [F2 (Nat.le_of_not_lt h)];rfl
theorem Lo {E:List (List Bool)} (hN:E.length=d8) (i r:ℕ) (hr:d8<=r) :
  (d2 E i).testBit r=false:=by
 rw [j9,F2 (by omega)];rfl
lemma M8 {x:ℕ} (hx:∀ r,d8<=r->x.testBit r=false):x&&&d4=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,n6]
 by_cases h:r < d8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma O7 {x:ℕ} (hx:∀ r,d8<=r->x.testBit r=false):x|||d4=d4:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,n6]
 by_cases h:r < d8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def F7 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem m3 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d8<=r->z.testBit r=false)) :
  d2 (E.map (fun w=>g0 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,L6]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Jj (w:=E.getD r []) (g:=g)
   rw [hl _ (F3 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Kc {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d8) (av:Finset ℕ) (hinv:∀ i,e2 d4 av (d2 E i))
  (g:Gate) (hg:F7 g) :
  ∃ z,(e2 d4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c3 d4 a b) \/
    (∃ a ∈ av,z ∈ d6 d4 a)) /\
   d2 (E.map (fun w=>g0 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Lo hN
 have hmk:∀ r,d8<=r->d4.testBit r=false:=fun r hr=>by rw [n6];simp;omega
 have hmk':∀ r,r < d8->d4.testBit r=true:=fun r hr=>by rw [n6];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d4,Or.inl (Or.inr (Or.inl rfl)),m3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),m3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d4,Or.inl (Or.inr (Or.inl rfl)),m3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d2 E i,Or.inl (hinv i),m3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨d2 E i,Or.inl (hinv i),m3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨d4^^^d2 E i,?_,m3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d4^^^d2 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d4^^^d2 E i=d4
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d2 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d2 E i&&&d2 E j,?_,m3 hl hN _ _ ?_⟩
    . by_cases hz0:d2 E i&&&d2 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d2 E i&&&d2 E j=d4
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,M8 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,M8 (hi i)];exact hinv i
            . by_cases he:d2 E i=d2 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d2 E i|||d2 E j,?_,m3 hl hN _ _ ?_⟩
    . by_cases hz0:d2 E i|||d2 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d2 E i|||d2 E j=d4
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,O7 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,O7 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d2 E i=d2 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d4^^^d2 E i,?_,m3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d4^^^d2 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d4^^^d2 E i=d4
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d2 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def z4 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g0 w g)) E
theorem Kk (gs:List Gate) :
  ∀ E,z4 gs E=E.map (fun w=>gs.foldl g0 w):=by
 induction gs with
 | nil=>intro E;simp [z4]
 | cons g gs ih=>intro E;show z4 gs (E.map (fun w=>g0 w g))=_;rw [ih,List.map_map];rfl
theorem Le (gs:List Gate) (hg:∀ g ∈ gs,F7 g)
  (ht0:e3≠0) (ht1:e3≠d4) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=d8 ->
   (∀ i,e2 d4 av (d2 E i))->∀ o,d2 (z4 gs E) o=e3 ->
   e6 (c3 d4) (d6 d4) e3 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Kc hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g0 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g0,hl w0 hw0]
  have hN':(E.map (fun w=>g0 w g)).length=d8:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,e2 d4 av (d2 (E.map (fun w=>g0 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [F6 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,e2 d4 (insert z av) (d2 (E.map (fun w=>g0 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [F6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,e2 d4 (insert z av) (d2 (E.map (fun w=>g0 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [F6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma fU:m6.length=d8:=by decide +kernel
lemma U1:∀ w ∈ m6,w.length=12:=by decide +kernel
lemma E0:e3≠0/\e3≠d4/\e3&&&d4=e3:=by decide +kernel
lemma Md:(List.range 12).all (fun i =>
  let x:=d2 m6 i
  Nat.beq x 0||Nat.beq x d4||(F.map (fun u=>Nat.land u d4)).contains x)=true:=by decide +kernel
lemma Mc:m9 (O5.map (fun p=>(6594475654:ℕ).testBit (6*p.1.val+p.2.val)))=e3:=by decide +kernel
def n5 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ii (i j w k:Nat) :
  (n5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [n5]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [n5,if_pos h] using h
   . simp only [n5,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [n5,if_pos h] using h.symm
   . simp only [n5,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold n5
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e7:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>n5 i j (e7 xs w)
def E2:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (E2 xs)
theorem x8 (xs:List (Nat×Nat)) (w k:Nat) :
  (e7 xs w).testBit k=w.testBit (E2 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ii i j _ k).trans (ih _)
theorem If (xs:List (Nat×Nat)):Function.Injective (e7 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(E2 xs).surjective k
 simpa only [x8] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ie (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a&&&b)=e7 xs a&&&e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x8,Nat.testBit_land]
theorem It (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a|||b)=e7 xs a|||e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x8,Nat.testBit_lor]
theorem Ig (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a^^^b)=e7 xs a^^^e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x8,Nat.testBit_xor]
theorem Hz (xs:List (Nat×Nat)):e7 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [x8]
theorem Hu (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  e6 (c3 m) (d6 m) g k s ->
  e6 (c3 (e7 xs m)) (d6 (e7 xs m))
   (e7 xs g) k (s.image (e7 xs)):=by
 let f:=e7 xs
 have fi:Function.Injective f:=If xs
 have z0:f 0=0:=Hz xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Ie xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (It xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ig xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def f1 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def J (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e6 (c3 M) (d6 M) (e3&&&M) k (f1 M A)
def w8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::w8 xs (am/2) else w8 xs (am/2)
def B (am:ℕ):List ℕ:=w8 F am
theorem a5 {M k:ℕ} (h:J M F k):B2 M k:=h
theorem Kp {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):f1 M A ⊆ f1 M A':=by
 intro x hx
 simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem I7 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':J M A' k):J M A k :=
 fun hb=>h' (A9 hb (Kp h))
theorem b6 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':J M A' k):J M A k :=
 I7 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem L3 (L:List ℕ):∀ (am a:ℕ),a ∈ w8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [w8] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [w8] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem a6 (am:ℕ) {M k:ℕ} (h:B2 M k):J M (B am) k :=
 I7 (fun a ha=>L3 F am a ha) h
def U (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ f1 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i6 (c3 M) (d6 M) (e3&&&M) 0 zs S
theorem l4 {M K:ℕ} {A:List ℕ} (h:U M A K []) :
  J M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Iz hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem c6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K req) (h2:U M A K (w::req)):U M A K req:=by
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
   simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def b8 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def T (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=l3 M target (List.range d8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j1 raw []).map (v4 pairs lanes)
def l6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=l3 M target (List.range d8)
 Nat.beq (Nat.land M d4) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (x2 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem K2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>b8 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (O l),l⟩:H))).all
   (fun s=>!N M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  U M A K req:=by
 unfold l6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,u8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l3 M target (List.range d8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K8 M target (List.range d8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (c3 p.1) (d6 p.1) (target&&&p.1) (p.2 - 1) (f1 p.1 A):=by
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
 have hwf_l:∀ w ∈ l,c9 M pairs lanes w:=fun w hw =>
  M2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i6 (c3 M) (d6 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=v6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n2 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=M5 hwf_l (by omega)
 have hsub_bi:=h6 lanes.length (k0 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j3 (fun M'=>f1 M' A) lanes K (binit - O l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,f1 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - O l)&&&guard=guard:=by
  rw [hguard]
  exact y0 (avM_fn:=fun M'=>f1 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u0 hpairs hwf_l htr'
    rw [hl,u3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d8
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,n6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d8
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
         rw [Nat.testBit_land,n6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,D9,y3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u0 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact v9 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact D7 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:b8 M req l=true:=by
  simp only [b8,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>b8 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Ja (avM_fn:=fun M'=>f1 M' A) ht0 ht1 hpairs hL_props K 0
  (binit - O l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (O l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !N M target ngoal m60 guard K 0 (binit - O l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Km (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e7 xs M=M')
  (hT:e7 xs (e3&&&M)=e3&&&M')
  (hA:(f1 M A).image (e7 xs)=f1 M' A')
  (h:J M' A' k):J M A k:=by
 intro hb
 have hb':=Hu xs M (e3&&&M) k (f1 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
def X (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=l3 M target (List.range d8)
 Nat.beq (Nat.land M d4) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Iw (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l6 M target ngoal m60 guard binit K lanes inpw A =
   (X M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (x2 M (l3 M target (List.range d8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem K9:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j1 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [j1]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [j1,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [j1,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Ix:∀ (xs acc:List ℕ),acc.Nodup->(j1 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j1];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j1,if_pos hc];exact ih acc h
  . rw [j1,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Aa (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v4 pairs lanes w).tt=w:=by simp [v4,u7]
theorem Kj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v4 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Aa]
theorem M4 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (T M target lanes A).map E.tt =
   j1 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Kj _ _ _
theorem Ka {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  x2 M pairs lanes (v4 pairs lanes y)=true:=by
 unfold x2 v4
 simp only [u7,hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem L7 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ T M target lanes A) :
  ∃ x ∈ A,w=v4 (l3 M target (List.range d8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [T,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(K9 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem E1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:X M target ngoal m60 guard binit K lanes=true) :
  l6 M target ngoal m60 guard binit K lanes (T M target lanes A) A=true:=by
 rw [Iw,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [M4];exact Ix _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=L7 hw
   exact Ka (by rw [e5,e5,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((T M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [M4]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (K9 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=L7 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,(Aa _ _ _).symm⟩)
def w9:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::w9 ws (m/2) else w9 ws (m/2)
theorem B3 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a4 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Hn {M:ℕ} {req:List ℕ} {I l:List E}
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
theorem c1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:(((a4 M req (T M target lanes A)).filter
   (fun l=>b8 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (O l),l⟩:H))).all
   (fun s=>!N M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  U M A K req:=by
 have hchkA:=E1 (A:=A) hchk
 apply K2 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (T M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [b8,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a4 M req (T M target lanes A):=Hn hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] (T M target lanes A)).filter
   (V m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (O l),l⟩:H))).all
   (fun s=>!N M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  J M A K:=by
 refine l4 (c1 (req:=[]) hchk hL ?_)
 simpa [b8] using hRoots
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Kq ha hl
theorem Jh {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>b8 M req l&&V m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ i6 (c3 M) (d6 M) target 0 zs (l.map E.tt).toFinset) :
  U M A K req:=by
 unfold l6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,u8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l3 M target (List.range d8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K8 M target (List.range d8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (c3 p.1) (d6 p.1) (target&&&p.1) (p.2 - 1) (f1 p.1 A):=by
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
 have hwf_l:∀ w ∈ l,c9 M pairs lanes w:=fun w hw =>
  M2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i6 (c3 M) (d6 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=v6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n2 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=M5 hwf_l (by omega)
 have hsub_bi:=h6 lanes.length (k0 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j3 (fun M'=>f1 M' A) lanes K (binit - O l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,f1 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - O l)&&&guard=guard:=by
  rw [hguard]
  exact y0 (avM_fn:=fun M'=>f1 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u0 hpairs hwf_l htr'
    rw [hl,u3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d8
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,n6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d8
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
         rw [Nat.testBit_land,n6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,D9,y3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u0 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact v9 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact D7 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:b8 M req l=true:=by
  simp only [b8,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>b8 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem a3 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a2 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b2 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a3 (a3 h)
theorem b3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a2 (a3 h)
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a3 (a2 h)
theorem a9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a2 (a2 h)
def B7 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def Y (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e7 xs M) M' &&
 Nat.beq (e7 xs (Nat.land e3 M)) (Nat.land e3 M') &&
 let L1:=(B7 M A).map (e7 xs)
 let A5:=B7 M' A'
 L1.all (fun x=>A5.contains x)&&A5.all (fun x=>L1.contains x)
theorem Hb {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ B7 M A<->x ∈ f1 M A:=by
 simp only [B7,f1,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e5]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem a1 (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:Y xs M M' A A'=true)
  (h:J M' A' k):J M A k:=by
 unfold Y at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e5,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Km xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Hb]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Hf {l inpw:List E}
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
theorem c4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hOne:(let inpw:=T M target lanes A
       if V m60 guard binit K inpw then
        !N M target ngoal m60 guard K 0 (Nat.sub binit (O inpw)) inpw
       else true)=true) :
  U M A K A:=by
 have hchkA:=E1 (A:=A) hchk
 apply K2 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ T M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [b8,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ T M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=T M target lanes A:=Hf hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
abbrev Gx:List (ℕ×ℕ):=[]
abbrev q5M:List E:=T 1820 1540 Gx F
abbrev q5S (k:ℕ) (s:H):Bool:=!N 1820 1540 280 0x1ff 0 k s.ls s.pz s.ws
abbrev c7:List H:=((a4 1820 [] q5M).filter (V 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev A5:List (ℕ×ℕ):=[(10907811840,4)]
abbrev q5N:List E:=T 15270936576 6577192960 A5 (B 3583)
abbrev q5T (k:ℕ) (s:H):Bool:=!N 15270936576 6577192960 8693743616 0xfffff 32 k s.ls s.pz s.ws
abbrev t9:List H:=((a4 15270936576 [] q5N).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Gy:List (ℕ×ℕ):=[(13962104832,7),(14180155392,7),(22900985856,7),(22554169344,7),(30534647808,7)]
abbrev q5O:List E:=T 31632773120 4446326784 Gy (B 2015)
abbrev q5U (k:ℕ) (s:H):Bool:=!N 31632773120 4446326784 27186446336 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev q5Y:List H:=((a4 31632773120 [] q5O).filter (V 0x7fffffffffffffff 545392672 579479714 9)).map (fun l=>⟨0,Nat.sub 579479714 (O l),l⟩)
abbrev Er:List (ℕ×ℕ):=[(47244820480,4)]
abbrev q2m:List E:=T 47983017984 4429348864 Er (B 2015)
abbrev q3r (k:ℕ) (s:H):Bool:=!N 47983017984 4429348864 43553669120 0xfffff 32 k s.ls s.pz s.ws
abbrev q4x:List H:=((a4 47983017984 [] q2m).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Es:List (ℕ×ℕ):=[]
abbrev q2n:List E:=T 3408717 262660 Es F
abbrev q3s (k:ℕ) (s:H):Bool:=!N 3408717 262660 3146057 0x3ffff 0 k s.ls s.pz s.ws
abbrev q4y:List H:=((a4 3408717 [] q2n).filter (V 0x3ffff 0 0 4)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Et:List (ℕ×ℕ):=[(22900901184,5)]
abbrev q2o:List E:=T 57797512512 4311745536 Et (B 2031)
abbrev q3t (k:ℕ) (s:H):Bool:=!N 57797512512 4311745536 53485766976 0x7ffffff 32 k s.ls s.pz s.ws
abbrev q4z:List H:=((a4 57797512512 [] q2o).filter (V 0x7ffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Eu:List (ℕ×ℕ):=[(55834791168,7),(39738298368,7),(56922213696,7)]
abbrev q2p:List E:=T 56922430784 4295431168 Eu (B 2015)
abbrev q3u (k:ℕ) (s:H):Bool:=!N 56922430784 4295431168 52626999616 0xfffffffffffffff 133152 k s.ls s.pz s.ws
abbrev q4A:List H:=((a4 56922430784 [] q2p).filter (V 0xfffffffffffffff 133152 141474 9)).map (fun l=>⟨0,Nat.sub 141474 (O l),l⟩)
abbrev Ev:List (ℕ×ℕ):=[]
abbrev q2q:List E:=T 13962052416 4295229952 Ev (B 3583)
abbrev q3v (k:ℕ) (s:H):Bool:=!N 13962052416 4295229952 9666822464 0x3ffff 0 k s.ls s.pz s.ws
abbrev q4B:List H:=((a4 13962052416 [] q2q).filter (V 0x3ffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Ew:List (ℕ×ℕ):=[(14180155392,7),(14176748352,7),(13962052416,6)]
abbrev q2r:List E:=T 14180156224 4446224896 Ew (B 4063)
abbrev q3w (k:ℕ) (s:H):Bool:=!N 14180156224 4446224896 9733931328 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev q4C:List H:=((a4 14180156224 [] q2r).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (O l),l⟩)
abbrev Ex:List (ℕ×ℕ):=[(55834791168,7)]
abbrev q2s:List E:=T 55848422656 4295164928 Ex (B 2015)
abbrev q3x (k:ℕ) (s:H):Bool:=!N 55848422656 4295164928 51553257728 0xffffffff 32 k s.ls s.pz s.ws
abbrev q4D:List H:=((a4 55848422656 [] q2s).filter (V 0xffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Ey:List (ℕ×ℕ):=[(755161965,10),(766955565,10),(11983725,10),(221512525,9),(620910949,8),(749912108,8)]
abbrev Eq:List E:=T 766958445 151425540 Ey (B 2014)
abbrev g7 (k:ℕ) (s:H):Bool:=!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Fz:List H:=((a4 766958445 [] Eq).filter (V 0xffffffffffffffffffffffff 34905131040 38177216609 11)).map (fun l=>⟨0,Nat.sub 38177216609 (O l),l⟩)
abbrev z8:List H:=[127].map (fun m=>let l:=w9 Eq m;⟨0,Nat.sub 38177216609 (O l),l⟩)
abbrev g4:List H:=z8.flatMap (h5 766958445 0xffffffffffffffffffffffff 34905131040 10)
abbrev k4:List H:=(g4.take 1).flatMap (h5 766958445 0xffffffffffffffffffffffff 34905131040 9)
abbrev Ez:List (ℕ×ℕ):=[(53261,4)]
abbrev q2t:List E:=T 54093 37380 Ez F
abbrev q3y (k:ℕ) (s:H):Bool:=!N 54093 37380 16713 0xfffff 32 k s.ls s.pz s.ws
abbrev q4E:List H:=((a4 54093 [] q2t).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Fa:List (ℕ×ℕ):=[(54093,6)]
abbrev q2u:List E:=T 62415 45702 Fa F
abbrev q3z (k:ℕ) (s:H):Bool:=!N 62415 45702 16713 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev q4F:List H:=((a4 62415 [] q2u).filter (V 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Fb:List (ℕ×ℕ):=[]
abbrev q2v:List E:=T 910 646 Fb F
abbrev q3A (k:ℕ) (s:H):Bool:=!N 910 646 264 0xff 0 k s.ls s.pz s.ws
abbrev q4G:List H:=((a4 910 [] q2v).filter (V 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Fc:List (ℕ×ℕ):=[(2396736,4)]
abbrev q2w:List E:=T 3461952 299520 Fc F
abbrev q3B (k:ℕ) (s:H):Bool:=!N 3461952 299520 3162432 0xfffff 32 k s.ls s.pz s.ws
abbrev q4H:List H:=((a4 3461952 [] q2w).filter (V 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Fd:List (ℕ×ℕ):=[(117440967,6)]
abbrev q2x:List E:=T 654313959 16777350 Fd F
abbrev q3C (k:ℕ) (s:H):Bool:=!N 654313959 16777350 637536609 0xffffffff 32 k s.ls s.pz s.ws
abbrev q4I:List H:=((a4 654313959 [] q2x).filter (V 0xffffffff 32 31 5)).map (fun l=>⟨0,Nat.sub 31 (O l),l⟩)
abbrev Fe:List (ℕ×ℕ):=[(224694,7),(369100182,5),(872631604,6),(637689894,5)]
abbrev q2y:List E:=T 906194358 205958 Fe F
abbrev q3D (k:ℕ) (s:H):Bool:=!N 906194358 205958 905988400 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev q4J:List H:=((a4 906194358 [] q2y).filter (V 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨0,Nat.sub 9050272 (O l),l⟩)
abbrev Ff:List (ℕ×ℕ):=[(704645802,5)]
abbrev q2z:List E:=T 973082298 134219394 Ff (B 2047)
abbrev q3E (k:ℕ) (s:H):Bool:=!N 973082298 134219394 838862904 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev q4K:List H:=((a4 973082298 [] q2z).filter (V 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Fg:List (ℕ×ℕ):=[(184549387,4)]
abbrev q2A:List E:=T 184550091 150995586 Fg F
abbrev q3F (k:ℕ) (s:H):Bool:=!N 184550091 150995586 33554505 0xfffff 32 k s.ls s.pz s.ws
abbrev q4L:List H:=((a4 184550091 [] q2A).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Fh:List (ℕ×ℕ):=[(184550091,6),(704645802,5)]
abbrev q2B:List E:=T 721423083 150995586 Fh F
abbrev q3G (k:ℕ) (s:H):Bool:=!N 721423083 150995586 570427497 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev q4M:List H:=((a4 721423083 [] q2B).filter (V 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (O l),l⟩)
abbrev Fi:List (ℕ×ℕ):=[(906194358,8),(973082298,7),(771754926,7),(738377772,6),(183084,6)]
abbrev q2C:List E:=T 1040445374 134456966 Fi (B 2047)
abbrev q3H (k:ℕ) (s:H):Bool:=!N 1040445374 134456966 905988408 0xfffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev q4N:List H:=((a4 1040445374 [] q2C).filter (V 0xfffffffffffffffffffffffff 545392672 596519073 9)).map (fun l=>⟨0,Nat.sub 596519073 (O l),l⟩)
abbrev Fj:List (ℕ×ℕ):=[(15032442880,4)]
abbrev q2D:List E:=T 15036112896 6443016192 Fj (B 3579)
abbrev q3I (k:ℕ) (s:H):Bool:=!N 15036112896 6443016192 8593096704 0xfffff 32 k s.ls s.pz s.ws
abbrev q4O:List H:=((a4 15036112896 [] q2D).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Fk:List (ℕ×ℕ):=[(40802344960,4)]
abbrev q2E:List E:=T 41439879168 6442590208 Fk (B 2043)
abbrev q3J (k:ℕ) (s:H):Bool:=!N 41439879168 6442590208 34997288960 0xfffff 32 k s.ls s.pz s.ws
abbrev q4P:List H:=((a4 41439879168 [] q2E).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Fl:List (ℕ×ℕ):=[(40802347392,6),(41439879168,6)]
abbrev q2F:List E:=T 41439881600 6442590336 Fl (B 2043)
abbrev q3K (k:ℕ) (s:H):Bool:=!N 41439881600 6442590336 34997291264 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev q4Q:List H:=((a4 41439881600 [] q2F).filter (V 0x7ffffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (O l),l⟩)
abbrev Fm:List (ℕ×ℕ):=[(10905191040,4)]
abbrev q2G:List E:=T 45801974400 2281874048 Fm (B 2043)
abbrev q3L (k:ℕ) (s:H):Bool:=!N 45801974400 2281874048 43520100352 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev q4R:List H:=((a4 45801974400 [] q2G).filter (V 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Fn:List (ℕ×ℕ):=[(41449840640,8),(38177484800,8),(40349356032,6),(39738298368,6)]
abbrev q2H:List E:=T 42540625920 6460157952 Fn (B 2043)
abbrev q3M (k:ℕ) (s:H):Bool:=!N 42540625920 6460157952 36080467968 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev q4S:List H:=((a4 42540625920 [] q2H).filter (V 0xffffffffffffffff 8521760 9320545 9)).map (fun l=>⟨0,Nat.sub 9320545 (O l),l⟩)
abbrev Fo:List (ℕ×ℕ):=[(2884288,4)]
abbrev q2I:List E:=T 732695232 151782016 Fo (B 2031)
abbrev q3N (k:ℕ) (s:H):Bool:=!N 732695232 151782016 580913216 0xfffffffff 32 k s.ls s.pz s.ws
abbrev q4T:List H:=((a4 732695232 [] q2I).filter (V 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Fp:List (ℕ×ℕ):=[(732695232,8),(988286592,7),(971247168,7),(869010624,7)]
abbrev q2J:List E:=T 1005326016 151783040 Fp (B 2031)
abbrev q3O (k:ℕ) (s:H):Bool:=!N 1005326016 151783040 853542976 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev q4U:List H:=((a4 1005326016 [] q2J).filter (V 0xffffffffffffff 8521760 9054369 9)).map (fun l=>⟨0,Nat.sub 9054369 (O l),l⟩)
abbrev Fq:List (ℕ×ℕ):=[(10905191040,4)]
abbrev q2K:List E:=T 46892321472 2298479232 Fq (B 2031)
abbrev q3P (k:ℕ) (s:H):Bool:=!N 46892321472 2298479232 44593842240 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev q4V:List H:=((a4 46892321472 [] q2K).filter (V 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Fr:List (ℕ×ℕ):=[(732695232,8),(971247168,8),(869010624,8),(988286592,7)]
abbrev q2L:List E:=T 1005326016 151783040 Fr (B 2045)
abbrev q3Q (k:ℕ) (s:H):Bool:=!N 1005326016 151783040 853542976 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev q4W:List H:=((a4 1005326016 [] q2L).filter (V 0xffffffffffffff 8521760 9050209 9)).map (fun l=>⟨0,Nat.sub 9050209 (O l),l⟩)
abbrev Fs:List (ℕ×ℕ):=[(153354816,4)]
abbrev q2M:List E:=T 698616384 151257600 Fs (B 1535)
abbrev q3R (k:ℕ) (s:H):Bool:=!N 698616384 151257600 547358784 0xfffff 32 k s.ls s.pz s.ws
abbrev q4X:List H:=((a4 698616384 [] q2M).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Ft:List (ℕ×ℕ):=[]
abbrev q2N:List E:=T 749914880 134382080 Ft (B 1791)
abbrev q3S (k:ℕ) (s:H):Bool:=!N 749914880 134382080 615532800 0xffffffff 0 k s.ls s.pz s.ws
abbrev q4Y:List H:=((a4 749914880 [] q2N).filter (V 0xffffffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Fu:List (ℕ×ℕ):=[]
abbrev q2O:List E:=T 37590141120 2148270208 Fu (B 1983)
abbrev q3T (k:ℕ) (s:H):Bool:=!N 37590141120 2148270208 35441870912 0xfffff 0 k s.ls s.pz s.ws
abbrev q4Z:List H:=((a4 37590141120 [] q2O).filter (V 0xfffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Fv:List (ℕ×ℕ):=[]
abbrev q2P:List E:=T 37590141120 2148270208 Fv (B 1919)
abbrev q3U (k:ℕ) (s:H):Bool:=!N 37590141120 2148270208 35441870912 0xfffff 0 k s.ls s.pz s.ws
abbrev q50:List H:=((a4 37590141120 [] q2P).filter (V 0xfffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Fw:List (ℕ×ℕ):=[(2884288,4)]
abbrev q2Q:List E:=T 187433664 151782016 Fw F
abbrev q3V (k:ℕ) (s:H):Bool:=!N 187433664 151782016 35651648 0x3ffff 32 k s.ls s.pz s.ws
abbrev q51:List H:=((a4 187433664 [] q2Q).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Fx:List (ℕ×ℕ):=[(187433664,6),(238551936,5),(119275968,5),(221512512,5)]
abbrev q2R:List E:=T 255591360 151782016 Fx F
abbrev q3W (k:ℕ) (s:H):Bool:=!N 255591360 151782016 103809344 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev q52:List H:=((a4 255591360 [] q2R).filter (V 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨0,Nat.sub 8788064 (O l),l⟩)
abbrev Fy:List (ℕ×ℕ):=[(704645802,5)]
abbrev q2S:List E:=T 704817834 134390402 Fy F
abbrev q3X (k:ℕ) (s:H):Bool:=!N 704817834 134390402 570427432 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev q53:List H:=((a4 704817834 [] q2S).filter (V 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(732695232,7),(715827840,6),(698784320,6),(596523200,6)]
abbrev kY:List E:=T 732871360 151958144 Ae F
abbrev qF (k:ℕ) (s:H):Bool:=!N 732871360 151958144 580913216 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev vQ:List H:=((a4 732871360 [] kY).filter (V 0xfffffffffffffff 8521760 8788064 7)).map (fun l=>⟨0,Nat.sub 8788064 (O l),l⟩)
abbrev P1:List (ℕ×ℕ):=[(732695232,8)]
abbrev Pd:List E:=T 801045440 151958144 P1 (B 2031)
abbrev Rm (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vi:List H:=((a4 801045440 [] Pd).filter (fun l=>b8 801045440 [] l&&V 0xfffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev P2:List (ℕ×ℕ):=[(732695232,8)]
abbrev Pe:List E:=T 801045440 151958144 P2 (B 2039)
abbrev Rn (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vj:List H:=((a4 801045440 [1056964608] Pe).filter (fun l=>b8 801045440 [1056964608] l&&V 0xfffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev P3:List (ℕ×ℕ):=[(749914880,8)]
abbrev Pf:List E:=T 801045440 151958144 P3 (B 1791)
abbrev Ro (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vk:List H:=((a4 801045440 [16515072,1056964608] Pf).filter (fun l=>b8 801045440 [16515072,1056964608] l&&V 0xfffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev P4:List (ℕ×ℕ):=[(698784320,8)]
abbrev Pg:List E:=T 801045440 151958144 P4 (B 2043)
abbrev Rp (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vl:List H:=((a4 801045440 [4363141380,16515072,1056964608] Pg).filter (fun l=>b8 801045440 [4363141380,16515072,1056964608] l&&V 0xfffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev P5:List (ℕ×ℕ):=[(698616384,7)]
abbrev Ph:List E:=T 801045440 151958144 P5 (B 1535)
abbrev Rq (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vm:List H:=((a4 801045440 [258048,4363141380,16515072,1056964608] Ph).filter (fun l=>b8 801045440 [258048,4363141380,16515072,1056964608] l&&V 0xfffffffffffffffffffffffff 32 34 9 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev P6:List (ℕ×ℕ):=[(732695232,8)]
abbrev Pi:List E:=T 801045440 151958144 P6 (B 2045)
abbrev Rr (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vn:List H:=((a4 801045440 [8726282760,258048,4363141380,16515072,1056964608] Pi).filter (fun l=>b8 801045440 [8726282760,258048,4363141380,16515072,1056964608] l&&V 0xfffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev P7:List (ℕ×ℕ):=[(596379840,7)]
abbrev Pj:List E:=T 801045440 151958144 P7 (B 1919)
abbrev Rs (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vo:List H:=((a4 801045440 [4032,8726282760,258048,4363141380,16515072,1056964608] Pj).filter (fun l=>b8 801045440 [4032,8726282760,258048,4363141380,16515072,1056964608] l&&V 0xfffffffffffffffffffffffff 32 34 9 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev P8:List (ℕ×ℕ):=[(698616384,7)]
abbrev Pk:List E:=T 801045440 151958144 P8 (B 1983)
abbrev Rt (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vp:List H:=((a4 801045440 [2181570690,4032,8726282760,258048,4363141380,16515072,1056964608] Pk).filter (fun l=>b8 801045440 [2181570690,4032,8726282760,258048,4363141380,16515072,1056964608] l&&V 0xfffffffffffffffffffffffff 32 34 9 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev P9:List (ℕ×ℕ):=[(732695232,7),(698616384,5),(715655808,5),(596379840,5),(732871360,8),(715827840,6),(596523200,6),(698784320,6)]
abbrev Pl:List E:=T 801045440 151958144 P9 (B 2047)
abbrev Ru (k:ℕ) (s:H):Bool:=!N 801045440 151958144 649087296 0xfffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Vq:List H:=((a4 801045440 [1090785345,2181570690,4032,8726282760,258048,4363141380,16515072,1056964608] Pl).filter (fun l=>b8 801045440 [1090785345,2181570690,4032,8726282760,258048,4363141380,16515072,1056964608] l&&V 0xfffffffffffffffffffffffff 142971416741920 156374953773346 9 l)).map (fun l=>⟨0,Nat.sub 156374953773346 (O l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(234881934,6),(218104653,6),(117440967,6),(184550091,6),(218103821,4),(117440519,4),(184549387,4),(234881038,4)]
abbrev kZ:List E:=T 251659215 150995590 Af F
abbrev qG (k:ℕ) (s:H):Bool:=!N 251659215 150995590 100663625 0xfffffffff 142971416741920 k s.ls s.pz s.ws
abbrev vR:List H:=((a4 251659215 [] kZ).filter (V 0xfffffffff 142971416741920 156374986528865 7)).map (fun l=>⟨0,Nat.sub 156374986528865 (O l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(255590415,8),(251659215,8)]
abbrev lA:List E:=T 255591375 151782022 Ag F
abbrev qH (k:ℕ) (s:H):Bool:=!N 255591375 151782022 103809353 0xffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev vS:List H:=((a4 255591375 [] lA).filter (V 0xffffffffffffffff 2080 2080 8)).map (fun l=>⟨0,Nat.sub 2080 (O l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(318768339,6),(117440967,6)]
abbrev lB:List E:=T 385877463 16778374 Ah F
abbrev qI (k:ℕ) (s:H):Bool:=!N 385877463 16778374 369099089 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev vT:List H:=((a4 385877463 [] lB).filter (V 0x7ffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (O l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(255591375,9),(221512525,7),(732695232,7),(664535079,7),(721423083,7),(732692523,7),(771754926,7),(238551054,6),(117440967,6)]
abbrev lC:List E:=T 800852975 151782022 Ai F
abbrev qJ (k:ℕ) (s:H):Bool:=!N 800852975 151782022 649070953 0xffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev vU:List H:=((a4 800852975 [] lC).filter (V 0xffffffffffffffffffffffff 9150170671482912 10007929361672352 9)).map (fun l=>⟨0,Nat.sub 10007929361672352 (O l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(49932,4)]
abbrev lD:List E:=T 58254 41606 Aj F
abbrev qK (k:ℕ) (s:H):Bool:=!N 58254 41606 16648 0x3ffff 32 k s.ls s.pz s.ws
abbrev vV:List H:=((a4 58254 [] lD).filter (V 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(234938382,6),(117469191,6),(184594443,5),(218103821,4),(53261,4)]
abbrev lE:List E:=T 251719695 151040006 Ak F
abbrev qL (k:ℕ) (s:H):Bool:=!N 251719695 151040006 100679689 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev vW:List H:=((a4 251719695 [] lE).filter (V 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨0,Nat.sub 579475488 (O l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(184550091,6),(184594443,5)]
abbrev lF:List E:=T 184595147 151040642 Al F
abbrev qM (k:ℕ) (s:H):Bool:=!N 184595147 151040642 33554505 0xffffffff 2080 k s.ls s.pz s.ws
abbrev vX:List H:=((a4 184595147 [] lF).filter (V 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (O l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(251659215,8),(251719695,7),(184595147,7),(62415,7),(117469191,6),(54093,6),(234938382,6),(184594443,5)]
abbrev lG:List E:=T 251720655 151040646 Am F
abbrev qN (k:ℕ) (s:H):Bool:=!N 251720655 151040646 100680009 0x7fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev vY:List H:=((a4 251720655 [] lG).filter (V 0x7fffffffffffffff 142971416741920 156305176533088 8)).map (fun l=>⟨0,Nat.sub 156305176533088 (O l),l⟩)
abbrev An:List (ℕ×ℕ):=[(184595147,7),(721423083,7),(704817834,6)]
abbrev lH:List E:=T 721599211 151171714 An F
abbrev qO (k:ℕ) (s:H):Bool:=!N 721599211 151171714 570427497 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev vZ:List H:=((a4 721599211 [] lH).filter (V 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨0,Nat.sub 137248 (O l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(3461952,5)]
abbrev lI:List E:=T 11983680 430592 Ao F
abbrev qP (k:ℕ) (s:H):Bool:=!N 11983680 430592 11553088 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev wB:List H:=((a4 11983680 [] lI).filter (V 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(251720655,9),(721599211,8),(654473664,6),(771754926,7),(620908581,6),(183084,6),(738377772,6)]
abbrev lJ:List E:=T 788724719 151171718 Ap F
abbrev qQ (k:ℕ) (s:H):Bool:=!N 788724719 151171718 637553001 0xfffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev wC:List H:=((a4 788724719 [] lJ).filter (V 0xfffffffffffffffffffffffff 2233928386592 2443358910560 9)).map (fun l=>⟨0,Nat.sub 2443358910560 (O l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(889412928,6)]
abbrev lK:List E:=T 1023663936 151229952 Aq F
abbrev qR (k:ℕ) (s:H):Bool:=!N 1023663936 151229952 872433984 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev wD:List H:=((a4 1023663936 [] lK).filter (V 0xffffffffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Ar:List (ℕ×ℕ):=[]
abbrev lL:List E:=T 688036457 151163392 Ar (B 3579)
abbrev qS (k:ℕ) (s:H):Bool:=!N 688036457 151163392 536873065 0xfffffffff 0 k s.ls s.pz s.ws
abbrev wE:List H:=((a4 688036457 [] lL).filter (V 0xfffffffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev As:List (ℕ×ℕ):=[(54093,6),(738377772,6),(688036457,6),(183084,6)]
abbrev lM:List E:=T 755161965 151163396 As (B 3579)
abbrev qT (k:ℕ) (s:H):Bool:=!N 755161965 151163396 603998569 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev wF:List H:=((a4 755161965 [] lM).filter (V 0x7fffffffffffffff 8521760 9054370 8)).map (fun l=>⟨0,Nat.sub 9054370 (O l),l⟩)
abbrev At:List (ℕ×ℕ):=[(13962104832,6),(13958697792,6),(3461952,5),(5370040320,4),(12884951808,4)]
abbrev lN:List E:=T 13962105664 4295266816 At (B 3963)
abbrev qU (k:ℕ) (s:H):Bool:=!N 13962105664 4295266816 9666838848 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev wG:List H:=((a4 13962105664 [] lN).filter (V 0x7ffffffff 545392672 596519009 7)).map (fun l=>⟨0,Nat.sub 596519009 (O l),l⟩)
abbrev Au:List (ℕ×ℕ):=[(216372,6)]
abbrev lO:List E:=T 13847860 197636 Au (B 3071)
abbrev qV (k:ℕ) (s:H):Bool:=!N 13847860 197636 13650224 0xffffffff 32 k s.ls s.pz s.ws
abbrev wH:List H:=((a4 13847860 [] lO).filter (V 0xffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Av:List (ℕ×ℕ):=[(5506389,6)]
abbrev lP:List E:=T 13897077 263172 Av (B 3071)
abbrev qW (k:ℕ) (s:H):Bool:=!N 13897077 263172 13633905 0x7ffffff 32 k s.ls s.pz s.ws
abbrev wI:List H:=((a4 13897077 [] lP).filter (V 0x7ffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Aw:List (ℕ×ℕ):=[(15032442880,4)]
abbrev lQ:List E:=T 15036112896 6443016192 Aw (B 4063)
abbrev qX (k:ℕ) (s:H):Bool:=!N 15036112896 6443016192 8593096704 0xfffff 32 k s.ls s.pz s.ws
abbrev wJ:List H:=((a4 15036112896 [] lQ).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Ax:List (ℕ×ℕ):=[(2396736,4)]
abbrev lR:List E:=T 3461952 299520 Ax (B 3583)
abbrev qY (k:ℕ) (s:H):Bool:=!N 3461952 299520 3162432 0xfffff 32 k s.ls s.pz s.ws
abbrev wK:List H:=((a4 3461952 [] lR).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Ay:List (ℕ×ℕ):=[(13847860,7),(13897077,7),(5591061,6),(13048896,6),(5592384,6),(87381,6)]
abbrev lS:List E:=T 14114165 463876 Ay (B 3071)
abbrev qZ (k:ℕ) (s:H):Bool:=!N 14114165 463876 13650289 0xfffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev wL:List H:=((a4 14114165 [] lS).filter (V 0xfffffffffffffff 34905131040 37086701665 8)).map (fun l=>⟨0,Nat.sub 37086701665 (O l),l⟩)
abbrev Q0:List (ℕ×ℕ):=[(1023663936,7)]
abbrev Pm:List E:=T 1023663997 151229956 Q0 (B 1535)
abbrev Rv (k:ℕ) (s:H):Bool:=!N 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vr:List H:=((a4 1023663997 [] Pm).filter (fun l=>b8 1023663997 [] l&&V 0x7ffffffffffffffffffffffff 32 34 9 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Q1:List (ℕ×ℕ):=[(755161965,9)]
abbrev Pn:List E:=T 1023663997 151229956 Q1 (B 3579)
abbrev Rw (k:ℕ) (s:H):Bool:=!N 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vs:List H:=((a4 1023663997 [34905131040] Pn).filter (fun l=>b8 1023663997 [34905131040] l&&V 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Q2:List (ℕ×ℕ):=[(486541149,8)]
abbrev Po:List E:=T 1023663997 151229956 Q2 (B 3583)
abbrev Rx (k:ℕ) (s:H):Bool:=!N 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vt:List H:=((a4 1023663997 [258048,34905131040] Po).filter (fun l=>b8 1023663997 [258048,34905131040] l&&V 0x7ffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Q3:List (ℕ×ℕ):=[(889412981,9)]
abbrev Pp:List E:=T 1023663997 151229956 Q3 (B 3071)
abbrev Ry (k:ℕ) (s:H):Bool:=!N 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vu:List H:=((a4 1023663997 [8726282760] Pp).filter (fun l=>b8 1023663997 [8726282760] l&&V 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Q4:List (ℕ×ℕ):=[(889412981,9)]
abbrev Pq:List E:=T 1023663997 151229956 Q4 (B 4031)
abbrev Rz (k:ℕ) (s:H):Bool:=!N 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vv:List H:=((a4 1023663997 [17452565520,8726282760] Pq).filter (fun l=>b8 1023663997 [17452565520,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Q5:List (ℕ×ℕ):=[(352408917,7),(183084,6),(620908581,6),(216372,6),(486541149,7),(1023663936,7),(419432025,5),(738377772,6)]
abbrev Pr:List E:=T 1023663997 151229956 Q5 F
abbrev Sa (k:ℕ) (s:H):Bool:=!N 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Vw:List H:=((a4 1023663997 [1090785345,17452565520,8726282760] Pr).filter (fun l=>b8 1023663997 [1090785345,17452565520,8726282760] l&&V 0x7ffffffffffffffffffffffff 142971416741920 156442616019170 9 l)).map (fun l=>⟨0,Nat.sub 156442616019170 (O l),l⟩)
abbrev Az:List (ℕ×ℕ):=[(6555200,4),(1820,4)]
abbrev lT:List E:=T 7604061 263684 Az F
abbrev rA (k:ℕ) (s:H):Bool:=!N 7604061 263684 7340377 0xffffffff 2080 k s.ls s.pz s.ws
abbrev wM:List H:=((a4 7604061 [] lT).filter (V 0xffffffff 2080 2145 5)).map (fun l=>⟨0,Nat.sub 2145 (O l),l⟩)
abbrev Ba:List (ℕ×ℕ):=[(391906752,7),(391905303,7),(357827925,6),(117440967,6),(318768339,6),(323749056,6),(119275527,6),(369100182,5)]
abbrev lU:List E:=T 391906775 17564806 Ba F
abbrev rB (k:ℕ) (s:H):Bool:=!N 391906775 17564806 374341969 0x7fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev wN:List H:=((a4 391906775 [] lU).filter (V 0x7fffffffffffffff 142971416741920 156305176799329 8)).map (fun l=>⟨0,Nat.sub 156305176799329 (O l),l⟩)
abbrev Bb:List (ℕ×ℕ):=[(62415,7),(3993615,7)]
abbrev lV:List E:=T 3994575 832134 Bb F
abbrev rC (k:ℕ) (s:H):Bool:=!N 3994575 832134 3162441 0x7fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev wO:List H:=((a4 3994575 [] lV).filter (V 0x7fffffffffffffff 2080 2080 7)).map (fun l=>⟨0,Nat.sub 2080 (O l),l⟩)
abbrev Bc:List (ℕ×ℕ):=[(323826880,7),(391906752,7),(5592384,5),(117469632,5)]
abbrev lW:List E:=T 392000960 17642624 Bc F
abbrev rD (k:ℕ) (s:H):Bool:=!N 392000960 17642624 374358336 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev wP:List H:=((a4 392000960 [] lW).filter (V 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨0,Nat.sub 9054240 (O l),l⟩)
abbrev Bd:List (ℕ×ℕ):=[(391906775,9),(6125015,8),(392000960,8),(318846163,7),(5591061,6),(117469191,6),(87381,6)]
abbrev lX:List E:=T 392000983 17642630 Bd F
abbrev rE (k:ℕ) (s:H):Bool:=!N 392000983 17642630 374358353 0xfffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev wQ:List H:=((a4 392000983 [] lX).filter (V 0xfffffffffffffffffffffffff 2233928386592 2443358902368 9)).map (fun l=>⟨0,Nat.sub 2443358902368 (O l),l⟩)
abbrev Be:List (ℕ×ℕ):=[(732871360,8)]
abbrev lY:List E:=T 1005567680 152024704 Be (B 2047)
abbrev rF (k:ℕ) (s:H):Bool:=!N 1005567680 152024704 853542976 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev wR:List H:=((a4 1005567680 [] lY).filter (V 0xffffffffffffffffffffffff 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Bf:List (ℕ×ℕ):=[(721423083,7),(318768339,6)]
abbrev lZ:List E:=T 989859579 150996610 Bf F
abbrev rG (k:ℕ) (s:H):Bool:=!N 989859579 150996610 838862969 0x3fffffffffffff 2080 k s.ls s.pz s.ws
abbrev wS:List H:=((a4 989859579 [] lZ).filter (V 0x3fffffffffffff 2080 2144 7)).map (fun l=>⟨0,Nat.sub 2144 (O l),l⟩)
abbrev Bg:List (ℕ×ℕ):=[(1005567680,9),(64340627136,8)]
abbrev mA:List E:=T 64356335296 2299508352 Bg (B 2047)
abbrev rH (k:ℕ) (s:H):Bool:=!N 64356335296 2299508352 62056826944 0xfffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev wT:List H:=((a4 64356335296 [] mA).filter (V 0xfffffffffffffffffffffffffffffffffffffff 2080 2144 9)).map (fun l=>⟨0,Nat.sub 2144 (O l),l⟩)
abbrev Q6:List (ℕ×ℕ):=[(56922430784,10)]
abbrev Ps:List E:=T 68719476672 6594475648 Q6 (B 2015)
abbrev Sb (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vx:List H:=((a4 68719476672 [] Ps).filter (fun l=>b8 68719476672 [] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Q7:List (ℕ×ℕ):=[(67612438400,10)]
abbrev Pt:List E:=T 68719476672 6594475648 Q7 (B 1023)
abbrev Sc (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vy:List H:=((a4 68719476672 [67645734912] Pt).filter (fun l=>b8 68719476672 [67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Q8:List (ℕ×ℕ):=[(42540625920,10)]
abbrev Pu:List E:=T 68719476672 6594475648 Q8 (B 2043)
abbrev Sd (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Vz:List H:=((a4 68719476672 [17452565520,67645734912] Pu).filter (fun l=>b8 68719476672 [17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Q9:List (ℕ×ℕ):=[(1005326016,10)]
abbrev Pv:List E:=T 68719476672 6594475648 Q9 (B 2031)
abbrev Se (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wa:List H:=((a4 68719476672 [258048,17452565520,67645734912] Pv).filter (fun l=>b8 68719476672 [258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev R0:List (ℕ×ℕ):=[(1005326016,10)]
abbrev Pw:List E:=T 68719476672 6594475648 R0 (B 2045)
abbrev Sf (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wb:List H:=((a4 68719476672 [1056964608,258048,17452565520,67645734912] Pw).filter (fun l=>b8 68719476672 [1056964608,258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(698616384,7)]
abbrev Px:List E:=T 68719476672 6594475648 R1 (B 1535)
abbrev Sg (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wc:List H:=((a4 68719476672 [4032,1056964608,258048,17452565520,67645734912] Px).filter (fun l=>b8 68719476672 [4032,1056964608,258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 12 l)).map (fun l=>⟨0,Nat.sub 37 (O l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(749914880,8)]
abbrev Py:List E:=T 68719476672 6594475648 R2 (B 1791)
abbrev Sh (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wd:List H:=((a4 68719476672 [8726282760,4032,1056964608,258048,17452565520,67645734912] Py).filter (fun l=>b8 68719476672 [8726282760,4032,1056964608,258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 12 l)).map (fun l=>⟨0,Nat.sub 36 (O l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(37590141120,8)]
abbrev Pz:List E:=T 68719476672 6594475648 R3 (B 1983)
abbrev Si (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev We:List H:=((a4 68719476672 [4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] Pz).filter (fun l=>b8 68719476672 [4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 12 l)).map (fun l=>⟨0,Nat.sub 36 (O l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(37590141120,8)]
abbrev Qa:List E:=T 68719476672 6594475648 R4 (B 1919)
abbrev Sj (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wf:List H:=((a4 68719476672 [1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] Qa).filter (fun l=>b8 68719476672 [1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 12 l)).map (fun l=>⟨0,Nat.sub 36 (O l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(1005326016,10)]
abbrev Qb:List E:=T 68719476672 6594475648 R5 (B 2039)
abbrev Sk (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wg:List H:=((a4 68719476672 [2181570690,1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] Qb).filter (fun l=>b8 68719476672 [2181570690,1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev N4:List (ℕ×ℕ):=[(67612438400,10),(801045440,10),(51266718656,10),(51266908160,10),(66521915200,10),(25088062912,10),(64356335296,10),(51254590400,10)]
abbrev N1:List E:=T 68719476672 6594475648 N4 (B 2047)
abbrev g6 (k:ℕ) (s:H):Bool:=!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev O8:List H:=((a4 68719476672 [16515072,2181570690,1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] N1).filter (fun l=>b8 68719476672 [16515072,2181570690,1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 151907130288290 12 l)).map (fun l=>⟨0,Nat.sub 151907130288290 (O l),l⟩)
abbrev y6:List H:=[1023].map (fun m=>let l:=w9 N1 m;⟨0,Nat.sub 151907130288290 (O l),l⟩)
abbrev g3:List H:=y6.flatMap (h5 68719476672 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 11)
abbrev j8:List H:=((g3.drop 7).take 1).flatMap (h5 68719476672 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10)
abbrev Bh:List (ℕ×ℕ):=[(218103821,4)]
abbrev mB:List E:=T 218104653 150995460 Bh (B 3806)
abbrev rI (k:ℕ) (s:H):Bool:=!N 218104653 150995460 67109193 0xfffff 32 k s.ls s.pz s.ws
abbrev wU:List H:=((a4 218104653 [] mB).filter (V 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Bi:List (ℕ×ℕ):=[(469763868,8)]
abbrev mC:List E:=T 477103900 134219268 Bi (B 3806)
abbrev rJ (k:ℕ) (s:H):Bool:=!N 477103900 134219268 342884632 0xffffffff 32 k s.ls s.pz s.ws
abbrev wV:List H:=((a4 477103900 [] mC).filter (V 0xffffffff 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Bj:List (ℕ×ℕ):=[(3461133,8)]
abbrev mD:List E:=T 221564941 151293956 Bj (B 3806)
abbrev rK (k:ℕ) (s:H):Bool:=!N 221564941 151293956 70270985 0xfffffffff 32 k s.ls s.pz s.ws
abbrev wW:List H:=((a4 221564941 [] mD).filter (V 0xfffffffff 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Bk:List (ℕ×ℕ):=[]
abbrev mE:List E:=T 352322901 16778244 Bk (B 3055)
abbrev rL (k:ℕ) (s:H):Bool:=!N 352322901 16778244 335544657 0x3ffff 0 k s.ls s.pz s.ws
abbrev wX:List H:=((a4 352322901 [] mE).filter (V 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Bl:List (ℕ×ℕ):=[(426088000,7),(425985625,7)]
abbrev mF:List E:=T 426088025 151361024 Bl F
abbrev rM (k:ℕ) (s:H):Bool:=!N 426088025 151361024 274727001 0xffffffffffffff 2080 k s.ls s.pz s.ws
abbrev wY:List H:=((a4 426088025 [] mF).filter (V 0xffffffffffffff 2080 2080 7)).map (fun l=>⟨0,Nat.sub 2080 (O l),l⟩)
abbrev Bm:List (ℕ×ℕ):=[(14180155392,7),(14176748352,7),(13962052416,6)]
abbrev mG:List E:=T 14180156224 4446224896 Bm (B 3839)
abbrev rN (k:ℕ) (s:H):Bool:=!N 14180156224 4446224896 9733931328 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev wZ:List H:=((a4 14180156224 [] mG).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (O l),l⟩)
abbrev Bn:List (ℕ×ℕ):=[(30534647808,7)]
abbrev mH:List E:=T 30541987840 4429283328 Bn (B 2015)
abbrev rO (k:ℕ) (s:H):Bool:=!N 30541987840 4429283328 26112704512 0xffffffff 32 k s.ls s.pz s.ws
abbrev xA:List H:=((a4 30541987840 [] mH).filter (V 0xffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(221512525,9),(352408917,9),(3461965,9),(477216796,9),(218157901,9)]
abbrev Qc:List E:=T 494262109 151361028 R6 (B 3806)
abbrev Sl (k:ℕ) (s:H):Bool:=!N 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Wh:List H:=((a4 494262109 [] Qc).filter (fun l=>b8 494262109 [] l&&V 0x7ffffffffffffffffffffffff 545392672 579479714 11 l)).map (fun l=>⟨0,Nat.sub 579479714 (O l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(494260253,10),(352408917,9),(425985625,8),(3408717,8)]
abbrev Qd:List E:=T 494262109 151361028 R7 (B 3998)
abbrev Sm (k:ℕ) (s:H):Bool:=!N 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Wi:List H:=((a4 494262109 [4363141380] Qd).filter (fun l=>b8 494262109 [4363141380] l&&V 0x7ffffffffffffffffffffffff 8521760 9320609 11 l)).map (fun l=>⟨0,Nat.sub 9320609 (O l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(494260253,10),(5592405,9),(426088025,8),(352408917,9),(486541149,9),(3461965,9),(477216796,8),(54093,7)]
abbrev Qe:List E:=T 494262109 151361028 R8 (B 4062)
abbrev Sn (k:ℕ) (s:H):Bool:=!N 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Wj:List H:=((a4 494262109 [1090785345,4363141380] Qe).filter (fun l=>b8 494262109 [1090785345,4363141380] l&&V 0x7ffffffffffffffffffffffff 142971416741920 160771942791329 11 l)).map (fun l=>⟨0,Nat.sub 160771942791329 (O l),l⟩)
abbrev Bo:List (ℕ×ℕ):=[]
abbrev mI:List E:=T 425984025 151257088 Bo (B 2559)
abbrev rP (k:ℕ) (s:H):Bool:=!N 425984025 151257088 274726937 0x3ffff 0 k s.ls s.pz s.ws
abbrev xB:List H:=((a4 425984025 [] mI).filter (V 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Bp:List (ℕ×ℕ):=[]
abbrev mJ:List E:=T 425984025 151257088 Bp (B 3007)
abbrev rQ (k:ℕ) (s:H):Bool:=!N 425984025 151257088 274726937 0x3ffff 0 k s.ls s.pz s.ws
abbrev xC:List H:=((a4 425984025 [] mJ).filter (V 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Bq:List (ℕ×ℕ):=[(7516221440,4)]
abbrev mK:List E:=T 7516221888 6442463360 Bq (B 4089)
abbrev rR (k:ℕ) (s:H):Bool:=!N 7516221888 6442463360 1073758528 0xfffff 32 k s.ls s.pz s.ws
abbrev xD:List H:=((a4 7516221888 [] mK).filter (V 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Br:List (ℕ×ℕ):=[(201327372,4)]
abbrev mL:List E:=T 469763868 134219268 Br (B 2815)
abbrev rS (k:ℕ) (s:H):Bool:=!N 469763868 134219268 335544600 0xfffff 32 k s.ls s.pz s.ws
abbrev xE:List H:=((a4 469763868 [] mL).filter (V 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Bs:List (ℕ×ℕ):=[(318768320,4)]
abbrev mM:List E:=T 323749056 17564800 Bs (B 3069)
abbrev rT (k:ℕ) (s:H):Bool:=!N 323749056 17564800 306184256 0xfffff 32 k s.ls s.pz s.ws
abbrev xF:List H:=((a4 323749056 [] mM).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Bt:List (ℕ×ℕ):=[(1820,4)]
abbrev mN:List E:=T 1950 1670 Bt F
abbrev rU (k:ℕ) (s:H):Bool:=!N 1950 1670 280 0x7fff 32 k s.ls s.pz s.ws
abbrev xG:List H:=((a4 1950 [] mN).filter (V 0x7fff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Bu:List (ℕ×ℕ):=[(425985600,7),(323749056,7),(452986560,5),(7079616,5)]
abbrev mO:List E:=T 460064448 151783040 Bu (B 3069)
abbrev rV (k:ℕ) (s:H):Bool:=!N 460064448 151783040 308281408 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev xH:List H:=((a4 460064448 [] mO).filter (V 0x7ffffffff 8521760 9320545 8)).map (fun l=>⟨0,Nat.sub 9320545 (O l),l⟩)
abbrev Bv:List (ℕ×ℕ):=[(11995710144,6),(11998593024,6),(3271557312,4),(10907811840,4)]
abbrev mP:List E:=T 11998593728 2299265664 Bv (B 4063)
abbrev rW (k:ℕ) (s:H):Bool:=!N 11998593728 2299265664 9699328064 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev xI:List H:=((a4 11998593728 [] mP).filter (V 0x7ffffffff 8521760 9320545 7)).map (fun l=>⟨0,Nat.sub 9320545 (O l),l⟩)
abbrev Bw:List (ℕ×ℕ):=[(494143296,7),(425985625,7),(221511693,6),(469763868,6),(357827925,6),(7604061,6),(218104653,6)]
abbrev mQ:List E:=T 494143325 151258628 Bw F
abbrev rX (k:ℕ) (s:H):Bool:=!N 494143325 151258628 342884697 0xfffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev xJ:List H:=((a4 494143325 [] mQ).filter (V 0xfffffffffffffff 2233928386592 2373548910689 8)).map (fun l=>⟨0,Nat.sub 2373548910689 (O l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(352322901,8)]
abbrev Qf:List E:=T 528222175 151783046 R9 (B 3055)
abbrev So (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wk:List H:=((a4 528222175 [] Qf).filter (fun l=>b8 528222175 [] l&&V 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(5506389,8)]
abbrev Qg:List E:=T 528222175 151783046 S0 (B 3063)
abbrev Sp (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wl:List H:=((a4 528222175 [1056964608] Qg).filter (fun l=>b8 528222175 [1056964608] l&&V 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(486541149,9)]
abbrev Qh:List E:=T 528222175 151783046 S1 (B 3070)
abbrev Sq (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wm:List H:=((a4 528222175 [16515072,1056964608] Qh).filter (fun l=>b8 528222175 [16515072,1056964608] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(425984025,8)]
abbrev Qi:List E:=T 528222175 151783046 S2 (B 2559)
abbrev Sr (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wn:List H:=((a4 528222175 [63,16515072,1056964608] Qi).filter (fun l=>b8 528222175 [63,16515072,1056964608] l&&V 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(425984025,8)]
abbrev Qj:List E:=T 528222175 151783046 S3 (B 3007)
abbrev Ss (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wo:List H:=((a4 528222175 [8726282760,63,16515072,1056964608] Qj).filter (fun l=>b8 528222175 [8726282760,63,16515072,1056964608] l&&V 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(436209306,8)]
abbrev Qk:List E:=T 528222175 151783046 S4 (B 2943)
abbrev Su (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wp:List H:=((a4 528222175 [1090785345,8726282760,63,16515072,1056964608] Qk).filter (fun l=>b8 528222175 [1090785345,8726282760,63,16515072,1056964608] l&&V 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(469763868,8)]
abbrev Ql:List E:=T 528222175 151783046 S5 (B 2815)
abbrev Sv (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wq:List H:=((a4 528222175 [2181570690,1090785345,8726282760,63,16515072,1056964608] Ql).filter (fun l=>b8 528222175 [2181570690,1090785345,8726282760,63,16515072,1056964608] l&&V 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev S6:List (ℕ×ℕ):=[(460064448,9)]
abbrev Qm:List E:=T 528222175 151783046 S6 (B 3069)
abbrev Sw (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wr:List H:=((a4 528222175 [4363141380,2181570690,1090785345,8726282760,63,16515072,1056964608] Qm).filter (fun l=>b8 528222175 [4363141380,2181570690,1090785345,8726282760,63,16515072,1056964608] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(460064448,8),(391906775,9),(494143325,9),(469763868,6),(5506389,6),(318768339,6),(323749056,6),(391905303,7)]
abbrev Qn:List E:=T 528222175 151783046 S7 (B 3071)
abbrev Sx (k:ℕ) (s:H):Bool:=!N 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Ws:List H:=((a4 528222175 [4032,4363141380,2181570690,1090785345,8726282760,63,16515072,1056964608] Qn).filter (fun l=>b8 528222175 [4032,4363141380,2181570690,1090785345,8726282760,63,16515072,1056964608] l&&V 0x7ffffffffffffffffffffffff 142971416741920 156444797311074 10 l)).map (fun l=>⟨0,Nat.sub 156444797311074 (O l),l⟩)
abbrev Bx:List (ℕ×ℕ):=[(2884288,4)]
abbrev mR:List E:=T 2929344 832128 Bx (B 3583)
abbrev rY (k:ℕ) (s:H):Bool:=!N 2929344 832128 2097216 0x3fff 32 k s.ls s.pz s.ws
abbrev xK:List H:=((a4 2929344 [] mR).filter (V 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev By:List (ℕ×ℕ):=[(5059776,6),(318846144,5)]
abbrev mS:List E:=T 323826880 17642624 By (B 3067)
abbrev rZ (k:ℕ) (s:H):Bool:=!N 323826880 17642624 306184256 0xffffffff 2080 k s.ls s.pz s.ws
abbrev xL:List H:=((a4 323826880 [] mS).filter (V 0xffffffff 2080 2209 7)).map (fun l=>⟨0,Nat.sub 2209 (O l),l⟩)
abbrev Bz:List (ℕ×ℕ):=[(323826880,8),(323825683,8),(318846163,7),(5059776,6)]
abbrev mT:List E:=T 323826899 17642626 Bz (B 3067)
abbrev sB (k:ℕ) (s:H):Bool:=!N 323826899 17642626 306184273 0x3fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev xM:List H:=((a4 323826899 [] mT).filter (V 0x3fffffffffffff 8521760 9316449 9)).map (fun l=>⟨0,Nat.sub 9316449 (O l),l⟩)
abbrev Ca:List (ℕ×ℕ):=[(528222175,11)]
abbrev mU:List E:=T 1073483775 151783046 Ca (B 3071)
abbrev sC (k:ℕ) (s:H):Bool:=!N 1073483775 151783046 921700729 0x7fffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev xN:List H:=((a4 1073483775 [] mU).filter (V 0x7fffffffffffffffffffffffffffffffff 32 32 11)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Cb:List (ℕ×ℕ):=[(13086229248,4)]
abbrev mV:List E:=T 15267267456 6576669312 Cb (B 3583)
abbrev sD (k:ℕ) (s:H):Bool:=!N 15267267456 6576669312 8690598144 0xfffff 32 k s.ls s.pz s.ws
abbrev xO:List H:=((a4 15267267456 [] mV).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Cc:List (ℕ×ℕ):=[(15267323904,7),(238608384,6),(15036112896,6)]
abbrev mW:List E:=T 15270993920 6577233920 Cc (B 3579)
abbrev sE (k:ℕ) (s:H):Bool:=!N 15270993920 6577233920 8693760000 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev xP:List H:=((a4 15270993920 [] mW).filter (V 0xfffffffff 133152 141473 8)).map (fun l=>⟨0,Nat.sub 141473 (O l),l⟩)
abbrev Cd:List (ℕ×ℕ):=[(187432960,4)]
abbrev mX:List E:=T 187433664 151782016 Cd (B 3581)
abbrev sF (k:ℕ) (s:H):Bool:=!N 187433664 151782016 35651648 0x3ffff 32 k s.ls s.pz s.ws
abbrev xQ:List H:=((a4 187433664 [] mX).filter (V 0x3ffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(13962052416,8)]
abbrev Qo:List E:=T 16361718720 6594232960 S8 (B 3575)
abbrev Sy (k:ℕ) (s:H):Bool:=!N 16361718720 6594232960 9767485760 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wt:List H:=((a4 16361718720 [] Qo).filter (fun l=>b8 16361718720 [] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(187433664,8)]
abbrev Qp:List E:=T 16361718720 6594232960 S9 (B 3581)
abbrev Sz (k:ℕ) (s:H):Bool:=!N 16361718720 6594232960 9767485760 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wu:List H:=((a4 16361718720 [16515072] Qp).filter (fun l=>b8 16361718720 [16515072] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(14180156224,9)]
abbrev Qq:List E:=T 16361718720 6594232960 T0 (B 3551)
abbrev Ta (k:ℕ) (s:H):Bool:=!N 16361718720 6594232960 9767485760 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wv:List H:=((a4 16361718720 [4032,16515072] Qq).filter (fun l=>b8 16361718720 [4032,16515072] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(15270936576,7),(221512512,6),(11995710144,6),(15267267456,7),(14180155392,6),(238551936,6),(187433664,6),(11998593024,6)]
abbrev Qr:List E:=T 16361718720 6594232960 T1 (B 3583)
abbrev Tb (k:ℕ) (s:H):Bool:=!N 16361718720 6594232960 9767485760 0xffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Ww:List H:=((a4 16361718720 [67645734912,4032,16515072] Qr).filter (fun l=>b8 16361718720 [67645734912,4032,16515072] l&&V 0xffffffffffffffff 142971416741920 156374986799330 9 l)).map (fun l=>⟨0,Nat.sub 156374986799330 (O l),l⟩)
abbrev Ce:List (ℕ×ℕ):=[(13962104832,7),(13958697792,7)]
abbrev mY:List E:=T 13962105664 4295266816 Ce (B 3835)
abbrev sG (k:ℕ) (s:H):Bool:=!N 13962105664 4295266816 9666838848 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev xR:List H:=((a4 13962105664 [] mY).filter (V 0x7ffffffff 2080 2145 8)).map (fun l=>⟨0,Nat.sub 2145 (O l),l⟩)
abbrev Cf:List (ℕ×ℕ):=[]
abbrev mZ:List E:=T 13962104832 4295266304 Cf (B 3955)
abbrev sH (k:ℕ) (s:H):Bool:=!N 13962104832 4295266304 9666838528 0xfffff 0 k s.ls s.pz s.ws
abbrev xS:List H:=((a4 13962104832 [] mZ).filter (V 0xfffff 0 0 8)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Cg:List (ℕ×ℕ):=[(15032442880,4)]
abbrev nA:List E:=T 15267323904 6576709632 Cg (B 3963)
abbrev sI (k:ℕ) (s:H):Bool:=!N 15267323904 6576709632 8690614272 0xfffff 32 k s.ls s.pz s.ws
abbrev xT:List H:=((a4 15267323904 [] nA).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Ch:List (ℕ×ℕ):=[(187478016,6),(184595136,6)]
abbrev nB:List E:=T 187478720 151827072 Ch (B 3963)
abbrev sJ (k:ℕ) (s:H):Bool:=!N 187478720 151827072 35651648 0x7ffffff 2080 k s.ls s.pz s.ws
abbrev xU:List H:=((a4 187478720 [] nB).filter (V 0x7ffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (O l),l⟩)
abbrev Ci:List (ℕ×ℕ):=[(7516221440,4)]
abbrev nC:List E:=T 7516221888 6442463360 Ci (B 3963)
abbrev sK (k:ℕ) (s:H):Bool:=!N 7516221888 6442463360 1073758528 0xfffff 32 k s.ls s.pz s.ws
abbrev xV:List H:=((a4 7516221888 [] nC).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Cj:List (ℕ×ℕ):=[(15036112896,6),(7518056448,5)]
abbrev nD:List E:=T 16110120960 6443282432 Cj (B 3963)
abbrev sL (k:ℕ) (s:H):Bool:=!N 16110120960 6443282432 9666838528 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev xW:List H:=((a4 16110120960 [] nD).filter (V 0x7ffffffff 2080 2209 7)).map (fun l=>⟨0,Nat.sub 2209 (O l),l⟩)
abbrev Ck:List (ℕ×ℕ):=[(11995710144,7),(11998593024,7),(187433664,6),(3272343744,5),(10907812480,5)]
abbrev nE:List E:=T 11998593728 2299265664 Ck (B 3967)
abbrev sM (k:ℕ) (s:H):Bool:=!N 11998593728 2299265664 9699328064 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev xX:List H:=((a4 11998593728 [] nE).filter (V 0x7ffffffff 545392672 596519009 8)).map (fun l=>⟨0,Nat.sub 596519009 (O l),l⟩)
abbrev Cl:List (ℕ×ℕ):=[(11995710144,7),(11998593024,7),(187433664,6)]
abbrev nF:List E:=T 11998593728 2299265664 Cl (B 4079)
abbrev sN (k:ℕ) (s:H):Bool:=!N 11998593728 2299265664 9699328064 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev xY:List H:=((a4 11998593728 [] nF).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (O l),l⟩)
abbrev Cm:List (ℕ×ℕ):=[(13962105664,8),(7516221888,6),(15036112896,6)]
abbrev nG:List E:=T 16110121920 6443283072 Cm (B 4091)
abbrev sO (k:ℕ) (s:H):Bool:=!N 16110121920 6443283072 9666838848 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev xZ:List H:=((a4 16110121920 [] nG).filter (V 0x7fffffffffffffff 133152 141472 8)).map (fun l=>⟨0,Nat.sub 141472 (O l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(15270993920,9)]
abbrev Qs:List E:=T 16361780160 6594278016 T2 (B 3579)
abbrev Tc (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wx:List H:=((a4 16361780160 [] Qs).filter (fun l=>b8 16361780160 [] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(16361718720,10)]
abbrev Qt:List E:=T 16361780160 6594278016 T3 (B 3583)
abbrev Td (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wy:List H:=((a4 16361780160 [258048] Qt).filter (fun l=>b8 16361780160 [258048] l&&V 0x7ffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(13962105664,9)]
abbrev Qu:List E:=T 16361780160 6594278016 T4 (B 3835)
abbrev Te (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Wz:List H:=((a4 16361780160 [8726282760] Qu).filter (fun l=>b8 16361780160 [8726282760] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(14180156224,9)]
abbrev Qv:List E:=T 16361780160 6594278016 T5 (B 3839)
abbrev Tf (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Xa:List H:=((a4 16361780160 [258048,8726282760] Qv).filter (fun l=>b8 16361780160 [258048,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(13962104832,9)]
abbrev Qw:List E:=T 16361780160 6594278016 T6 (B 3955)
abbrev Tg (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Xb:List H:=((a4 16361780160 [4363141380,8726282760] Qw).filter (fun l=>b8 16361780160 [4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(7633661952,7),(187478720,8),(16106189760,8),(15267323904,7)]
abbrev Qx:List E:=T 16361780160 6594278016 T7 (B 3963)
abbrev Th (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Xc:List H:=((a4 16361780160 [16515072,4363141380,8726282760] Qx).filter (fun l=>b8 16361780160 [16515072,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 8521760 9316515 10 l)).map (fun l=>⟨0,Nat.sub 9316515 (O l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(11998593728,9)]
abbrev Qy:List E:=T 16361780160 6594278016 T8 (B 3967)
abbrev Ti (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Xd:List H:=((a4 16361780160 [258048,4363141380,8726282760] Qy).filter (fun l=>b8 16361780160 [258048,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev N5:List (ℕ×ℕ):=[(7633662400,9)]
abbrev Lf:List E:=T 16361780160 6594278016 N5 (B 4027)
abbrev Lq (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Mv:List H:=((a4 16361780160 [2181570690,4363141380,8726282760] Lf).filter (fun l=>b8 16361780160 [2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev N6:List (ℕ×ℕ):=[(16361718720,10)]
abbrev Lg:List E:=T 16361780160 6594278016 N6 (B 4031)
abbrev Lr (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Mw:List H:=((a4 16361780160 [258048,2181570690,4363141380,8726282760] Lg).filter (fun l=>b8 16361780160 [258048,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev N7:List (ℕ×ℕ):=[(14180156224,9)]
abbrev Lh:List E:=T 16361780160 6594278016 N7 (B 4063)
abbrev Ls (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Mx:List H:=((a4 16361780160 [1090785345,2181570690,4363141380,8726282760] Lh).filter (fun l=>b8 16361780160 [1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev N8:List (ℕ×ℕ):=[(11998593728,9)]
abbrev Li:List E:=T 16361780160 6594278016 N8 (B 4079)
abbrev Lt (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev My:List H:=((a4 16361780160 [67645734912,1090785345,2181570690,4363141380,8726282760] Li).filter (fun l=>b8 16361780160 [67645734912,1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev N9:List (ℕ×ℕ):=[(187478016,6)]
abbrev Lj:List E:=T 16361780160 6594278016 N9 (B 4083)
abbrev Lu (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Mz:List H:=((a4 16361780160 [1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] Lj).filter (fun l=>b8 16361780160 [1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 36 10 l)).map (fun l=>⟨0,Nat.sub 36 (O l),l⟩)
abbrev O0:List (ℕ×ℕ):=[(16361717760,8),(7518028224,6),(11814044352,6),(13962052416,6),(255591360,7),(15270936576,6),(14180155392,6),(11998593024,6),(13962104832,6),(187478016,6)]
abbrev Lk:List E:=T 16361780160 6594278016 O0 (B 4087)
abbrev Lv (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev Na:List H:=((a4 16361780160 [258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] Lk).filter (fun l=>b8 16361780160 [258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 585610922974906400 658812288329992482 10 l)).map (fun l=>⟨0,Nat.sub 658812288329992482 (O l),l⟩)
abbrev O1:List (ℕ×ℕ):=[(7516221888,8)]
abbrev Ll:List E:=T 16361780160 6594278016 O1 (B 4089)
abbrev Lw (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Nb:List H:=((a4 16361780160 [16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] Ll).filter (fun l=>b8 16361780160 [16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev O2:List (ℕ×ℕ):=[(16357786560,8),(11814044352,6),(184595136,6),(13958697792,6),(7633633728,6),(13962052416,6),(11995710144,6),(14176748352,6),(15036056448,6),(255591360,7)]
abbrev Lm:List E:=T 16361780160 6594278016 O2 (B 4093)
abbrev Lx (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev Nc:List H:=((a4 16361780160 [258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] Lm).filter (fun l=>b8 16361780160 [258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 585610922974906400 640797889837287714 10 l)).map (fun l=>⟨0,Nat.sub 640797889837287714 (O l),l⟩)
abbrev O3:List (ℕ×ℕ):=[(13962105664,8),(16357848000,9),(16361779200,9),(7516221888,6),(15267323904,6),(11998638080,7),(255591360,7),(16110121920,9),(13962104832,6),(13958697792,6),(15036112896,6),(7633661952,6),(11995755200,7)]
abbrev N2:List E:=T 16361780160 6594278016 O3 (B 4091)
abbrev w6 (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev O9:List H:=((a4 16361780160 [4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] N2).filter (fun l=>b8 16361780160 [4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 153514389792333863454752 167981322020242018408546 10 l)).map (fun l=>⟨0,Nat.sub 167981322020242018408546 (O l),l⟩)
abbrev y7:List H:=[255].map (fun m=>let l:=w9 N2 m;⟨0,Nat.sub 167981322020242018408546 (O l),l⟩)
abbrev B4:List H:=y7.flatMap (h5 16361780160 0x7ffffffffffffffffffffffff 153514389792333863454752 9)
abbrev O4:List (ℕ×ℕ):=[(16361717760,8),(16357786560,8),(187433664,6),(15267323904,6),(11995710144,6),(13958697792,6),(7633661952,6),(255591360,7),(16110120960,7),(11998638080,7)]
abbrev N3:List E:=T 16361780160 6594278016 O4 F
abbrev w7 (k:ℕ) (s:H):Bool:=!N 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev P0:List H:=((a4 16361780160 [258048,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] N3).filter (fun l=>b8 16361780160 [258048,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760] l&&V 0x7ffffffffffffffffffffffff 585610922974906400 640512016814065826 10 l)).map (fun l=>⟨0,Nat.sub 640512016814065826 (O l),l⟩)
abbrev y8:List H:=[511].map (fun m=>let l:=w9 N3 m;⟨0,Nat.sub 640512016814065826 (O l),l⟩)
abbrev B5:List H:=y8.flatMap (h5 16361780160 0x7ffffffffffffffffffffffff 585610922974906400 9)
abbrev Cn:List (ℕ×ℕ):=[(3271569408,4)]
abbrev nH:List E:=T 11995754496 2298523648 Cn (B 3967)
abbrev sP (k:ℕ) (s:H):Bool:=!N 11995754496 2298523648 9697230848 0x3ffff 32 k s.ls s.pz s.ws
abbrev yA:List H:=((a4 11995754496 [] nH).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Co:List (ℕ×ℕ):=[(13958697792,7),(7516221888,6),(15032443776,6)]
abbrev nI:List E:=T 16106189760 6442496640 Co (B 4063)
abbrev sQ (k:ℕ) (s:H):Bool:=!N 16106189760 6442496640 9663693120 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev yB:List H:=((a4 16106189760 [] nI).filter (V 0x7ffffffff 133152 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (O l),l⟩)
abbrev Cp:List (ℕ×ℕ):=[(16110120960,8),(14180155392,7),(7635468288,7),(7633661952,7),(15267323904,7),(11998593024,6)]
abbrev nJ:List E:=T 16361779200 6594277376 Cp (B 2015)
abbrev sR (k:ℕ) (s:H):Bool:=!N 16361779200 6594277376 9767501824 0x7fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev yC:List H:=((a4 16361779200 [] nJ).filter (V 0x7fffffffffffffff 34905131040 38160443553 9)).map (fun l=>⟨0,Nat.sub 38160443553 (O l),l⟩)
abbrev Cq:List (ℕ×ℕ):=[(3461965,9),(62415,8),(3993615,8),(1835463,6),(3670926,6),(29127,6),(3727374,6)]
abbrev nK:List E:=T 3994575 832134 Cq (B 4062)
abbrev sS (k:ℕ) (s:H):Bool:=!N 3994575 832134 3162441 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev yD:List H:=((a4 3994575 [] nK).filter (V 0x7fffffffffffffff 2233928386592 2443359164512 9)).map (fun l=>⟨0,Nat.sub 2443359164512 (O l),l⟩)
abbrev Cr:List (ℕ×ℕ):=[(11998593024,7)]
abbrev nL:List E:=T 29451091968 2299265024 Cr (B 2031)
abbrev sT (k:ℕ) (s:H):Bool:=!N 29451091968 2299265024 27151826944 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev yE:List H:=((a4 29451091968 [] nL).filter (V 0x7ffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Cs:List (ℕ×ℕ):=[(24702185472,8),(25087967232,8),(22900985856,7),(7633661952,7),(7518056448,6)]
abbrev nM:List E:=T 25088061440 6460092416 Cs (B 2015)
abbrev sU (k:ℕ) (s:H):Bool:=!N 25088061440 6460092416 18627969024 0xffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev yF:List H:=((a4 25088061440 [] nM).filter (V 0xffffffffffffffff 545392672 596256865 9)).map (fun l=>⟨0,Nat.sub 596256865 (O l),l⟩)
abbrev Ct:List (ℕ×ℕ):=[(6125015,10)]
abbrev nN:List E:=T 392000983 17642630 Ct (B 4062)
abbrev sV (k:ℕ) (s:H):Bool:=!N 392000983 17642630 374358353 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev yG:List H:=((a4 392000983 [] nN).filter (V 0xfffffffffffffffffffffffff 32 32 10)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(766958445,12)]
abbrev Zp:List E:=T 68719476735 6594475654 U4 (B 2014)
abbrev U5:List (ℕ×ℕ):=[(68719476672,13)]
abbrev Zq:List E:=T 68719476735 6594475654 U5 (B 2015)
abbrev U6:List (ℕ×ℕ):=[(1005326016,10)]
abbrev Zr:List E:=T 68719476735 6594475654 U6 (B 2031)
abbrev U7:List (ℕ×ℕ):=[(1005326016,10)]
abbrev Zs:List E:=T 68719476735 6594475654 U7 (B 2039)
abbrev U8:List (ℕ×ℕ):=[(68719476672,13)]
abbrev Zt:List E:=T 68719476735 6594475654 U8 (B 2043)
abbrev U9:List (ℕ×ℕ):=[(1005326016,10)]
abbrev Zu:List E:=T 68719476735 6594475654 U9 (B 2045)
abbrev V0:List (ℕ×ℕ):=[(11983725,10)]
abbrev Zv:List E:=T 68719476735 6594475654 V0 (B 2046)
abbrev V1:List (ℕ×ℕ):=[(68719476672,13)]
abbrev Zw:List E:=T 68719476735 6594475654 V1 (B 2047)
abbrev V2:List (ℕ×ℕ):=[(494262109,12)]
abbrev Zx:List E:=T 68719476735 6594475654 V2 (B 3038)
abbrev V3:List (ℕ×ℕ):=[(33814218688,11)]
abbrev Zy:List E:=T 68719476735 6594475654 V3 (B 3039)
abbrev V4:List (ℕ×ℕ):=[(33814218688,11)]
abbrev Zz:List E:=T 68719476735 6594475654 V4 (B 3055)
abbrev V5:List (ℕ×ℕ):=[(33814218688,11)]
abbrev aA:List E:=T 68719476735 6594475654 V5 (B 3063)
abbrev V6:List (ℕ×ℕ):=[(323826899,10)]
abbrev aB:List E:=T 68719476735 6594475654 V6 (B 3067)
abbrev V7:List (ℕ×ℕ):=[(33814218688,11)]
abbrev aC:List E:=T 68719476735 6594475654 V7 (B 3069)
abbrev V8:List (ℕ×ℕ):=[(486541149,9)]
abbrev aD:List E:=T 68719476735 6594475654 V8 (B 3070)
abbrev V9:List (ℕ×ℕ):=[(1073483775,12)]
abbrev aE:List E:=T 68719476735 6594475654 V9 (B 3071)
abbrev W0:List (ℕ×ℕ):=[(494262109,12)]
abbrev aF:List E:=T 68719476735 6594475654 W0 (B 3550)
abbrev W1:List (ℕ×ℕ):=[(14180156224,9)]
abbrev aG:List E:=T 68719476735 6594475654 W1 (B 3551)
abbrev W2:List (ℕ×ℕ):=[(16361780160,11)]
abbrev aH:List E:=T 68719476735 6594475654 W2 (B 3567)
abbrev W3:List (ℕ×ℕ):=[(16361780160,11)]
abbrev aI:List E:=T 68719476735 6594475654 W3 (B 3575)
abbrev W4:List (ℕ×ℕ):=[(16361780160,11)]
abbrev aJ:List E:=T 68719476735 6594475654 W4 (B 3579)
abbrev W5:List (ℕ×ℕ):=[(16361780160,11)]
abbrev aK:List E:=T 68719476735 6594475654 W5 (B 3581)
abbrev W6:List (ℕ×ℕ):=[(486541149,9)]
abbrev aL:List E:=T 68719476735 6594475654 W6 (B 3582)
abbrev W7:List (ℕ×ℕ):=[(16361718720,10)]
abbrev aM:List E:=T 68719476735 6594475654 W7 (B 3583)
abbrev W8:List (ℕ×ℕ):=[(494262109,12)]
abbrev aN:List E:=T 68719476735 6594475654 W8 (B 3806)
abbrev W9:List (ℕ×ℕ):=[(14180156224,9)]
abbrev aO:List E:=T 68719476735 6594475654 W9 (B 3807)
abbrev X0:List (ℕ×ℕ):=[(14180156224,9)]
abbrev aP:List E:=T 68719476735 6594475654 X0 (B 3823)
abbrev X1:List (ℕ×ℕ):=[(14180156224,9)]
abbrev aQ:List E:=T 68719476735 6594475654 X1 (B 3831)
abbrev X2:List (ℕ×ℕ):=[(13962105664,9)]
abbrev aR:List E:=T 68719476735 6594475654 X2 (B 3835)
abbrev X3:List (ℕ×ℕ):=[(14180156224,9)]
abbrev aS:List E:=T 68719476735 6594475654 X3 (B 3837)
abbrev X4:List (ℕ×ℕ):=[(486541149,9)]
abbrev aT:List E:=T 68719476735 6594475654 X4 (B 3838)
abbrev X5:List (ℕ×ℕ):=[(14180156224,9)]
abbrev aU:List E:=T 68719476735 6594475654 X5 (B 3839)
abbrev X6:List (ℕ×ℕ):=[(11998593728,9),(255651855,10),(3994575,10),(50164067200,10),(392000983,11)]
abbrev aV:List E:=T 68719476735 6594475654 X6 (B 3934)
abbrev X7:List (ℕ×ℕ):=[(11998593728,9)]
abbrev aW:List E:=T 68719476735 6594475654 X7 (B 3935)
abbrev X8:List (ℕ×ℕ):=[(11998593728,9)]
abbrev aX:List E:=T 68719476735 6594475654 X8 (B 3951)
abbrev X9:List (ℕ×ℕ):=[(11998593728,9)]
abbrev aY:List E:=T 68719476735 6594475654 X9 (B 3959)
abbrev Y0:List (ℕ×ℕ):=[(16361780160,11)]
abbrev aZ:List E:=T 68719476735 6594475654 Y0 (B 3963)
abbrev Y1:List (ℕ×ℕ):=[(11998593728,9)]
abbrev bA:List E:=T 68719476735 6594475654 Y1 (B 3965)
abbrev Y2:List (ℕ×ℕ):=[(119275527,7),(11998593728,9),(234881934,7),(62415,8)]
abbrev bB:List E:=T 68719476735 6594475654 Y2 (B 3966)
abbrev Y3:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bC:List E:=T 68719476735 6594475654 Y3 (B 3967)
abbrev Y4:List (ℕ×ℕ):=[(494262109,12)]
abbrev bD:List E:=T 68719476735 6594475654 Y4 (B 3998)
abbrev Y5:List (ℕ×ℕ):=[(14180156224,9)]
abbrev bE:List E:=T 68719476735 6594475654 Y5 (B 3999)
abbrev Y6:List (ℕ×ℕ):=[(11998593728,9)]
abbrev bF:List E:=T 68719476735 6594475654 Y6 (B 4015)
abbrev Y7:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bG:List E:=T 68719476735 6594475654 Y7 (B 4023)
abbrev Y8:List (ℕ×ℕ):=[(7633662400,9)]
abbrev bH:List E:=T 68719476735 6594475654 Y8 (B 4027)
abbrev Y9:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bI:List E:=T 68719476735 6594475654 Y9 (B 4029)
abbrev Z0:List (ℕ×ℕ):=[(486541149,9)]
abbrev bJ:List E:=T 68719476735 6594475654 Z0 (B 4030)
abbrev Z1:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bK:List E:=T 68719476735 6594475654 Z1 (B 4031)
abbrev Z2:List (ℕ×ℕ):=[(494262109,12)]
abbrev bL:List E:=T 68719476735 6594475654 Z2 (B 4062)
abbrev Z3:List (ℕ×ℕ):=[(14180156224,9)]
abbrev bM:List E:=T 68719476735 6594475654 Z3 (B 4063)
abbrev Z4:List (ℕ×ℕ):=[(11998593728,9)]
abbrev bN:List E:=T 68719476735 6594475654 Z4 (B 4079)
abbrev Z5:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bO:List E:=T 68719476735 6594475654 Z5 (B 4087)
abbrev Z6:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bP:List E:=T 68719476735 6594475654 Z6 (B 4091)
abbrev Z7:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bQ:List E:=T 68719476735 6594475654 Z7 (B 4093)
abbrev Z8:List (ℕ×ℕ):=[(486541149,9)]
abbrev bR:List E:=T 68719476735 6594475654 Z8 (B 4094)
abbrev Z9:List (ℕ×ℕ):=[(16361780160,11)]
abbrev bS:List E:=T 68719476735 6594475654 Z9 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5P:X 1820 1540 280 0x1ff 0 0 3 Gx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5Q:X 15270936576 6577192960 8693743616 0xfffff 32 34 6 A5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5R:X 31632773120 4446326784 27186446336 0x7fffffffffffffff 545392672 579479714 9 Gy=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2T:X 47983017984 4429348864 43553669120 0xfffff 32 34 6 Er=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2U:X 3408717 262660 3146057 0x3ffff 0 0 4 Es=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2V:X 57797512512 4311745536 53485766976 0x7ffffff 32 33 6 Et=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2W:X 56922430784 4295431168 52626999616 0xfffffffffffffff 133152 141474 9 Eu=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2X:X 13962052416 4295229952 9666822464 0x3ffff 0 0 5 Ev=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2Y:X 14180156224 4446224896 9733931328 0x7ffffffff 133152 141409 8 Ew=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2Z:X 55848422656 4295164928 51553257728 0xffffffff 32 32 7 Ex=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q30:X 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 38177216609 11 Ey=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q31:X 54093 37380 16713 0xfffff 32 33 5 Ez=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q32:X 62415 45702 16713 0x7ffffffff 32 32 6 Fa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q33:X 910 646 264 0xff 0 0 3 Fb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q34:X 3461952 299520 3162432 0xfffff 32 32 4 Fc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q35:X 654313959 16777350 637536609 0xffffffff 32 31 5 Fd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q36:X 906194358 205958 905988400 0x7fffffffffffffff 8521760 9050272 7 Fe=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q37:X 973082298 134219394 838862904 0x7ffffffff 32 33 6 Ff=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q38:X 184550091 150995586 33554505 0xfffff 32 33 5 Fg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q39:X 721423083 150995586 570427497 0x7ffffffff 2080 2144 6 Fh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3a:X 1040445374 134456966 905988408 0xfffffffffffffffffffffffff 545392672 596519073 9 Fi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3b:X 15036112896 6443016192 8593096704 0xfffff 32 33 5 Fj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3c:X 41439879168 6442590208 34997288960 0xfffff 32 33 5 Fk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3d:X 41439881600 6442590336 34997291264 0x7ffffffff 2080 2145 7 Fl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3e:X 45801974400 2281874048 43520100352 0x7ffffffff 32 35 7 Fm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3f:X 42540625920 6460157952 36080467968 0xffffffffffffffff 8521760 9320545 9 Fn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3g:X 732695232 151782016 580913216 0xfffffffff 32 35 7 Fo=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3h:X 1005326016 151783040 853542976 0xffffffffffffff 8521760 9054369 9 Fp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3i:X 46892321472 2298479232 44593842240 0x7ffffffff 32 35 7 Fq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3j:X 1005326016 151783040 853542976 0xffffffffffffff 8521760 9050209 9 Fr=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3k:X 698616384 151257600 547358784 0xfffff 32 34 6 Fs=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3l:X 749914880 134382080 615532800 0xffffffff 0 0 7 Ft=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3m:X 37590141120 2148270208 35441870912 0xfffff 0 0 7 Fu=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3n:X 37590141120 2148270208 35441870912 0xfffff 0 0 7 Fv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3o:X 187433664 151782016 35651648 0x3ffff 32 33 5 Fw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3p:X 255591360 151782016 103809344 0xfffffffff 8521760 8788064 6 Fx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3q:X 704817834 134390402 570427432 0x7ffffffff 32 32 5 Fy=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nO:X 732871360 151958144 580913216 0xfffffffffffffff 8521760 8788064 7 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dY:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 33 9 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dZ:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 33 9 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eA:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 33 9 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eB:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 33 9 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eC:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 34 9 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eD:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 33 9 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 34 9 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eF:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 32 34 9 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:X 801045440 151958144 649087296 0xfffffffffffffffffffffffff 142971416741920 156374953773346 9 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nP:X 251659215 150995590 100663625 0xfffffffff 142971416741920 156374986528865 7 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nQ:X 255591375 151782022 103809353 0xffffffffffffffff 2080 2080 8 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nR:X 385877463 16778374 369099089 0x7ffffffff 2080 2080 6 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nS:X 800852975 151782022 649070953 0xffffffffffffffffffffffff 9150170671482912 10007929361672352 9 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nT:X 58254 41606 16648 0x3ffff 32 32 4 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nU:X 251719695 151040006 100679689 0x7ffffffff 545392672 579475488 6 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:X 184595147 151040642 33554505 0xffffffff 2080 2144 6 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:X 251720655 151040646 100680009 0x7fffffffffffffff 142971416741920 156305176533088 8 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nX:X 721599211 151171714 570427497 0x7fffffffffffffff 133152 137248 7 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nY:X 11983680 430592 11553088 0x7ffffffff 32 32 5 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nZ:X 788724719 151171718 637553001 0xfffffffffffffffffffffffff 2233928386592 2443358910560 9 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:X 1023663936 151229952 872433984 0xffffffffffffff 32 32 6 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oB:X 688036457 151163392 536873065 0xfffffffff 0 0 5 Ar=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:X 755161965 151163396 603998569 0x7fffffffffffffff 8521760 9054370 8 As=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:X 13962105664 4295266816 9666838848 0x7ffffffff 545392672 596519009 7 At=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oE:X 13847860 197636 13650224 0xffffffff 32 32 6 Au=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oF:X 13897077 263172 13633905 0x7ffffff 32 32 6 Av=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oG:X 15036112896 6443016192 8593096704 0xfffff 32 33 5 Aw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oH:X 3461952 299520 3162432 0xfffff 32 33 5 Ax=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oI:X 14114165 463876 13650289 0xfffffffffffffff 34905131040 37086701665 8 Ay=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eH:X 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 34 9 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eI:X 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 32 9 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eJ:X 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 33 9 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eK:X 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 32 9 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eL:X 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 32 32 9 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eM:X 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 142971416741920 156442616019170 9 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oJ:X 7604061 263684 7340377 0xffffffff 2080 2145 5 Az=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oK:X 391906775 17564806 374341969 0x7fffffffffffffff 142971416741920 156305176799329 8 Ba=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oL:X 3994575 832134 3162441 0x7fffffffffffffff 2080 2080 7 Bb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM:X 392000960 17642624 374358336 0xffffffffffffffff 8521760 9054240 7 Bc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oN:X 392000983 17642630 374358353 0xfffffffffffffffffffffffff 2233928386592 2443358902368 9 Bd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oO:X 1005567680 152024704 853542976 0xffffffffffffffffffffffff 32 32 8 Be=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oP:X 989859579 150996610 838862969 0x3fffffffffffff 2080 2144 7 Bf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oQ:X 64356335296 2299508352 62056826944 0xfffffffffffffffffffffffffffffffffffffff 2080 2144 9 Bg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eN:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eO:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eP:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eQ:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eR:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eS:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 37 12 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eT:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 12 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eU:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 12 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 12 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:X 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 151907130288290 12 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR:X 218104653 150995460 67109193 0xfffff 32 35 7 Bh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oS:X 477103900 134219268 342884632 0xffffffff 32 32 8 Bi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oT:X 221564941 151293956 70270985 0xfffffffff 32 32 8 Bj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oU:X 352322901 16778244 335544657 0x3ffff 0 0 7 Bk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oV:X 426088025 151361024 274727001 0xffffffffffffff 2080 2080 7 Bl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oW:X 14180156224 4446224896 9733931328 0x7ffffffff 133152 141409 8 Bm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oX:X 30541987840 4429283328 26112704512 0xffffffff 32 32 7 Bn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eX:X 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 545392672 579479714 11 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eY:X 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 8521760 9320609 11 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:X 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 142971416741920 160771942791329 11 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oY:X 425984025 151257088 274726937 0x3ffff 0 0 7 Bo=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oZ:X 425984025 151257088 274726937 0x3ffff 0 0 7 Bp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pA:X 7516221888 6442463360 1073758528 0xfffff 32 35 7 Bq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pB:X 469763868 134219268 335544600 0xfffff 32 35 7 Br=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pC:X 323749056 17564800 306184256 0xfffff 32 34 6 Bs=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pD:X 1950 1670 280 0x7fff 32 32 4 Bt=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pE:X 460064448 151783040 308281408 0x7ffffffff 8521760 9320545 8 Bu=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pF:X 11998593728 2299265664 9699328064 0x7ffffffff 8521760 9320545 7 Bv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pG:X 494143325 151258628 342884697 0xfffffffffffffff 2233928386592 2373548910689 8 Bw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 34 10 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 34 10 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 33 10 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 34 10 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 34 10 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 34 10 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 34 10 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 33 10 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:X 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 142971416741920 156444797311074 10 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pH:X 2929344 832128 2097216 0x3fff 32 33 5 Bx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pI:X 323826880 17642624 306184256 0xffffffff 2080 2209 7 By=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pJ:X 323826899 17642626 306184273 0x3fffffffffffff 8521760 9316449 9 Bz=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pK:X 1073483775 151783046 921700729 0x7fffffffffffffffffffffffffffffffff 32 32 11 Ca=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL:X 15267267456 6576669312 8690598144 0xfffff 32 34 6 Cb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pM:X 15270993920 6577233920 8693760000 0xfffffffff 133152 141473 8 Cc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pN:X 187433664 151782016 35651648 0x3ffff 32 35 7 Cd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:X 16361718720 6594232960 9767485760 0xffffffffffffffff 32 33 9 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:X 16361718720 6594232960 9767485760 0xffffffffffffffff 32 33 9 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:X 16361718720 6594232960 9767485760 0xffffffffffffffff 32 32 9 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:X 16361718720 6594232960 9767485760 0xffffffffffffffff 142971416741920 156374986799330 9 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pO:X 13962105664 4295266816 9666838848 0x7ffffffff 2080 2145 8 Ce=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pP:X 13962104832 4295266304 9666838528 0xfffff 0 0 8 Cf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pQ:X 15267323904 6576709632 8690614272 0xfffff 32 34 6 Cg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pR:X 187478720 151827072 35651648 0x7ffffff 2080 2145 7 Ch=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pS:X 7516221888 6442463360 1073758528 0xfffff 32 33 5 Ci=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pT:X 16110120960 6443282432 9666838528 0x7ffffffff 2080 2209 7 Cj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pU:X 11998593728 2299265664 9699328064 0x7ffffffff 545392672 596519009 8 Ck=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pV:X 11998593728 2299265664 9699328064 0x7ffffffff 133152 141409 8 Cl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pW:X 16110121920 6443283072 9666838848 0x7fffffffffffffff 133152 141472 8 Cm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 32 10 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 8521760 9316515 10 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 32 10 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 33 10 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 36 10 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 585610922974906400 658812288329992482 10 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 32 34 10 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 585610922974906400 640797889837287714 10 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 153514389792333863454752 167981322020242018408546 10 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:X 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 585610922974906400 640512016814065826 10 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pX:X 11995754496 2298523648 9697230848 0x3ffff 32 33 5 Cn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pY:X 16106189760 6442496640 9663693120 0x7ffffffff 133152 137312 7 Co=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pZ:X 16361779200 6594277376 9767501824 0x7fffffffffffffff 34905131040 38160443553 9 Cp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA:X 3994575 832134 3162441 0x7fffffffffffffff 2233928386592 2443359164512 9 Cq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qB:X 29451091968 2299265024 27151826944 0x7ffffffff 32 32 7 Cr=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qC:X 25088061440 6460092416 18627969024 0xffffffffffffffff 545392672 596256865 9 Cs=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qD:X 392000983 17642630 374358353 0xfffffffffffffffffffffffff 32 32 10 Ct=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bU:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bV:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bW:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bX:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bY:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bZ:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cA:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cB:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cC:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cE:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cQ:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cR:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cS:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cW:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 579746020 13 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 X9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dG:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9857318 13 Y2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dH:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Y3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Y7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dO:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dP:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dU:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dW:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dX:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m4:(((Y [(4,10),(4,2),(4,8),(2,9),(10,33),(9,31),(8,27),(4,25),(3,21),(2,19)] 10907811840 1820 F F&&Y [(21,30),(30,33),(27,18),(21,15),(21,20),(20,26),(15,12),(18,32),(15,19),(14,25),(12,31)] 13962104832 15270936576 (B 4063) (B 3583))&&(Y [(21,30),(30,33),(27,19),(21,25),(25,24),(24,31),(21,20),(20,26),(19,18),(18,32)] 14180155392 15270936576 (B 4063) (B 3583)&&Y [(21,34),(21,30),(30,33),(27,20),(27,28),(20,24),(24,32),(21,16),(20,14),(16,12),(16,19),(14,25),(12,31)] 22900985856 15270936576 (B 2015) (B 3583)))&&((Y [(21,34),(21,30),(30,33),(27,22),(22,18),(21,16),(22,20),(21,14),(20,26),(16,12),(18,32),(16,19),(14,25),(12,31)] 22554169344 15270936576 (B 2015) (B 3583)&&Y [(21,34),(21,20),(27,32),(21,28),(21,16),(20,15),(16,14),(16,19),(15,31),(14,25)] 30534647808 15270936576 (B 2015) (B 3583))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r7:(((Y [(29,11),(29,9),(29,28),(28,8),(24,27),(11,6),(6,5),(8,3),(9,2),(17,16),(16,0),(12,15),(11,22),(9,18),(8,20),(6,21),(5,34),(3,30),(2,32),(0,33)] 755161965 31632773120 (B 4062) (B 2015)&&Y [(29,23),(23,17),(17,5),(29,28),(28,3),(23,22),(22,2),(17,16),(16,0),(5,34),(3,33),(2,32),(0,30)] 766955565 31632773120 (B 4062) (B 2015))&&(Y [(4,10),(3,9),(2,8),(10,35),(9,33),(8,32),(4,17),(3,15),(2,14)] 47244820480 1820 F F&&Y [(33,34),(16,11),(16,10),(16,15),(15,8),(11,29),(10,27),(8,26)] 55834791168 47983017984 (B 2015) (B 2015)))&&((Y [(30,33),(20,18),(23,29),(20,26),(18,27),(12,15)] 39738298368 47983017984 (B 2015) (B 2015)&&Y [(20,18),(18,21),(8,9),(21,34),(20,32),(18,30),(8,2),(9,28),(8,0),(6,3),(3,26),(2,24),(0,10)] 22900901184 3408717 F F)&&(Y [(29,23),(28,22),(26,20),(24,18),(23,35),(22,34),(20,30),(18,32),(6,8)] 56922213696 57797512512 (B 2015) (B 2031)&&Y [(21,15),(15,9),(9,5),(21,3),(21,22),(15,2),(15,16),(9,0),(9,10),(5,35),(3,34),(2,32),(0,30)] 11983725 56922430784 (B 2046) (B 2015))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r9:(((Y [(27,30),(30,21),(27,31),(25,24),(24,19),(21,9),(19,8),(19,6),(9,32),(8,26),(6,20)] 14176748352 15270936576 (B 4063) (B 3583)&&Y [(21,30),(9,32),(6,20)] 13962052416 13962052416 (B 4063) (B 3583))&&(Y [(3,33),(2,32),(0,30)] 221512525 14180156224 (B 4062) (B 4063)&&Y [(29,26),(29,24),(29,11),(26,8),(24,10),(11,12),(8,5),(12,2),(12,16),(11,23),(10,0),(8,20),(6,22),(5,35),(2,32),(0,34)] 620910949 55848422656 (B 2046) (B 2015)))&&((Y [(29,11),(27,10),(26,8),(21,22),(15,16),(11,5),(10,3),(8,2),(5,35),(3,34),(2,32)] 749912108 55848422656 (B 2046) (B 2015)&&((B 2014)).all (fun a=>((B 4062)).contains a))&&(((B 2014)).all (fun a=>((B 4062)).contains a)&&((B 2014)).all (fun a=>((B 2046)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t0:(((((B 2014)).all (fun a=>((B 4062)).contains a)&&((B 2014)).all (fun a=>((B 2046)).contains a))&&(((B 2014)).all (fun a=>((B 2046)).contains a)&&Y [(8,9),(10,15),(9,14),(8,12),(0,4),(0,3)] 53261 1820 F F))&&((Y [(12,15),(15,17),(12,16),(6,9),(9,11),(6,10),(0,3),(3,5),(0,4)] 224694 62415 F F&&Y [(2,7),(2,1),(8,21),(7,18),(1,3),(3,15),(2,12),(1,6)] 2396736 910 F F)&&(Y [(8,28),(20,26),(14,25),(14,10),(14,7),(10,9),(9,2),(8,21),(7,15),(4,1),(4,6),(2,18),(1,12)] 369100182 3461952 F F&&Y [(0,3),(3,26),(0,25),(2,24),(7,9),(6,8),(3,1),(2,12),(1,15),(0,14)] 117440967 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t1:(((Y [(11,29),(5,28),(17,7),(7,1),(5,25),(11,8),(1,2),(8,26),(7,16),(5,14),(5,6),(2,24),(1,10),(0,4)] 872631604 654313959 F F&&Y [(8,14),(14,29),(20,26),(8,25),(9,17),(14,21),(9,15),(9,13),(9,5),(8,2),(5,1),(5,6),(2,18),(1,12)] 637689894 3461952 F F)&&(Y [(8,29),(9,27),(6,25),(9,11),(11,7),(7,5),(11,14),(9,15),(8,3),(7,12),(6,1),(5,20),(3,21),(1,18)] 704645802 3461952 F F&&Y [(8,9),(10,27),(9,25),(8,24),(1,4),(1,0),(1,2),(0,3)] 184549387 1820 F F))&&((Y [(0,26),(7,9),(6,8),(5,29),(3,25),(0,24),(1,27),(0,2)] 771754926 721423083 F F&&Y [(6,12),(12,29),(9,27),(8,26),(6,17),(0,5)] 738377772 54093 F F)&&(Y [(12,17),(6,11),(0,5)] 183084 54093 F F&&Y [(5,35),(4,34),(3,33),(2,32),(1,31)] 67612438400 1040445374 (B 2047) (B 2047))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t4:(((Y [(8,9),(2,3),(9,33),(8,32),(7,31),(3,15),(2,14),(1,13)] 15032442880 910 F F&&Y [(33,35),(17,11),(17,8),(17,15),(15,7),(11,21),(8,20),(7,19)] 40802347392 15036112896 (B 2043) (B 3579))&&(Y [(8,9),(2,3),(9,35),(8,32),(7,31),(3,17),(2,14),(1,13)] 40802344960 910 F F&&Y [(11,23),(8,20),(7,19)] 41449840640 41439881600 (B 2043) (B 2043)))&&((Y [(2,9),(9,3),(9,7),(8,33),(7,1),(3,31),(2,27),(1,25)] 10905191040 910 F F&&Y [(30,25),(29,35),(27,24),(25,33),(24,31),(11,9),(9,7),(7,23),(7,15),(7,13),(11,19),(9,18),(7,12)] 38177484800 45801974400 (B 2043) (B 2043))&&(Y [(3,8),(2,9),(0,12),(12,35),(12,15),(9,32),(8,30),(6,29),(3,26),(2,24),(0,17)] 40349356032 54093 F F&&Y [(3,8),(2,9),(0,12),(12,35),(12,15),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] 39738298368 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t5:(((Y [(9,2),(8,21),(7,1),(1,3),(3,19),(2,18),(1,6)] 2884288 910 F F&&Y [(5,23),(4,22),(3,21),(1,19)] 988286592 973082298 (B 2047) (B 2047))&&(Y [(6,28),(7,5),(5,0),(11,29),(0,24),(9,27),(7,23),(6,25),(5,22),(3,21),(1,18),(0,10)] 971247168 721423083 F F&&Y [(0,28),(5,3),(0,1),(3,11),(5,6),(3,9),(1,7),(11,29),(0,24),(9,23),(7,27),(6,25),(5,22),(3,19),(1,18),(0,10)] 869010624 721423083 F F))&&((((B 2031)).all (fun a=>((B 2047)).contains a)&&Y [(23,11),(21,6),(19,9),(18,7),(11,29),(9,24),(7,27),(6,25)] 732695232 732695232 (B 2045) (B 2031))&&(Y [(28,23),(28,22),(22,21),(28,6),(6,18),(23,35),(22,30),(21,33),(18,31),(11,29),(7,24),(9,27),(7,10),(6,25)] 971247168 46892321472 (B 2045) (B 2031)&&Y [(28,23),(28,22),(28,19),(23,35),(28,30),(22,33),(19,31),(23,11),(22,6),(19,9),(18,7),(11,29),(9,24),(9,10),(7,27),(6,25)] 869010624 46892321472 (B 2045) (B 2031))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t6:(((((B 2045)).all (fun a=>((B 2047)).contains a)&&Y [(7,1),(1,8),(8,27),(7,24),(1,3),(3,21),(2,18),(1,6)] 153354816 910 F F)&&(Y [(23,29),(22,28),(21,25),(19,27),(18,24),(7,9)] 1005326016 1005326016 (B 2039) (B 2031)&&Y [(23,29),(21,25),(19,27),(18,24),(7,9)] 732695232 732695232 (B 2039) (B 2031)))&&((Y [(24,23),(24,21),(24,18),(24,7),(23,35),(21,33),(18,31),(12,13),(11,29),(9,27),(7,6),(6,25)] 698784320 45801974400 (B 2043) (B 2043)&&Y [(25,21),(23,29),(21,19),(19,27),(18,24),(7,9)] 596379840 698616384 (B 1919) (B 1535))&&(Y [(24,27),(11,23),(9,18),(6,21)] 698616384 698616384 (B 1983) (B 1535)&&Y [(9,8),(8,6),(6,18),(18,27),(9,26),(8,25),(6,19),(9,15),(8,14),(6,12),(6,7)] 238551936 3461952 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t7:(((Y [(20,21),(20,18),(21,26),(20,14),(18,15),(18,12),(15,25),(14,24),(12,19),(7,9)] 119275968 3461952 F F&&Y [(15,27),(14,26),(12,24)] 221512512 3461952 F F)&&(Y [(26,29),(20,23),(8,11)] 732695232 255591360 F F&&Y [(14,12),(12,20),(20,29),(15,27),(14,24),(12,23),(8,11)] 698616384 3461952 F F))&&((Y [(9,6),(8,20),(20,29),(6,18),(18,27),(9,25),(8,23),(6,19),(8,14),(9,15),(8,11),(6,12),(6,7)] 715655808 3461952 F F&&Y [(20,21),(21,29),(20,25),(18,15),(18,12),(15,24),(14,23),(12,19),(8,11),(8,7),(7,9)] 596379840 3461952 F F)&&(Y [(5,23),(3,21),(1,19)] 715827840 704817834 F F&&Y [(24,7),(7,5),(7,3),(5,1),(3,23),(3,13),(11,29),(9,27),(7,21),(1,25),(5,18),(3,12),(1,6)] 698784320 704817834 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t8:(((Y [(5,24),(24,3),(24,1),(3,11),(5,7),(3,23),(3,15),(3,13),(11,29),(9,19),(7,27),(1,25),(5,18),(3,12),(1,6)] 596523200 704817834 F F&&((B 2047)).all (fun a=>a==1090785345||((B 1983)).contains a))&&(((B 2047)).all (fun a=>a==2181570690||((B 1919)).contains a)&&((B 2047)).all (fun a=>a==4032||((B 2045)).contains a)))&&((((B 2047)).all (fun a=>a==8726282760||((B 1535)).contains a)&&((B 2047)).all (fun a=>a==258048||((B 2043)).contains a))&&(((B 2047)).all (fun a=>a==4363141380||((B 1791)).contains a)&&((B 2047)).all (fun a=>a==16515072||((B 2039)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((((B 2047)).all (fun a=>a==1056964608||((B 2031)).contains a)&&Y [(0,26),(7,9),(6,8),(3,25),(0,24),(1,27),(0,2)] 234881934 184550091 F F)&&(Y [(15,27),(14,26),(12,24)] 218104653 54093 F F&&Y [(8,9),(10,27),(9,26),(8,24),(0,4),(0,3)] 218103821 1820 F F))&&((Y [(4,3),(3,2),(2,26),(4,25),(3,24),(4,1),(3,0),(2,10),(1,9),(0,8)] 117440519 1820 F F&&Y [(2,27),(4,26),(3,25),(4,1),(3,8),(2,10),(1,9)] 234881038 1820 F F)&&(Y [(24,27),(6,9),(9,21),(8,20),(7,19),(6,18),(0,3)] 255590415 251659215 F F&&Y [(0,28),(3,25),(2,24),(2,12),(2,10),(0,7),(7,15),(3,14),(3,6),(3,4),(2,1),(1,9),(0,8)] 318768339 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((Y [(27,7),(7,25),(25,21),(7,1),(21,8),(1,26),(7,2),(1,20),(1,10),(8,28),(7,18),(1,4),(4,9),(1,6),(2,24),(1,3)] 221512525 385877463 F F&&Y [(26,0),(0,3),(3,1),(6,9),(6,7),(11,23),(9,20),(7,19),(6,18),(5,29),(3,2),(2,24),(1,27),(0,25)] 664535079 721423083 F F)&&(Y [(24,27),(6,9),(11,23),(9,21),(7,19),(6,18),(0,3)] 732692523 721423083 F F&&Y [(2,0),(2,3),(8,6),(6,9),(0,27),(3,26),(2,25),(9,21),(8,20),(6,19),(3,14),(2,12),(0,15),(0,1)] 238551054 54093 F F))&&((Y [(5,35),(3,33),(2,32),(1,31),(0,30)] 51266718656 800852975 F F&&Y [(0,26),(7,6),(6,9),(9,15),(7,14),(6,13),(3,25),(0,24),(1,27),(0,2)] 234938382 184550091 F F)&&(Y [(26,0),(0,3),(3,1),(6,9),(6,7),(9,14),(7,13),(6,12),(3,2),(2,24),(1,27),(0,25)] 117469191 184550091 F F&&Y [(10,15),(4,14),(3,8)] 49932 1820 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((Y [(15,3),(15,9),(15,13),(3,27),(13,1),(9,25),(1,24),(7,12),(3,14),(1,0),(1,2),(0,8)] 184594443 58254 F F&&Y [(20,21),(23,29),(21,26),(20,25),(18,24),(13,15),(7,9)] 654473664 11983680 F F)&&(Y [(8,9),(6,12),(12,29),(12,15),(9,26),(8,24),(6,17),(0,5),(0,3)] 620908581 54093 F F&&Y [(24,27),(5,11),(3,6),(2,8),(1,7),(0,9),(12,15),(11,35),(9,33),(8,32),(7,31),(6,30),(5,23),(3,21),(2,20),(1,19),(0,18)] 51266908160 788724719 F F))&&((Y [(23,29),(21,28),(20,26),(18,24),(15,16),(9,10)] 889412928 11983680 F F&&Y [(3,6),(2,8),(0,9),(12,15),(9,33),(8,32),(6,30),(3,21),(2,20),(0,18)] 13962104832 54093 F F)&&(Y [(3,33),(2,32),(0,30)] 13958697792 54093 F F&&Y [(2,8),(8,4),(4,10),(2,9),(10,32),(9,30),(8,20),(4,18),(3,14),(2,12)] 5370040320 1820 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4:(((Y [(8,10),(2,4),(10,33),(8,3),(4,32),(3,15),(2,14)] 12884951808 1820 F F&&Y [(28,26),(28,21),(27,15),(26,33),(21,9),(21,24),(10,4),(15,3),(3,2),(9,0),(10,18),(9,12),(0,30),(4,20),(3,14),(2,32),(0,8)] 486541149 13962105664 (B 3583) (B 3963))&&(Y [(12,15),(15,17),(12,16),(6,9),(9,11),(6,10),(0,3),(3,5),(0,4)] 216372 54093 F F&&Y [(10,4),(22,33),(4,2),(10,30),(2,32),(10,9),(9,0),(6,8),(4,21),(2,18),(0,20)] 5506389 13962052416 (B 3071) (B 3583)))&&((Y [(8,9),(6,12),(12,22),(12,15),(9,20),(8,18),(6,16),(0,4),(0,3)] 5591061 54093 F F&&Y [(23,22),(23,21),(22,33),(21,17),(18,16),(17,12),(18,15),(17,19),(16,31),(15,11),(12,10),(12,6),(12,13),(11,20),(10,32),(6,14)] 13048896 15036112896 (B 3071) (B 4063))&&(Y [(21,22),(15,16),(9,10)] 5592384 3461952 (B 3071) (B 3583)&&Y [(15,16),(9,10),(3,4)] 87381 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((Y [(23,29),(22,28),(20,26),(18,24)] 889412981 14114165 (B 3071) (B 3071)&&Y [(11,29),(6,28),(8,26),(10,24),(12,16),(11,23),(10,18),(8,20),(6,22),(0,4)] 889412981 14114165 (B 4031) (B 3071))&&(Y [(16,7),(7,25),(8,28),(7,14),(4,6),(2,24),(1,12)] 352408917 385877463 F F&&Y [(7,27),(10,2),(7,1),(8,0),(7,9),(6,4),(4,26),(1,25),(2,24),(1,3),(0,28)] 486541149 385877463 F F))&&((Y [(15,9),(21,28),(9,27),(15,24),(15,10),(9,4),(9,3),(10,18),(9,12),(4,20),(3,14),(0,8)] 419432025 3461952 F F&&((B 3583)).all (fun a=>a==258048||((B 3579)).contains a))&&(((B 3583)).all (fun a=>a==34905131040||((B 1535)).contains a)&&(F).all (fun a=>a==1090785345||((B 4031)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:((((F).all (fun a=>a==17452565520||((B 3071)).contains a)&&(F).all (fun a=>a==8726282760||((B 3583)).contains a))&&(Y [(5,35),(4,34),(3,33),(2,32),(0,30)] 66521915200 1023663997 F F&&Y [(28,0),(26,5),(5,3),(5,6),(5,11),(5,9),(3,7),(11,22),(1,24),(9,20),(0,29),(7,27),(6,25),(5,19),(3,18),(1,10),(0,8)] 391906752 721423083 F F))&&((Y [(28,5),(26,0),(0,3),(3,1),(6,9),(6,7),(11,22),(9,20),(7,19),(6,18),(5,4),(4,29),(3,2),(2,24),(1,27),(0,25)] 391905303 721423083 F F&&Y [(4,3),(3,2),(2,22),(2,8),(4,21),(3,18),(2,6)] 6555200 1820 F F)&&(Y [(4,10),(22,21),(21,28),(4,3),(10,9),(10,18),(9,26),(4,20),(3,24),(0,8)] 357827925 7604061 F F&&Y [(0,28),(0,1),(3,6),(3,9),(1,7),(0,24),(9,22),(7,27),(6,25),(3,19),(1,18),(0,10)] 323749056 184550091 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((Y [(26,0),(0,3),(3,1),(6,9),(6,7),(9,20),(7,19),(6,18),(3,2),(2,24),(1,27),(0,25)] 119275527 184550091 F F&&Y [(6,9),(12,15),(9,21),(8,20),(7,19),(6,18),(0,3)] 3993615 62415 F F)&&(Y [(21,22),(15,16),(9,10),(3,4)] 6125015 3994575 F F&&Y [(0,28),(0,3),(0,1),(1,6),(3,7),(1,12),(12,22),(12,15),(12,13),(0,24),(9,19),(7,27),(6,25),(3,18),(1,16),(0,10)] 323826880 184595147 F F))&&((Y [(21,22),(15,16),(9,10)] 5592384 3461952 F F&&Y [(20,21),(21,26),(20,25),(18,24),(13,15),(7,9)] 117469632 3461952 F F)&&(Y [(8,7),(7,28),(14,25),(2,9),(9,24),(8,16),(7,15),(2,3),(2,6),(3,10),(2,4),(1,12)] 318846163 62415 F F&&Y [(4,34),(2,32),(1,31),(0,30)] 25088062912 392000983 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((Y [(5,35),(4,34),(3,33),(1,31),(0,30)] 64340627136 989859579 F F&&Y [(5,35),(3,33),(2,32),(1,31),(0,30)] 51254590400 788724719 F F)&&(((B 1023)).all (fun a=>((B 2047)).contains a)&&((B 2047)).all (fun a=>a==16515072||((B 2039)).contains a)))&&((((B 2047)).all (fun a=>a==2181570690||((B 1919)).contains a)&&((B 2047)).all (fun a=>a==1090785345||((B 1983)).contains a))&&(((B 2047)).all (fun a=>a==4363141380||((B 1791)).contains a)&&((B 2047)).all (fun a=>a==8726282760||((B 1535)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((((B 2047)).all (fun a=>a==4032||((B 2045)).contains a)&&((B 2047)).all (fun a=>a==1056964608||((B 2031)).contains a))&&(((B 2047)).all (fun a=>a==258048||((B 2043)).contains a)&&((B 2047)).all (fun a=>a==17452565520||((B 1023)).contains a)))&&((((B 2047)).all (fun a=>a==67645734912||((B 2015)).contains a)&&Y [(28,14),(28,21),(16,12),(14,20),(12,18),(21,10),(20,4),(18,2),(16,27),(14,26),(12,24),(10,9),(9,0),(4,33),(2,32),(0,30)] 352408917 14180156224 (B 4062) (B 4063))&&(Y [(15,3),(14,2),(12,0),(15,27),(14,26),(12,24),(3,33),(2,32),(0,30)] 3461965 14180156224 (B 4062) (B 4063)&&Y [(6,28),(6,24),(9,27),(8,26),(6,10),(0,4)] 469763868 218104653 (B 3806) (B 3806))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((Y [(10,16),(9,15),(8,14)] 477216796 477103900 (B 3806) (B 3806)&&Y [(21,6),(20,8),(18,9),(9,24),(8,26),(6,27),(9,15),(8,14),(6,12),(0,3)] 3461133 218104653 (B 3806) (B 3806))&&(Y [(24,27),(9,6),(12,15),(9,18),(8,20),(6,21),(0,3)] 218157901 221564941 (B 3806) (B 3806)&&Y [(4,34),(3,33),(2,32),(0,30)] 494260253 31632773120 (B 4062) (B 2015)))&&((Y [(28,22),(22,21),(22,18),(18,10),(28,33),(18,9),(21,4),(18,27),(22,30),(21,6),(18,24),(10,31),(9,7),(7,0),(6,25),(4,35),(3,11),(0,29)] 425985625 46892321472 (B 3998) (B 2031)&&Y [(21,8),(20,6),(18,10),(10,9),(9,2),(8,0),(6,4),(4,3),(3,26),(2,24),(0,28)] 3408717 352322901 (B 3998) (B 3055))&&(Y [(22,16),(16,12),(14,10),(12,4),(22,21),(21,2),(16,27),(14,26),(12,24),(10,9),(9,0),(4,33),(2,32),(0,30)] 5592405 14180156224 (B 4062) (B 4063)&&Y [(6,28),(7,0),(7,3),(3,1),(1,12),(12,22),(12,13),(0,24),(9,27),(7,21),(6,25),(3,18),(1,16),(0,10)] 426088000 184595147 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((Y [(28,3),(3,22),(9,27),(22,0),(3,6),(9,24),(3,21),(9,7),(7,18),(6,25),(1,10),(1,5),(3,11),(1,4),(0,29)] 425985625 721423083 F F&&Y [(30,25),(27,32),(26,33),(25,24),(24,31),(20,21),(18,19)] 14180155392 15270936576 (B 3839) (B 3583))&&(Y [(25,27),(27,30),(30,26),(27,31),(26,33),(25,24),(24,32),(9,8),(9,6),(9,19),(8,21),(6,20)] 14176748352 15270936576 (B 3839) (B 3583)&&Y [(8,30),(6,33),(9,32),(9,18),(8,21),(6,20)] 13962052416 13962052416 (B 3839) (B 3583)))&&((Y [(10,4),(28,21),(21,33),(21,3),(4,2),(10,0),(10,18),(9,24),(0,30),(4,20),(3,26),(2,32),(0,8)] 486541149 14180156224 (B 4094) (B 3839)&&Y [(4,34),(3,33),(2,32)] 477216796 30541987840 (B 4062) (B 2015))&&(Y [(15,12),(14,9),(14,6),(12,3),(6,2),(12,0),(15,31),(14,25),(12,19),(9,32),(8,26),(6,20),(3,33),(2,27),(0,21)] 54093 15270936576 (B 4094) (B 3583)&&((B 3806)).all (fun a=>((B 4062)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((((B 3806)).all (fun a=>((B 4062)).contains a)&&((B 3806)).all (fun a=>((B 4062)).contains a))&&(((B 3998)).all (fun a=>((B 4062)).contains a)&&((B 3998)).all (fun a=>((B 4062)).contains a)))&&((((B 4062)).all (fun a=>((B 4094)).contains a)&&((B 4062)).all (fun a=>((B 4094)).contains a))&&(((B 4062)).all (fun a=>a==1090785345||((B 3998)).contains a)&&((B 4062)).all (fun a=>a==4363141380||((B 3806)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((Y [(22,28),(20,26),(18,24)] 5506389 352322901 (B 3063) (B 3055)&&Y [(7,8),(1,2),(9,32),(8,31),(7,30),(3,14),(2,13),(1,12)] 7516221440 910 F F)&&(Y [(28,27),(28,25),(28,8),(27,32),(25,14),(14,10),(10,9),(10,7),(9,31),(8,3),(7,13),(4,1),(4,6),(3,30),(1,12)] 436209306 7516221888 (B 2943) (B 4089)&&Y [(10,27),(4,26),(3,8)] 201327372 1820 F F))&&((Y [(4,3),(4,2),(3,28),(2,25),(3,9),(2,8),(4,24),(3,7),(2,6)] 318768320 1820 F F&&Y [(19,27),(22,28),(19,25),(19,21),(18,24),(7,9)] 425985600 323749056 (B 3069) (B 3069))&&(Y [(4,1),(1,28),(7,9),(1,8),(4,27),(3,25),(2,24),(1,6)] 452986560 1950 F F&&Y [(4,3),(3,1),(1,22),(1,8),(4,21),(3,19),(2,18),(1,6)] 7079616 1950 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l9:(((Y [(3,33),(1,31),(0,30)] 11995710144 184550091 F F&&Y [(24,27),(3,6),(1,7),(0,9),(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] 11998593024 184550091 F F)&&(Y [(4,2),(10,31),(2,30),(8,25),(2,9),(2,3),(4,24),(3,7),(2,6)] 3271557312 1820 F F&&Y [(22,10),(28,33),(9,27),(22,30),(21,6),(9,18),(18,24),(10,31),(9,7),(7,19),(6,25)] 460064448 11998593728 (B 3071) (B 4063)))&&((Y [(28,6),(6,11),(6,26),(11,0),(7,3),(3,1),(11,22),(1,24),(9,27),(0,29),(7,21),(6,25),(5,20),(3,18),(1,10),(0,8)] 494143296 721423083 F F&&Y [(12,15),(6,9),(15,27),(14,26),(12,24),(9,21),(8,20),(6,18),(0,3)] 221511693 54093 F F)&&(Y [(6,9),(6,8),(9,28),(8,27),(6,26),(6,12),(9,15),(8,14),(6,10),(0,4)] 469763868 54093 F F&&((B 3070)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((((B 3071)).all (fun a=>a==4032||((B 3069)).contains a)&&((B 3071)).all (fun a=>a==4363141380||((B 2815)).contains a))&&(((B 3071)).all (fun a=>a==2181570690||((B 2943)).contains a)&&((B 3071)).all (fun a=>a==1090785345||((B 3007)).contains a)))&&((((B 3071)).all (fun a=>a==8726282760||((B 2559)).contains a)&&((B 3071)).all (fun a=>a==63||((B 3070)).contains a))&&(((B 3071)).all (fun a=>a==16515072||((B 3063)).contains a)&&((B 3071)).all (fun a=>a==1056964608||((B 3055)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m0:(((Y [(4,34),(3,33),(2,32),(1,31),(0,30)] 33814218688 528222175 (B 3071) (B 3071)&&Y [(21,22),(15,16),(9,10)] 5059776 2929344 (B 3071) (B 3583))&&(Y [(14,8),(8,2),(8,13),(2,28),(14,25),(13,7),(2,15),(7,24),(8,16),(7,9),(1,3),(3,12),(2,10),(1,6)] 318846144 58254 F F&&((B 3067)).all (fun a=>((B 3071)).contains a)))&&((Y [(24,22),(22,19),(28,35),(19,18),(18,33),(24,31),(22,11),(19,9),(18,7),(16,17),(12,15),(12,13),(11,4),(9,1),(7,0),(4,29),(1,27),(0,25)] 323825683 45801974400 (B 3067) (B 2043)&&Y [(8,10),(2,4),(10,33),(8,3),(4,32),(3,27),(2,26)] 13086229248 1820 F F)&&(Y [(9,15),(8,14),(7,13)] 15267323904 15267267456 (B 3583) (B 3583)&&Y [(9,8),(9,6),(8,18),(18,27),(6,12),(12,26),(9,25),(8,19),(6,13)] 238608384 3461952 (B 3583) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m1:(((((B 3579)).all (fun a=>((B 3583)).contains a)&&((B 3579)).all (fun a=>((B 3583)).contains a))&&(Y [(4,2),(2,0),(0,33),(4,32),(2,30),(0,28),(4,26),(2,24),(0,21),(0,10),(4,20),(2,18),(0,9)] 13962052416 352322901 (B 3575) (B 3055)&&Y [(9,27),(8,25),(7,24),(3,21),(2,19),(1,18)] 187432960 910 F F))&&((Y [(15,27),(14,26),(12,24)] 221512512 3461952 (B 3583) (B 3583)&&Y [(0,3),(0,12),(2,14),(3,15),(3,6),(2,8),(0,9),(15,33),(14,32),(12,30),(9,27),(8,26),(6,24),(3,21),(2,20),(0,18)] 14180155392 54093 F F)&&(Y [(9,8),(8,6),(6,18),(18,27),(9,26),(8,25),(6,19),(9,15),(8,14),(6,12),(6,7)] 238551936 3461952 (B 3583) (B 3583)&&((B 3551)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((((B 3583)).all (fun a=>a==67645734912||((B 3551)).contains a)&&((B 3583)).all (fun a=>a==4032||((B 3581)).contains a))&&(((B 3583)).all (fun a=>a==16515072||((B 3575)).contains a)&&Y [(26,27),(27,30),(30,25),(27,18),(26,15),(25,14),(20,21),(18,12),(18,19),(15,32),(14,33),(12,31)] 13962104832 15270936576 (B 3839) (B 3583)))&&((Y [(25,27),(27,30),(30,26),(27,15),(26,14),(25,12),(9,8),(9,6),(15,31),(14,33),(12,32),(9,19),(8,21),(6,20)] 13958697792 15270936576 (B 3839) (B 3583)&&((B 3835)).all (fun a=>((B 3839)).contains a))&&(((B 3835)).all (fun a=>((B 3839)).contains a)&&Y [(30,33),(24,27),(12,15)] 7633661952 15267323904 (B 3963) (B 3963))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((Y [(18,21),(21,19),(21,6),(19,9),(18,7),(12,15),(12,13),(9,27),(7,25),(6,24)] 187478016 2929344 (B 3967) (B 3583)&&Y [(19,21),(21,27),(19,25),(18,24),(13,15),(7,9)] 184595136 2929344 (B 3967) (B 3583))&&(((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3963)).all (fun a=>((B 3967)).contains a)))&&((Y [(30,33),(6,12),(12,21),(8,20),(7,19),(6,15)] 15036112896 7516221888 (B 3963) (B 3963)&&Y [(3,14),(3,13),(2,15),(15,32),(14,8),(13,7),(1,9),(9,31),(8,30),(7,20),(3,19),(2,18),(1,12)] 7518056448 58254 F F)&&(Y [(30,33),(9,6),(12,15),(9,18),(8,20),(7,19),(6,21)] 16106189760 16110120960 (B 3963) (B 3963)&&Y [(30,26),(27,31),(26,24),(25,33),(24,32),(7,9),(6,8)] 11995710144 15267267456 (B 3967) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((Y [(26,30),(26,27),(30,25),(27,32),(26,24),(25,33),(24,31),(8,9),(9,21),(8,19),(7,18)] 11998593024 15267267456 (B 3967) (B 3583)&&Y [(4,2),(2,7),(2,1),(10,31),(7,30),(8,25),(7,9),(1,3),(4,24),(3,19),(2,18),(1,6)] 3272343744 1950 F F)&&(Y [(4,10),(4,2),(2,8),(2,3),(10,33),(9,1),(8,31),(4,27),(3,25),(2,21),(1,19)] 10907812480 1950 F F&&Y [(30,33),(24,27),(12,6),(12,15),(8,20),(7,19),(6,21)] 7633662400 15270993920 (B 4027) (B 3579)))&&((Y [(30,33),(24,27),(9,18),(8,20),(7,19),(6,21)] 16361718720 16361718720 (B 4031) (B 3583)&&Y [(30,32),(30,26),(26,9),(26,24),(8,33),(24,27),(9,7),(8,6),(7,31),(6,25)] 11995710144 15267267456 (B 4079) (B 3583))&&(Y [(30,32),(30,8),(26,24),(24,33),(24,9),(9,25),(8,31),(9,21),(8,19),(7,18)] 11998593024 15267267456 (B 4079) (B 3583)&&Y [(6,12),(18,9),(18,15),(15,19),(12,7),(12,13),(9,27),(7,25),(6,24)] 187478016 2929344 (B 4087) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((Y [(26,24),(26,27),(27,25),(27,2),(26,0),(25,3),(24,1),(3,8),(2,6),(1,9),(0,7),(9,33),(8,32),(7,31),(6,30),(3,21),(2,20),(1,19),(0,18)] 16361717760 251659215 F F&&Y [(30,13),(30,14),(15,18),(13,33),(14,31),(18,32),(15,8),(14,7),(13,6),(8,21),(7,19),(6,20)] 7518028224 15036112896 (B 4087) (B 4063))&&(Y [(30,20),(21,33),(20,18),(19,31),(18,32),(7,6),(9,15),(7,13),(6,14)] 11814044352 15036112896 (B 4087) (B 4063)&&Y [(30,6),(6,33),(6,21),(18,9),(9,32),(6,20),(6,8)] 13962052416 13962052416 (B 4087) (B 3583)))&&((Y [(14,12),(12,15),(2,0),(2,3),(3,8),(2,6),(0,9),(15,33),(14,32),(12,31),(9,27),(8,26),(6,25),(3,21),(2,20),(0,19)] 15270936576 54093 F F&&Y [(27,1),(26,0),(25,3),(24,2),(7,9),(6,8),(3,33),(2,32),(1,31),(0,30)] 16357786560 251659215 F F)&&(Y [(20,30),(30,19),(30,21),(21,14),(20,18),(19,13),(18,15),(15,9),(14,7),(13,6),(9,32),(7,31),(6,33)] 11814044352 15036112896 (B 4093) (B 4063)&&Y [(12,6),(6,27),(12,25),(18,24),(13,7),(12,19),(7,15),(7,9),(6,21)] 184595136 2929344 (B 4093) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((Y [(12,15),(12,14),(15,32),(14,31),(12,30),(0,26),(0,9),(6,8),(3,25),(2,24),(0,7)] 7633633728 54093 F F&&Y [(20,30),(8,33),(6,21)] 13962052416 13962052416 (B 4093) (B 3583))&&(Y [(3,15),(2,14),(0,12),(15,33),(14,32),(12,30),(3,27),(2,26),(0,24)] 14176748352 54093 F F&&Y [(20,21),(15,9),(14,8),(13,7),(9,32),(8,33),(7,31)] 15036056448 15036112896 (B 4093) (B 4063)))&&((Y [] 13962105664 13962105664 (B 4091) (B 3963)&&Y [(3,33),(2,32),(1,31),(0,30)] 16357848000 251720655 F F)&&(Y [(24,27),(3,6),(2,8),(1,7),(0,9),(12,15),(9,33),(8,32),(7,31),(6,30),(3,21),(2,20),(1,19),(0,18)] 16361779200 251720655 F F&&Y [(30,14),(15,12),(15,8),(15,6),(14,33),(13,31),(12,32),(8,21),(7,19),(6,20)] 7516221888 15036112896 (B 4091) (B 4063))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((Y [(25,24),(25,27),(27,1),(1,0),(25,3),(24,33),(3,7),(1,6),(0,9),(9,32),(7,31),(6,26),(3,15),(1,14),(0,13)] 15267323904 184550091 F F&&Y [(24,27),(3,6),(1,7),(0,9),(12,15),(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] 11998638080 184595147 F F)&&(Y [(20,21),(15,32),(14,33),(13,31)] 15036112896 15036112896 (B 4091) (B 4063)&&Y [(24,27),(27,32),(25,0),(25,3),(24,1),(3,6),(1,9),(0,7),(9,31),(7,30),(6,26),(3,14),(1,13),(0,12)] 7633661952 184550091 F F))&&((Y [(3,33),(1,31),(0,30)] 11995755200 184595147 F F&&Y [(3,6),(2,8),(1,7),(0,9),(12,15),(9,33),(8,32),(7,31),(6,30),(3,21),(2,20),(1,19),(0,18)] 16110120960 62415 F F)&&(((B 3583)).all (fun a=>a==258048||((B 3579)).contains a)&&((B 3839)).all (fun a=>a==258048||((B 3835)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((((B 3963)).all (fun a=>a==16515072||((B 3955)).contains a)&&((B 3967)).all (fun a=>a==258048||((B 3963)).contains a))&&(((B 4031)).all (fun a=>a==258048||((B 4027)).contains a)&&((B 4083)).all (fun a=>((B 4087)).contains a)))&&((((B 4087)).all (fun a=>a==258048||((B 4083)).contains a)&&((B 4093)).all (fun a=>a==258048||((B 4089)).contains a))&&((F).all (fun a=>a==258048||((B 4091)).contains a)&&(F).all (fun a=>a==4032||((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:((((F).all (fun a=>a==16515072||((B 4087)).contains a)&&(F).all (fun a=>a==1056964608||((B 4079)).contains a))&&((F).all (fun a=>a==67645734912||((B 4063)).contains a)&&(F).all (fun a=>a==1090785345||((B 4031)).contains a)))&&(((F).all (fun a=>a==2181570690||((B 3967)).contains a)&&(F).all (fun a=>a==4363141380||((B 3839)).contains a))&&((F).all (fun a=>a==8726282760||((B 3583)).contains a)&&Y [(27,30),(30,21),(27,15),(14,12),(21,9),(12,8),(12,6),(15,31),(14,25),(12,19),(9,32),(8,26),(6,20)] 13958697792 15270936576 (B 4063) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:(((Y [(30,33),(12,6),(12,15),(8,20),(7,19),(6,21)] 7516221888 15036112896 (B 4063) (B 4063)&&Y [(3,8),(3,2),(2,7),(9,31),(8,30),(7,25),(3,24),(2,13),(1,12)] 3271569408 910 F F)&&(Y [(25,31),(31,13),(25,32),(13,14),(25,9),(9,8),(13,27),(14,33),(13,15),(9,24),(8,30),(7,12)] 15032443776 11995754496 (B 4063) (B 3967)&&Y [(30,33),(6,9),(12,15),(9,21),(8,20),(7,19),(6,18)] 16110120960 16106189760 (B 4063) (B 4063)))&&((Y [(30,33),(27,24),(9,8),(24,32),(9,25),(8,7),(7,31),(9,20),(8,19),(7,18)] 7635468288 15267267456 (B 4063) (B 3583)&&Y [(30,33),(27,24),(9,8),(24,32),(9,25),(8,7),(7,31),(9,14),(8,13),(7,12)] 7633661952 15267267456 (B 4063) (B 3583))&&(Y [(27,32),(9,31),(8,25),(9,15),(8,14),(7,13)] 15267323904 15267267456 (B 4063) (B 3583)&&((B 2015)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m2:(((((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&Y [(3,33),(2,32),(1,31),(0,30)] 255651855 16361779200 (B 4062) (B 2015)))&&((Y [(3,33),(2,32),(1,31),(0,30)] 62415 16106189760 (B 4094) (B 4063)&&Y [(21,6),(20,8),(19,7),(18,9),(12,15),(9,3),(8,2),(7,1),(6,0),(3,30),(2,32),(1,31),(0,33)] 3993615 16106189760 (B 4094) (B 4063))&&(Y [(18,8),(8,7),(8,14),(7,13),(18,15),(15,2),(14,1),(13,0),(8,20),(7,19),(6,21),(2,32),(1,31),(0,33)] 1835463 15036112896 (B 4094) (B 4063)&&Y [(9,3),(8,2),(7,1),(9,15),(8,14),(7,13),(3,33),(2,32),(1,31)] 3670926 15036112896 (B 4094) (B 4063))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:(((Y [(8,2),(7,1),(12,0),(12,15),(8,20),(7,19),(6,21),(2,32),(1,31),(0,33)] 29127 15036112896 (B 4094) (B 4063)&&Y [(3,33),(2,32),(1,31)] 3727374 15036112896 (B 4094) (B 4063))&&(((B 4062)).all (fun a=>((B 4094)).contains a)&&((B 4062)).all (fun a=>((B 4094)).contains a)))&&((((B 4062)).all (fun a=>((B 4094)).contains a)&&((B 4062)).all (fun a=>((B 4094)).contains a))&&(((B 4062)).all (fun a=>((B 4094)).contains a)&&((B 4062)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:(((Y [(30,34),(30,33),(8,7),(7,9),(6,12),(12,22),(12,15),(9,20),(8,19),(7,18),(6,16)] 24702185472 16106189760 (B 2015) (B 4063)&&((B 2031)).all (fun a=>((B 4079)).contains a))&&(Y [(32,27),(28,34),(27,26),(26,33),(25,30),(24,31),(20,21),(18,19)] 25087967232 29451091968 (B 2015) (B 2031)&&Y [(32,31),(31,13),(13,20),(25,19),(13,18),(20,33),(19,15),(18,27),(15,14),(14,30),(13,12),(12,24)] 7518056448 11995754496 (B 4063) (B 3967)))&&((((B 2015)).all (fun a=>((B 4063)).contains a)&&Y [(34,35),(30,33),(28,29),(24,27),(17,15),(15,11),(17,16),(16,8),(15,12),(12,7),(11,22),(9,18),(8,20),(7,19)] 50164067200 25088061440 (B 4062) (B 2015))&&(Y [(21,22),(15,16),(9,10),(3,4)] 6125015 3994575 (B 4062) (B 4062)&&Y [(24,20),(20,19),(20,18),(20,8),(24,32),(20,25),(19,7),(18,31),(8,2),(8,1),(7,0),(2,27),(1,9),(0,33)] 119275527 15267267456 (B 4094) (B 3583))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9:(((Y [(2,32),(1,31),(8,25),(3,33),(2,27),(1,9)] 234881934 15267267456 (B 4094) (B 3583)&&((B 2015)).all (fun a=>((B 2047)).contains a))&&(((B 2043)).all (fun a=>((B 2047)).contains a)&&((B 3038)).all (fun a=>((B 4062)).contains a)))&&((((B 3039)).all (fun a=>((B 3071)).contains a)&&((B 3055)).all (fun a=>((B 3071)).contains a))&&(((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3069)).all (fun a=>((B 3071)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3:(((((B 3550)).all (fun a=>((B 4062)).contains a)&&((B 3582)).all (fun a=>((B 4094)).contains a))&&(((B 3806)).all (fun a=>((B 4062)).contains a)&&((B 3807)).all (fun a=>((B 3839)).contains a)))&&((((B 3823)).all (fun a=>((B 3839)).contains a)&&((B 3831)).all (fun a=>((B 3839)).contains a))&&(((B 3837)).all (fun a=>((B 3839)).contains a)&&((B 3838)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r4:(((((B 3934)).all (fun a=>((B 3967)).contains a)&&((B 3934)).all (fun a=>((B 4062)).contains a))&&(((B 3934)).all (fun a=>((B 4062)).contains a)&&((B 3934)).all (fun a=>((B 4062)).contains a)))&&((((B 3934)).all (fun a=>((B 4062)).contains a)&&((B 3935)).all (fun a=>((B 3967)).contains a))&&(((B 3951)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r5:(((((B 3965)).all (fun a=>((B 3967)).contains a)&&((B 3966)).all (fun a=>((B 4094)).contains a))&&(((B 3966)).all (fun a=>((B 3967)).contains a)&&((B 3966)).all (fun a=>((B 4094)).contains a)))&&((((B 3966)).all (fun a=>((B 4094)).contains a)&&((B 3998)).all (fun a=>((B 4062)).contains a))&&(((B 3999)).all (fun a=>((B 4063)).contains a)&&((B 4015)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:((B 4030)).all (fun a=>((B 4094)).contains a)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5V:c7.all (q5S 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5W:t9.all (q5T 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5X:q5Y.all (q5U 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3Z:q4x.all (q3r 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q40:q4y.all (q3s 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q41:q4z.all (q3t 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q42:q4A.all (q3u 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q43:q4B.all (q3v 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q44:q4C.all (q3w 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q45:q4D.all (q3x 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qE:Fz=z8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3Y:z8.all (fun s=>!g8 151425540 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:(g4.take 1).all (fun s=>!g8 151425540 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kd:(k4.take 8).all (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ke:((k4.drop 8).take 8).all (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kf:((k4.drop 16).take 8).all (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:((k4.drop 24).take 8).all (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:((k4.drop 32).take 8).all (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ki:(k4.drop 40).all (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws)=true:=by decide +kernel
lemma fV:(g4.take 1).all (g7 10)=true:=w1 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 7 (g4.take 1) Ly (w4 k4 (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws) 8 Kd (f7 k4 (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws) 8 8 Ke (f7 k4 (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws) 16 8 Kf (f7 k4 (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws) 24 8 Kg (f7 k4 (fun s=>!N 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 9 s.ls s.pz s.ws) 32 8 Kh Ki)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fW:((g4.drop 1).take 1).all (g7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fX:((g4.drop 2).take 1).all (g7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fY:((g4.drop 3).take 1).all (g7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:((g4.drop 4).take 2).all (g7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:((g4.drop 6).take 6).all (g7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:(g4.drop 12).all (g7 10)=true:=by decide +kernel
lemma vN:g4.all (g7 10)=true:=w4 g4 (g7 10) 1 fV (f7 g4 (g7 10) 1 1 fW (f7 g4 (g7 10) 2 1 fX (f7 g4 (g7 10) 3 1 fY (f7 g4 (g7 10) 4 2 fZ (f7 g4 (g7 10) 6 6 gA gB)))))
lemma vO:z8.all (g7 11)=true:=w1 766958445 151425540 615532905 0xffffffffffffffffffffffff 34905131040 8 z8 q3Y vN
lemma q46:Fz.all (g7 11)=true:=B3 qE vO
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q47:q4E.all (q3y 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q48:q4F.all (q3z 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q49:q4G.all (q3A 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4a:q4H.all (q3B 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4b:q4I.all (q3C 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4c:q4J.all (q3D 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4d:q4K.all (q3E 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4e:q4L.all (q3F 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4f:q4M.all (q3G 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4g:q4N.all (q3H 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4h:q4O.all (q3I 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4i:q4P.all (q3J 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4j:q4Q.all (q3K 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4k:q4R.all (q3L 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4l:q4S.all (q3M 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4m:q4T.all (q3N 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4n:q4U.all (q3O 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4o:q4V.all (q3P 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4p:q4W.all (q3Q 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4q:q4X.all (q3R 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4r:q4Y.all (q3S 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4s:q4Z.all (q3T 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4t:q50.all (q3U 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4u:q51.all (q3V 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4v:q52.all (q3W 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4w:q53.all (q3X 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sW:vQ.all (qF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:Vi.all (Rm 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tn:Vj.all (Rn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma To:Vk.all (Ro 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tp:Vl.all (Rp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:Vm.all (Rq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tr:Vn.all (Rr 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ts:Vo.all (Rs 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:Vp.all (Rt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:Vq.all (Ru 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sX:vR.all (qG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sY:vS.all (qH 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sZ:vT.all (qI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tA:vU.all (qJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tB:vV.all (qK 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tC:vW.all (qL 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tD:vX.all (qM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tE:vY.all (qN 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tF:vZ.all (qO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tG:wB.all (qP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tH:wC.all (qQ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tI:wD.all (qR 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tJ:wE.all (qS 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tK:wF.all (qT 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tL:wG.all (qU 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tM:wH.all (qV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tN:wI.all (qW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tO:wJ.all (qX 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tP:wK.all (qY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tQ:wL.all (qZ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tv:Vr.all (Rv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tw:Vs.all (Rw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tx:Vt.all (Rx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ty:Vu.all (Ry 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tz:Vv.all (Rz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ua:Vw.all (Sa 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tR:wM.all (rA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tS:wN.all (rB 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tT:wO.all (rC 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tU:wP.all (rD 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tV:wQ.all (rE 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tW:wR.all (rF 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tX:wS.all (rG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tY:wT.all (rH 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ub:Vx.all (Sb 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uc:Vy.all (Sc 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:Vz.all (Sd 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ue:Wa.all (Se 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uf:Wb.all (Sf 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ug:Wc.all (Sg 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uh:Wd.all (Sh 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:We.all (Si 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uj:Wf.all (Sj 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:Wg.all (Sk 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ks:O8=y6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:y6.all (fun s=>!g8 6594475648 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jn:(g3.take 2).all (g6 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jo:((g3.drop 2).take 5).all (g6 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jd:((g3.drop 7).take 1).all (fun s=>!g8 6594475648 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma In:(j8.take 8).all (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Io:((j8.drop 8).take 8).all (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ip:((j8.drop 16).take 8).all (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iq:((j8.drop 24).take 8).all (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ir:((j8.drop 32).take 8).all (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Is:(j8.drop 40).all (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Jp:((g3.drop 7).take 1).all (g6 11)=true:=w1 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 8 ((g3.drop 7).take 1) Jd (w4 j8 (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws) 8 In (f7 j8 (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws) 8 8 Io (f7 j8 (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws) 16 8 Ip (f7 j8 (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws) 24 8 Iq (f7 j8 (fun s=>!N 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 10 s.ls s.pz s.ws) 32 8 Ir Is)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jq:((g3.drop 8).take 11).all (g6 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jr:((g3.drop 19).take 2).all (g6 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Js:((g3.drop 21).take 1).all (g6 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jt:(g3.drop 22).all (g6 11)=true:=by decide +kernel
lemma Kw:g3.all (g6 11)=true:=w4 g3 (g6 11) 2 Jn (f7 g3 (g6 11) 2 5 Jo (f7 g3 (g6 11) 7 1 Jp (f7 g3 (g6 11) 8 11 Jq (f7 g3 (g6 11) 19 2 Jr (f7 g3 (g6 11) 21 1 Js Jt)))))
lemma Kz:y6.all (g6 12)=true:=w1 68719476672 6594475648 62125001024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 9 y6 Lz Kw
lemma Mj:O8.all (g6 12)=true:=B3 Ks Kz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tZ:wU.all (rI 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uA:wV.all (rJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uB:wW.all (rK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uC:wX.all (rL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uD:wY.all (rM 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uE:wZ.all (rN 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uF:xA.all (rO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:Wh.all (Sl 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:Wi.all (Sm 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:Wj.all (Sn 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uG:xB.all (rP 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uH:xC.all (rQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uI:xD.all (rR 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uJ:xE.all (rS 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uK:xF.all (rT 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uL:xG.all (rU 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uM:xH.all (rV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uN:xI.all (rW 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uO:xJ.all (rX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:Wk.all (So 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:Wl.all (Sp 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:Wm.all (Sq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:Wn.all (Sr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:Wo.all (Ss 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:Wp.all (Su 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:Wq.all (Sv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:Wr.all (Sw 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:Ws.all (Sx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uQ:xK.all (rY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uR:xL.all (rZ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uS:xM.all (sB 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uT:xN.all (sC 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uU:xO.all (sD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uV:xP.all (sE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uW:xQ.all (sF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:Wt.all (Sy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:Wu.all (Sz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:Wv.all (Ta 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:Ww.all (Tb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uX:xR.all (sG 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uY:xS.all (sH 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uZ:xT.all (sI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vA:xU.all (sJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vB:xV.all (sK 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vC:xW.all (sL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vD:xX.all (sM 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vE:xY.all (sN 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vF:xZ.all (sO 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:Wx.all (Tc 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:Wy.all (Td 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:Wz.all (Te 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:Xa.all (Tf 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:Xb.all (Tg 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:Xc.all (Th 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:Xd.all (Ti 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:Mv.all (Lq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:Mw.all (Lr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:Mx.all (Ls 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:My.all (Lt 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:Mz.all (Lu 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:Na.all (Lv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:Nb.all (Lw 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:Nc.all (Lx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:O9=y7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:y7.all (fun s=>!g8 6594278016 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ju:(B4.take 30).all (w6 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jv:(B4.drop 30).all (w6 9)=true:=by decide +kernel
lemma Kx:B4.all (w6 9)=true:=w4 B4 (w6 9) 30 Ju Jv
lemma La:y7.all (w6 10)=true:=w1 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 153514389792333863454752 7 y7 Ma Kx
lemma Ms:O9.all (w6 10)=true:=B3 Kt La
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ku:P0=y8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:y8.all (fun s=>!g8 6594278016 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jw:(B5.take 33).all (w7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jx:(B5.drop 33).all (w7 9)=true:=by decide +kernel
lemma Ky:B5.all (w7 9)=true:=w4 B5 (w7 9) 33 Jw Jx
lemma Lb:y8.all (w7 10)=true:=w1 16361780160 6594278016 9767502144 0x7ffffffffffffffffffffffff 585610922974906400 7 y8 Mb Ky
lemma Mt:P0.all (w7 10)=true:=B3 Ku Lb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vG:yA.all (sP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vH:yB.all (sQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vI:yC.all (sR 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vJ:yD.all (sS 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vK:yE.all (sT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vL:yF.all (sU 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vM:yG.all (sV 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:(let inpw:=Zp;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gD:(let inpw:=Zq;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gE:(let inpw:=Zr;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gF:(let inpw:=Zs;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gG:(let inpw:=Zt;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gH:(let inpw:=Zu;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gI:(let inpw:=Zv;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:(let inpw:=Zw;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gK:(let inpw:=Zx;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gL:(let inpw:=Zy;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM:(let inpw:=Zz;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:(let inpw:=aA;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gO:(let inpw:=aB;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gP:(let inpw:=aC;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gQ:(let inpw:=aD;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gR:(let inpw:=aE;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:(let inpw:=aF;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:(let inpw:=aG;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:(let inpw:=aH;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gV:(let inpw:=aI;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gW:(let inpw:=aJ;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gX:(let inpw:=aK;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gY:(let inpw:=aL;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gZ:(let inpw:=aM;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hB:(let inpw:=aN;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC:(let inpw:=aO;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hE:(let inpw:=aP;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hG:(let inpw:=aQ;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hH:(let inpw:=aR;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI:(let inpw:=aS;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hJ:(let inpw:=aT;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hO:(let inpw:=aU;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hQ:(let inpw:=aV;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 579746020 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 579746020 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hU:(let inpw:=aW;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hV:(let inpw:=aX;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hW:(let inpw:=aY;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX:(let inpw:=aZ;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hY:(let inpw:=bA;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hZ:(let inpw:=bB;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9857318 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9857318 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iA:(let inpw:=bC;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iB:(let inpw:=bD;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iC:(let inpw:=bE;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iD:(let inpw:=bF;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iE:(let inpw:=bG;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iF:(let inpw:=bH;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iG:(let inpw:=bI;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iH:(let inpw:=bJ;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iI:(let inpw:=bK;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iJ:(let inpw:=bL;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iK:(let inpw:=bM;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:(let inpw:=bN;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iM:(let inpw:=bO;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iN:(let inpw:=bP;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iO:(let inpw:=bQ;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iP:(let inpw:=bR;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iQ:(let inpw:=bS;if V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
lemma s0:J 1820 F 3:=a7 q5P Z q5V
lemma s1:J 10907811840 F 3:=a1 (M':=1820) (A':=F) [(4,10),(4,2),(4,8),(2,9),(10,33),(9,31),(8,27),(4,25),(3,21),(2,19)] (a3 (b2 m4)) s0
lemma e0:J 15270936576 (B 3583) 6:=a7 q5Q (G (a6 3583 (a5 s1)) Z) q5W
lemma q5Z:J 13962104832 (B 4063) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(21,30),(30,33),(27,18),(21,15),(21,20),(20,26),(15,12),(18,32),(15,19),(14,25),(12,31)] (a2 (b2 m4)) e0
lemma I4:J 14180155392 (B 4063) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(21,30),(30,33),(27,19),(21,25),(25,24),(24,31),(21,20),(20,26),(19,18),(18,32)] (a3 (b3 m4)) e0
lemma Gz:J 22900985856 (B 2015) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(21,34),(21,30),(30,33),(27,20),(27,28),(20,24),(24,32),(21,16),(20,14),(16,12),(16,19),(14,25),(12,31)] (a2 (b3 m4)) e0
lemma q60:J 22554169344 (B 2015) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(21,34),(21,30),(30,33),(27,22),(22,18),(21,16),(22,20),(21,14),(20,26),(16,12),(18,32),(16,19),(14,25),(12,31)] (a3 (b4 m4)) e0
lemma Ha:J 30534647808 (B 2015) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(21,34),(21,20),(27,32),(21,28),(21,16),(20,15),(16,14),(16,19),(15,31),(14,25)] (a2 (b4 m4)) e0
lemma I5:J 31632773120 (B 2015) 9:=a7 q5R (G (b6 (a3 (a9 m4)) q5Z) (G (b6 (a2 (a9 m4)) I4) (G Gz (G q60 (G Ha Z))))) q5X
lemma q61:J 755161965 (B 4062) 9:=a1 (M':=31632773120) (A':=(B 2015)) [(29,11),(29,9),(29,28),(28,8),(24,27),(11,6),(6,5),(8,3),(9,2),(17,16),(16,0),(12,15),(11,22),(9,18),(8,20),(6,21),(5,34),(3,30),(2,32),(0,33)] (a3 (b2 r7)) I5
lemma q54:J 766955565 (B 4062) 9:=a1 (M':=31632773120) (A':=(B 2015)) [(29,23),(23,17),(17,5),(29,28),(28,3),(23,22),(22,2),(17,16),(16,0),(5,34),(3,33),(2,32),(0,30)] (a2 (b2 r7)) I5
lemma q55:J 47244820480 F 3:=a1 (M':=1820) (A':=F) [(4,10),(3,9),(2,8),(10,35),(9,33),(8,32),(4,17),(3,15),(2,14)] (a3 (b3 r7)) s0
lemma Ga:J 47983017984 (B 2015) 6:=a7 q2T (G (a6 2015 (a5 q55)) Z) q3Z
lemma Gb:J 55834791168 (B 2015) 6:=a1 (M':=47983017984) (A':=(B 2015)) [(33,34),(16,11),(16,10),(16,15),(15,8),(11,29),(10,27),(8,26)] (a2 (b3 r7)) Ga
lemma q56:J 39738298368 (B 2015) 6:=a1 (M':=47983017984) (A':=(B 2015)) [(30,33),(20,18),(23,29),(20,26),(18,27),(12,15)] (a3 (b4 r7)) Ga
lemma q57:J 3408717 F 4:=a7 q2U Z q40
lemma q58:J 22900901184 F 4:=a1 (M':=3408717) (A':=F) [(20,18),(18,21),(8,9),(21,34),(20,32),(18,30),(8,2),(9,28),(8,0),(6,3),(3,26),(2,24),(0,10)] (a2 (b4 r7)) q57
lemma q59:J 57797512512 (B 2031) 6:=a7 q2V (G (a6 2031 (a5 q58)) Z) q41
lemma q5a:J 56922213696 (B 2015) 6:=a1 (M':=57797512512) (A':=(B 2031)) [(29,23),(28,22),(26,20),(24,18),(23,35),(22,34),(20,30),(18,32),(6,8)] (a3 (a9 r7)) q59
lemma Gc:J 56922430784 (B 2015) 9:=a7 q2W (G Gb (G q56 (G q5a Z))) q42
lemma Gd:J 11983725 (B 2046) 9:=a1 (M':=56922430784) (A':=(B 2015)) [(21,15),(15,9),(9,5),(21,3),(21,22),(15,2),(15,16),(9,0),(9,10),(5,35),(3,34),(2,32),(0,30)] (a2 (a9 r7)) Gc
lemma q5b:J 14176748352 (B 4063) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(27,30),(30,21),(27,31),(25,24),(24,19),(21,9),(19,8),(19,6),(9,32),(8,26),(6,20)] (a3 (b2 r9)) e0
lemma z9:J 13962052416 (B 3583) 5:=a7 q2X Z q43
lemma q5c:J 13962052416 (B 4063) 5:=a1 (M':=13962052416) (A':=(B 3583)) [(21,30),(9,32),(6,20)] (a2 (b2 r9)) z9
lemma n0:J 14180156224 (B 4063) 8:=a7 q2Y (G I4 (G q5b (G q5c Z))) q44
lemma Ge:J 221512525 (B 4062) 8:=a1 (M':=14180156224) (A':=(B 4063)) [(3,33),(2,32),(0,30)] (a3 (b3 r9)) n0
lemma Gf:J 55848422656 (B 2015) 7:=a7 q2Z (G Gb Z) q45
lemma q5d:J 620910949 (B 2046) 7:=a1 (M':=55848422656) (A':=(B 2015)) [(29,26),(29,24),(29,11),(26,8),(24,10),(11,12),(8,5),(12,2),(12,16),(11,23),(10,0),(8,20),(6,22),(5,35),(2,32),(0,34)] (a2 (b3 r9)) Gf
lemma q5e:J 749912108 (B 2046) 7:=a1 (M':=55848422656) (A':=(B 2015)) [(29,11),(27,10),(26,8),(21,22),(15,16),(11,5),(10,3),(8,2),(5,35),(3,34),(2,32)] (a3 (b4 r9)) Gf
lemma q5f:J 766958445 (B 2014) 11:=a7 q30 (G (b6 (a2 (b4 r9)) q61) (G (b6 (a3 (a9 r9)) q54) (G (b6 (a2 (a9 r9)) Gd) (G (b6 (a3 (b2 t0)) Ge) (G (b6 (a2 (b2 t0)) q5d) (G (b6 (a3 (b3 t0)) q5e) Z)))))) q46
lemma Gg:J 53261 F 3:=a1 (M':=1820) (A':=F) [(8,9),(10,15),(9,14),(8,12),(0,4),(0,3)] (a2 (b3 t0)) s0
lemma e8:J 54093 F 5:=a7 q31 (G Gg Z) q47
lemma x5:J 62415 F 6:=a7 q32 (G e8 Z) q48
lemma q5g:J 224694 F 6:=a1 (M':=62415) (A':=F) [(12,15),(15,17),(12,16),(6,9),(9,11),(6,10),(0,3),(3,5),(0,4)] (a3 (b4 t0)) x5
lemma n1:J 910 F 3:=a7 q33 Z q49
lemma Gh:J 2396736 F 3:=a1 (M':=910) (A':=F) [(2,7),(2,1),(8,21),(7,18),(1,3),(3,15),(2,12),(1,6)] (a2 (b4 t0)) n1
lemma i1:J 3461952 F 4:=a7 q34 (G Gh Z) q4a
lemma Gi:J 369100182 F 4:=a1 (M':=3461952) (A':=F) [(8,28),(20,26),(14,25),(14,10),(14,7),(10,9),(9,2),(8,21),(7,15),(4,1),(4,6),(2,18),(1,12)] (a3 (a9 t0)) i1
lemma A0:J 117440967 F 5:=a1 (M':=54093) (A':=F) [(0,3),(3,26),(0,25),(2,24),(7,9),(6,8),(3,1),(2,12),(1,15),(0,14)] (a2 (a9 t0)) e8
lemma q5h:J 654313959 F 5:=a7 q35 (G A0 Z) q4b
lemma q5i:J 872631604 F 5:=a1 (M':=654313959) (A':=F) [(11,29),(5,28),(17,7),(7,1),(5,25),(11,8),(1,2),(8,26),(7,16),(5,14),(5,6),(2,24),(1,10),(0,4)] (a3 (b2 t1)) q5h
lemma q5j:J 637689894 F 4:=a1 (M':=3461952) (A':=F) [(8,14),(14,29),(20,26),(8,25),(9,17),(14,21),(9,15),(9,13),(9,5),(8,2),(5,1),(5,6),(2,18),(1,12)] (a2 (b2 t1)) i1
lemma q5k:J 906194358 F 7:=a7 q36 (G q5g (G Gi (G q5i (G q5j Z)))) q4c
lemma H4:J 704645802 F 4:=a1 (M':=3461952) (A':=F) [(8,29),(9,27),(6,25),(9,11),(11,7),(7,5),(11,14),(9,15),(8,3),(7,12),(6,1),(5,20),(3,21),(1,18)] (a3 (b3 t1)) i1
lemma Gj:J 973082298 (B 2047) 6:=a7 q37 (G (a6 2047 (a5 H4)) Z) q4d
lemma Gk:J 184549387 F 3:=a1 (M':=1820) (A':=F) [(8,9),(10,27),(9,25),(8,24),(1,4),(1,0),(1,2),(0,3)] (a2 (b3 t1)) s0
lemma j6:J 184550091 F 5:=a7 q38 (G Gk Z) q4e
lemma j7:J 721423083 F 6:=a7 q39 (G j6 (G H4 Z)) q4f
lemma H5:J 771754926 F 6:=a1 (M':=721423083) (A':=F) [(0,26),(7,9),(6,8),(5,29),(3,25),(0,24),(1,27),(0,2)] (a3 (b4 t1)) j7
lemma D0:J 738377772 F 5:=a1 (M':=54093) (A':=F) [(6,12),(12,29),(9,27),(8,26),(6,17),(0,5)] (a2 (b4 t1)) e8
lemma D1:J 183084 F 5:=a1 (M':=54093) (A':=F) [(12,17),(6,11),(0,5)] (a3 (a9 t1)) e8
lemma q5l:J 1040445374 (B 2047) 9:=a7 q3a (G (a6 2047 (a5 q5k)) (G Gj (G (a6 2047 (a5 H5)) (G (a6 2047 (a5 D0)) (G (a6 2047 (a5 D1)) Z))))) q4g
lemma Gl:J 67612438400 (B 2047) 9:=a1 (M':=1040445374) (A':=(B 2047)) [(5,35),(4,34),(3,33),(2,32),(1,31)] (a2 (a9 t1)) q5l
lemma H6:J 15032442880 F 3:=a1 (M':=910) (A':=F) [(8,9),(2,3),(9,33),(8,32),(7,31),(3,15),(2,14),(1,13)] (a3 (b2 t4)) n1
lemma Gm:J 15036112896 (B 3579) 5:=a7 q3b (G (a6 3579 (a5 H6)) Z) q4h
lemma q5m:J 40802347392 (B 2043) 5:=a1 (M':=15036112896) (A':=(B 3579)) [(33,35),(17,11),(17,8),(17,15),(15,7),(11,21),(8,20),(7,19)] (a2 (b2 t4)) Gm
lemma q5n:J 40802344960 F 3:=a1 (M':=910) (A':=F) [(8,9),(2,3),(9,35),(8,32),(7,31),(3,17),(2,14),(1,13)] (a3 (b3 t4)) n1
lemma q5o:J 41439879168 (B 2043) 5:=a7 q3c (G (a6 2043 (a5 q5n)) Z) q4i
lemma q5p:J 41439881600 (B 2043) 7:=a7 q3d (G q5m (G q5o Z)) q4j
lemma q5q:J 41449840640 (B 2043) 7:=a1 (M':=41439881600) (A':=(B 2043)) [(11,23),(8,20),(7,19)] (a2 (b3 t4)) q5p
lemma Gn:J 10905191040 F 3:=a1 (M':=910) (A':=F) [(2,9),(9,3),(9,7),(8,33),(7,1),(3,31),(2,27),(1,25)] (a3 (b4 t4)) n1
lemma H7:J 45801974400 (B 2043) 7:=a7 q3e (G (a6 2043 (a5 Gn)) Z) q4k
lemma q5r:J 38177484800 (B 2043) 7:=a1 (M':=45801974400) (A':=(B 2043)) [(30,25),(29,35),(27,24),(25,33),(24,31),(11,9),(9,7),(7,23),(7,15),(7,13),(11,19),(9,18),(7,12)] (a2 (b4 t4)) H7
lemma q5s:J 40349356032 F 5:=a1 (M':=54093) (A':=F) [(3,8),(2,9),(0,12),(12,35),(12,15),(9,32),(8,30),(6,29),(3,26),(2,24),(0,17)] (a3 (a9 t4)) e8
lemma q5t:J 39738298368 F 5:=a1 (M':=54093) (A':=F) [(3,8),(2,9),(0,12),(12,35),(12,15),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] (a2 (a9 t4)) e8
lemma q5u:J 42540625920 (B 2043) 9:=a7 q3f (G q5q (G q5r (G (a6 2043 (a5 q5s)) (G (a6 2043 (a5 q5t)) Z)))) q4l
lemma H8:J 2884288 F 3:=a1 (M':=910) (A':=F) [(9,2),(8,21),(7,1),(1,3),(3,19),(2,18),(1,6)] (a3 (b2 t5)) n1
lemma D2:J 732695232 (B 2031) 7:=a7 q3g (G (a6 2031 (a5 H8)) Z) q4m
lemma Go:J 988286592 (B 2047) 6:=a1 (M':=973082298) (A':=(B 2047)) [(5,23),(4,22),(3,21),(1,19)] (a2 (b2 t5)) Gj
lemma q5v:J 971247168 F 6:=a1 (M':=721423083) (A':=F) [(6,28),(7,5),(5,0),(11,29),(0,24),(9,27),(7,23),(6,25),(5,22),(3,21),(1,18),(0,10)] (a3 (b3 t5)) j7
lemma q5w:J 869010624 F 6:=a1 (M':=721423083) (A':=F) [(0,28),(5,3),(0,1),(3,11),(5,6),(3,9),(1,7),(11,29),(0,24),(9,23),(7,27),(6,25),(5,22),(3,19),(1,18),(0,10)] (a2 (b3 t5)) j7
lemma H9:J 1005326016 (B 2031) 9:=a7 q3h (G D2 (G (b6 (a3 (b4 t5)) Go) (G (a6 2031 (a5 q5v)) (G (a6 2031 (a5 q5w)) Z)))) q4n
lemma Gp:J 732695232 (B 2045) 7:=a1 (M':=732695232) (A':=(B 2031)) [(23,11),(21,6),(19,9),(18,7),(11,29),(9,24),(7,27),(6,25)] (a2 (b4 t5)) D2
lemma I1:J 46892321472 (B 2031) 7:=a7 q3i (G (a6 2031 (a5 Gn)) Z) q4o
lemma q5x:J 971247168 (B 2045) 7:=a1 (M':=46892321472) (A':=(B 2031)) [(28,23),(28,22),(22,21),(28,6),(6,18),(23,35),(22,30),(21,33),(18,31),(11,29),(7,24),(9,27),(7,10),(6,25)] (a3 (a9 t5)) I1
lemma q5y:J 869010624 (B 2045) 7:=a1 (M':=46892321472) (A':=(B 2031)) [(28,23),(28,22),(28,19),(23,35),(28,30),(22,33),(19,31),(23,11),(22,6),(19,9),(18,7),(11,29),(9,24),(9,10),(7,27),(6,25)] (a2 (a9 t5)) I1
lemma Gq:J 1005326016 (B 2045) 9:=a7 q3j (G Gp (G q5x (G q5y (G (b6 (a3 (b2 t6)) Go) Z)))) q4p
lemma q5z:J 153354816 F 3:=a1 (M':=910) (A':=F) [(7,1),(1,8),(8,27),(7,24),(1,3),(3,21),(2,18),(1,6)] (a2 (b2 t6)) n1
lemma D3:J 698616384 (B 1535) 6:=a7 q3k (G (a6 1535 (a5 q5z)) Z) q4q
lemma Gr:J 749914880 (B 1791) 7:=a7 q3l Z q4r
lemma q5A:J 37590141120 (B 1983) 7:=a7 q3m Z q4s
lemma q5B:J 37590141120 (B 1919) 7:=a7 q3n Z q4t
lemma Gs:J 1005326016 (B 2039) 9:=a1 (M':=1005326016) (A':=(B 2031)) [(23,29),(22,28),(21,25),(19,27),(18,24),(7,9)] (a3 (b3 t6)) H9
lemma q5C:J 732695232 (B 2039) 7:=a1 (M':=732695232) (A':=(B 2031)) [(23,29),(21,25),(19,27),(18,24),(7,9)] (a2 (b3 t6)) D2
lemma q5D:J 698784320 (B 2043) 7:=a1 (M':=45801974400) (A':=(B 2043)) [(24,23),(24,21),(24,18),(24,7),(23,35),(21,33),(18,31),(12,13),(11,29),(9,27),(7,6),(6,25)] (a3 (b4 t6)) H7
lemma q5E:J 596379840 (B 1919) 6:=a1 (M':=698616384) (A':=(B 1535)) [(25,21),(23,29),(21,19),(19,27),(18,24),(7,9)] (a2 (b4 t6)) D3
lemma q5F:J 698616384 (B 1983) 6:=a1 (M':=698616384) (A':=(B 1535)) [(24,27),(11,23),(9,18),(6,21)] (a3 (a9 t6)) D3
lemma A3:J 187433664 F 5:=a7 q3o (G H8 Z) q4u
lemma q5G:J 238551936 F 4:=a1 (M':=3461952) (A':=F) [(9,8),(8,6),(6,18),(18,27),(9,26),(8,25),(6,19),(9,15),(8,14),(6,12),(6,7)] (a2 (a9 t6)) i1
lemma q5H:J 119275968 F 4:=a1 (M':=3461952) (A':=F) [(20,21),(20,18),(21,26),(20,14),(18,15),(18,12),(15,25),(14,24),(12,19),(7,9)] (a3 (b2 t7)) i1
lemma q5I:J 221512512 F 4:=a1 (M':=3461952) (A':=F) [(15,27),(14,26),(12,24)] (a2 (b2 t7)) i1
lemma A4:J 255591360 F 6:=a7 q3p (G A3 (G q5G (G q5H (G q5I Z)))) q4v
lemma I3:J 732695232 F 6:=a1 (M':=255591360) (A':=F) [(26,29),(20,23),(8,11)] (a3 (b3 t7)) A4
lemma q5J:J 698616384 F 4:=a1 (M':=3461952) (A':=F) [(14,12),(12,20),(20,29),(15,27),(14,24),(12,23),(8,11)] (a2 (b3 t7)) i1
lemma q5K:J 715655808 F 4:=a1 (M':=3461952) (A':=F) [(9,6),(8,20),(20,29),(6,18),(18,27),(9,25),(8,23),(6,19),(8,14),(9,15),(8,11),(6,12),(6,7)] (a3 (b4 t7)) i1
lemma q5L:J 596379840 F 4:=a1 (M':=3461952) (A':=F) [(20,21),(21,29),(20,25),(18,15),(18,12),(15,24),(14,23),(12,19),(8,11),(8,7),(7,9)] (a2 (b4 t7)) i1
lemma D4:J 704817834 F 5:=a7 q3q (G H4 Z) q4w
lemma Gt:J 715827840 F 5:=a1 (M':=704817834) (A':=F) [(5,23),(3,21),(1,19)] (a3 (a9 t7)) D4
lemma Gu:J 698784320 F 5:=a1 (M':=704817834) (A':=F) [(24,7),(7,5),(7,3),(5,1),(3,23),(3,13),(11,29),(9,27),(7,21),(1,25),(5,18),(3,12),(1,6)] (a2 (a9 t7)) D4
lemma Gv:J 596523200 F 5:=a1 (M':=704817834) (A':=F) [(5,24),(24,3),(24,1),(3,11),(5,7),(3,23),(3,15),(3,13),(11,29),(9,19),(7,27),(1,25),(5,18),(3,12),(1,6)] (a3 (b2 t8)) D4
lemma Cu:J 732871360 F 7:=a7 nO (G I3 (G Gt (G Gu (G Gv Z)))) sW
lemma Xe:U 801045440 (B 2031) 9 []:=c1 dY (G D2 Z) Tm
lemma Xf:U 801045440 (B 2039) 9 [1056964608]:=c1 dZ (G q5C Z) Tn
lemma Xg:U 801045440 (B 1791) 9 [16515072,1056964608]:=c1 eA (G Gr Z) To
lemma Xh:U 801045440 (B 2043) 9 [4363141380,16515072,1056964608]:=c1 eB (G q5D Z) Tp
lemma Xi:U 801045440 (B 1535) 9 [258048,4363141380,16515072,1056964608]:=c1 eC (G D3 Z) Tq
lemma Xj:U 801045440 (B 2045) 9 [8726282760,258048,4363141380,16515072,1056964608]:=c1 eD (G Gp Z) Tr
lemma Xk:U 801045440 (B 1919) 9 [4032,8726282760,258048,4363141380,16515072,1056964608]:=c1 eE (G q5E Z) Ts
lemma Xl:U 801045440 (B 1983) 9 [2181570690,4032,8726282760,258048,4363141380,16515072,1056964608]:=c1 eF (G q5F Z) Tt
lemma Xm:U 801045440 (B 2047) 9 [1090785345,2181570690,4032,8726282760,258048,4363141380,16515072,1056964608]:=c1 eG (G (a6 2047 (a5 I3)) (G (a6 2047 (a5 q5J)) (G (a6 2047 (a5 q5K)) (G (a6 2047 (a5 q5L)) (G (a6 2047 (a5 Cu)) (G (a6 2047 (a5 Gt)) (G (a6 2047 (a5 Gv)) (G (a6 2047 (a5 Gu)) Z)))))))) Tu
lemma Xn:U 801045440 (B 2047) 9 [2181570690,4032,8726282760,258048,4363141380,16515072,1056964608]:=c6 1090785345 (a2 (b2 t8)) Xl Xm
lemma Nd:U 801045440 (B 2047) 9 [4032,8726282760,258048,4363141380,16515072,1056964608]:=c6 2181570690 (a3 (b3 t8)) Xk Xn
lemma Nf:U 801045440 (B 2047) 9 [8726282760,258048,4363141380,16515072,1056964608]:=c6 4032 (a2 (b3 t8)) Xj Nd
lemma Ng:U 801045440 (B 2047) 9 [258048,4363141380,16515072,1056964608]:=c6 8726282760 (a3 (b4 t8)) Xi Nf
lemma Nh:U 801045440 (B 2047) 9 [4363141380,16515072,1056964608]:=c6 258048 (a2 (b4 t8)) Xh Ng
lemma Ni:U 801045440 (B 2047) 9 [16515072,1056964608]:=c6 4363141380 (a3 (a9 t8)) Xg Nh
lemma Nj:U 801045440 (B 2047) 9 [1056964608]:=c6 16515072 (a2 (a9 t8)) Xf Ni
lemma Nk:U 801045440 (B 2047) 9 []:=c6 1056964608 (a3 (b2 n9)) Xe Nj
lemma yH:J 801045440 (B 2047) 9:=l4 Nk
lemma yI:J 234881934 F 5:=a1 (M':=184550091) (A':=F) [(0,26),(7,9),(6,8),(3,25),(0,24),(1,27),(0,2)] (a2 (b2 n9)) j6
lemma Cv:J 218104653 F 5:=a1 (M':=54093) (A':=F) [(15,27),(14,26),(12,24)] (a3 (b3 n9)) e8
lemma G0:J 218103821 F 3:=a1 (M':=1820) (A':=F) [(8,9),(10,27),(9,26),(8,24),(0,4),(0,3)] (a2 (b3 n9)) s0
lemma yJ:J 117440519 F 3:=a1 (M':=1820) (A':=F) [(4,3),(3,2),(2,26),(4,25),(3,24),(4,1),(3,0),(2,10),(1,9),(0,8)] (a3 (b4 n9)) s0
lemma yK:J 234881038 F 3:=a1 (M':=1820) (A':=F) [(2,27),(4,26),(3,25),(4,1),(3,8),(2,10),(1,9)] (a2 (b4 n9)) s0
lemma z5:J 251659215 F 7:=a7 nP (G yI (G Cv (G A0 (G j6 (G G0 (G yJ (G Gk (G yK Z)))))))) sX
lemma yL:J 255590415 F 7:=a1 (M':=251659215) (A':=F) [(24,27),(6,9),(9,21),(8,20),(7,19),(6,18),(0,3)] (a3 (a9 n9)) z5
lemma yM:J 255591375 F 8:=a7 nQ (G yL (G z5 Z)) sY
lemma C0:J 318768339 F 5:=a1 (M':=54093) (A':=F) [(0,28),(3,25),(2,24),(2,12),(2,10),(0,7),(7,15),(3,14),(3,6),(3,4),(2,1),(1,9),(0,8)] (a2 (a9 n9)) e8
lemma G1:J 385877463 F 6:=a7 nR (G C0 (G A0 Z)) sZ
lemma yN:J 221512525 F 6:=a1 (M':=385877463) (A':=F) [(27,7),(7,25),(25,21),(7,1),(21,8),(1,26),(7,2),(1,20),(1,10),(8,28),(7,18),(1,4),(4,9),(1,6),(2,24),(1,3)] (a3 (b2 o1)) G1
lemma yO:J 664535079 F 6:=a1 (M':=721423083) (A':=F) [(26,0),(0,3),(3,1),(6,9),(6,7),(11,23),(9,20),(7,19),(6,18),(5,29),(3,2),(2,24),(1,27),(0,25)] (a2 (b2 o1)) j7
lemma yP:J 732692523 F 6:=a1 (M':=721423083) (A':=F) [(24,27),(6,9),(11,23),(9,21),(7,19),(6,18),(0,3)] (a3 (b3 o1)) j7
lemma yQ:J 238551054 F 5:=a1 (M':=54093) (A':=F) [(2,0),(2,3),(8,6),(6,9),(0,27),(3,26),(2,25),(9,21),(8,20),(6,19),(3,14),(2,12),(0,15),(0,1)] (a2 (b3 o1)) e8
lemma yR:J 800852975 F 9:=a7 nS (G yM (G yN (G I3 (G yO (G j7 (G yP (G H5 (G yQ (G A0 Z))))))))) tA
lemma yS:J 51266718656 F 9:=a1 (M':=800852975) (A':=F) [(5,35),(3,33),(2,32),(1,31),(0,30)] (a3 (b4 o1)) yR
lemma Cw:J 234938382 F 5:=a1 (M':=184550091) (A':=F) [(0,26),(7,6),(6,9),(9,15),(7,14),(6,13),(3,25),(0,24),(1,27),(0,2)] (a2 (b4 o1)) j6
lemma G2:J 117469191 F 5:=a1 (M':=184550091) (A':=F) [(26,0),(0,3),(3,1),(6,9),(6,7),(9,14),(7,13),(6,12),(3,2),(2,24),(1,27),(0,25)] (a3 (a9 o1)) j6
lemma yT:J 49932 F 3:=a1 (M':=1820) (A':=F) [(10,15),(4,14),(3,8)] (a2 (a9 o1)) s0
lemma G3:J 58254 F 4:=a7 nT (G yT Z) tB
lemma G4:J 184594443 F 4:=a1 (M':=58254) (A':=F) [(15,3),(15,9),(15,13),(3,27),(13,1),(9,25),(1,24),(7,12),(3,14),(1,0),(1,2),(0,8)] (a3 (b2 o3)) G3
lemma yU:J 251719695 F 6:=a7 nU (G Cw (G G2 (G G4 (G G0 (G Gg Z))))) tC
lemma x4:J 184595147 F 6:=a7 nV (G j6 (G G4 Z)) tD
lemma G5:J 251720655 F 8:=a7 nW (G z5 (G yU (G x4 (G x5 (G G2 (G e8 (G Cw (G G4 Z)))))))) tE
lemma yV:J 721599211 F 7:=a7 nX (G x4 (G j7 (G D4 Z))) tF
lemma Cx:J 11983680 F 5:=a7 nY (G i1 Z) tG
lemma yW:J 654473664 F 5:=a1 (M':=11983680) (A':=F) [(20,21),(23,29),(21,26),(20,25),(18,24),(13,15),(7,9)] (a2 (b2 o3)) Cx
lemma Cy:J 620908581 F 5:=a1 (M':=54093) (A':=F) [(8,9),(6,12),(12,29),(12,15),(9,26),(8,24),(6,17),(0,5),(0,3)] (a3 (b3 o3)) e8
lemma Cz:J 788724719 F 9:=a7 nZ (G G5 (G yV (G yW (G H5 (G Cy (G D1 (G D0 Z))))))) tH
lemma yX:J 51266908160 F 9:=a1 (M':=788724719) (A':=F) [(24,27),(5,11),(3,6),(2,8),(1,7),(0,9),(12,15),(11,35),(9,33),(8,32),(7,31),(6,30),(5,23),(3,21),(2,20),(1,19),(0,18)] (a2 (b3 o3)) Cz
lemma yY:J 889412928 F 5:=a1 (M':=11983680) (A':=F) [(23,29),(21,28),(20,26),(18,24),(15,16),(9,10)] (a3 (b4 o3)) Cx
lemma Da:J 1023663936 F 6:=a7 oA (G yY Z) tI
lemma yZ:J 688036457 (B 3579) 5:=a7 oB Z tJ
lemma zA:J 755161965 (B 3579) 8:=a7 oC (G (a6 3579 (a5 e8)) (G (a6 3579 (a5 D0)) (G yZ (G (a6 3579 (a5 D1)) Z)))) tK
lemma G6:J 13962104832 F 5:=a1 (M':=54093) (A':=F) [(3,6),(2,8),(0,9),(12,15),(9,33),(8,32),(6,30),(3,21),(2,20),(0,18)] (a2 (b4 o3)) e8
lemma C1:J 13958697792 F 5:=a1 (M':=54093) (A':=F) [(3,33),(2,32),(0,30)] (a3 (a9 o3)) e8
lemma zB:J 5370040320 F 3:=a1 (M':=1820) (A':=F) [(2,8),(8,4),(4,10),(2,9),(10,32),(9,30),(8,20),(4,18),(3,14),(2,12)] (a2 (a9 o3)) s0
lemma zC:J 12884951808 F 3:=a1 (M':=1820) (A':=F) [(8,10),(2,4),(10,33),(8,3),(4,32),(3,15),(2,14)] (a3 (b2 o4)) s0
lemma Db:J 13962105664 (B 3963) 7:=a7 oD (G (a6 3963 (a5 G6)) (G (a6 3963 (a5 C1)) (G (a6 3963 (a5 i1)) (G (a6 3963 (a5 zB)) (G (a6 3963 (a5 zC)) Z))))) tL
lemma zD:J 486541149 (B 3583) 7:=a1 (M':=13962105664) (A':=(B 3963)) [(28,26),(28,21),(27,15),(26,33),(21,9),(21,24),(10,4),(15,3),(3,2),(9,0),(10,18),(9,12),(0,30),(4,20),(3,14),(2,32),(0,8)] (a2 (b2 o4)) Db
lemma Dc:J 216372 F 5:=a1 (M':=54093) (A':=F) [(12,15),(15,17),(12,16),(6,9),(9,11),(6,10),(0,3),(3,5),(0,4)] (a3 (b3 o4)) e8
lemma zE:J 13847860 (B 3071) 6:=a7 oE (G (a6 3071 (a5 Dc)) Z) tM
lemma Dd:J 5506389 (B 3071) 5:=a1 (M':=13962052416) (A':=(B 3583)) [(10,4),(22,33),(4,2),(10,30),(2,32),(10,9),(9,0),(6,8),(4,21),(2,18),(0,20)] (a2 (b3 o4)) z9
lemma zF:J 13897077 (B 3071) 6:=a7 oF (G Dd Z) tN
lemma De:J 5591061 F 5:=a1 (M':=54093) (A':=F) [(8,9),(6,12),(12,22),(12,15),(9,20),(8,18),(6,16),(0,4),(0,3)] (a3 (b4 o4)) e8
lemma j5:J 15036112896 (B 4063) 5:=a7 oG (G (a6 4063 (a5 H6)) Z) tO
lemma zG:J 13048896 (B 3071) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(23,22),(23,21),(22,33),(21,17),(18,16),(17,12),(18,15),(17,19),(16,31),(15,11),(12,10),(12,6),(12,13),(11,20),(10,32),(6,14)] (a2 (b4 o4)) j5
lemma C2:J 3461952 (B 3583) 5:=a7 oH (G (a6 3583 (a5 Gh)) Z) tP
lemma zH:J 5592384 (B 3071) 5:=a1 (M':=3461952) (A':=(B 3583)) [(21,22),(15,16),(9,10)] (a3 (a9 o4)) C2
lemma Df:J 87381 F 5:=a1 (M':=54093) (A':=F) [(15,16),(9,10),(3,4)] (a2 (a9 o4)) e8
lemma Dg:J 14114165 (B 3071) 8:=a7 oI (G zE (G zF (G (a6 3071 (a5 De)) (G zG (G zH (G (a6 3071 (a5 Df)) Z)))))) tQ
lemma zI:J 889412981 (B 3071) 8:=a1 (M':=14114165) (A':=(B 3071)) [(23,29),(22,28),(20,26),(18,24)] (a3 (b2 o5)) Dg
lemma zJ:J 889412981 (B 4031) 8:=a1 (M':=14114165) (A':=(B 3071)) [(11,29),(6,28),(8,26),(10,24),(12,16),(11,23),(10,18),(8,20),(6,22),(0,4)] (a2 (b2 o5)) Dg
lemma zK:J 352408917 F 6:=a1 (M':=385877463) (A':=F) [(16,7),(7,25),(8,28),(7,14),(4,6),(2,24),(1,12)] (a3 (b3 o5)) G1
lemma zL:J 486541149 F 6:=a1 (M':=385877463) (A':=F) [(7,27),(10,2),(7,1),(8,0),(7,9),(6,4),(4,26),(1,25),(2,24),(1,3),(0,28)] (a2 (b3 o5)) G1
lemma zM:J 419432025 F 4:=a1 (M':=3461952) (A':=F) [(15,9),(21,28),(9,27),(15,24),(15,10),(9,4),(9,3),(10,18),(9,12),(4,20),(3,14),(0,8)] (a3 (b4 o5)) i1
lemma Xo:U 1023663997 (B 1535) 9 []:=c1 eH (G (a6 1535 (a5 Da)) Z) Tv
lemma Xp:U 1023663997 (B 3579) 9 [34905131040]:=c1 eI (G zA Z) Tw
lemma Xq:U 1023663997 (B 3583) 9 [258048,34905131040]:=c1 eJ (G zD Z) Tx
lemma Xr:U 1023663997 (B 3583) 9 [34905131040]:=c6 258048 (a2 (b4 o5)) Xp Xq
lemma Xs:U 1023663997 (B 3583) 9 []:=c6 34905131040 (a3 (a9 o5)) Xo Xr
lemma Xt:U 1023663997 (B 3071) 9 [8726282760]:=c1 eK (G zI Z) Ty
lemma Xu:U 1023663997 (B 4031) 9 [17452565520,8726282760]:=c1 eL (G zJ Z) Tz
lemma Xv:U 1023663997 F 9 [1090785345,17452565520,8726282760]:=c1 eM (G zK (G D1 (G Cy (G Dc (G zL (G Da (G zM (G D0 Z)))))))) Ua
lemma Xw:U 1023663997 F 9 [17452565520,8726282760]:=c6 1090785345 (a2 (a9 o5)) Xu Xv
lemma Xx:U 1023663997 F 9 [8726282760]:=c6 17452565520 (a3 (b2 o6)) Xt Xw
lemma Nl:U 1023663997 F 9 []:=c6 8726282760 (a2 (b2 o6)) Xs Xx
lemma zN:J 1023663997 F 9:=l4 Nl
lemma zO:J 66521915200 F 9:=a1 (M':=1023663997) (A':=F) [(5,35),(4,34),(3,33),(2,32),(0,30)] (a3 (b3 o6)) zN
lemma Dh:J 391906752 F 6:=a1 (M':=721423083) (A':=F) [(28,0),(26,5),(5,3),(5,6),(5,11),(5,9),(3,7),(11,22),(1,24),(9,20),(0,29),(7,27),(6,25),(5,19),(3,18),(1,10),(0,8)] (a2 (b3 o6)) j7
lemma Di:J 391905303 F 6:=a1 (M':=721423083) (A':=F) [(28,5),(26,0),(0,3),(3,1),(6,9),(6,7),(11,22),(9,20),(7,19),(6,18),(5,4),(4,29),(3,2),(2,24),(1,27),(0,25)] (a3 (b4 o6)) j7
lemma zP:J 6555200 F 3:=a1 (M':=1820) (A':=F) [(4,3),(3,2),(2,22),(2,8),(4,21),(3,18),(2,6)] (a2 (b4 o6)) s0
lemma Dj:J 7604061 F 5:=a7 oJ (G zP (G s0 Z)) tR
lemma Dk:J 357827925 F 5:=a1 (M':=7604061) (A':=F) [(4,10),(22,21),(21,28),(4,3),(10,9),(10,18),(9,26),(4,20),(3,24),(0,8)] (a3 (a9 o6)) Dj
lemma Dl:J 323749056 F 5:=a1 (M':=184550091) (A':=F) [(0,28),(0,1),(3,6),(3,9),(1,7),(0,24),(9,22),(7,27),(6,25),(3,19),(1,18),(0,10)] (a2 (a9 o6)) j6
lemma zQ:J 119275527 F 5:=a1 (M':=184550091) (A':=F) [(26,0),(0,3),(3,1),(6,9),(6,7),(9,20),(7,19),(6,18),(3,2),(2,24),(1,27),(0,25)] (a3 (b2 o7)) j6
lemma Dm:J 391906775 F 8:=a7 oK (G Dh (G Di (G Dk (G A0 (G C0 (G Dl (G zQ (G Gi Z)))))))) tS
lemma zR:J 3993615 F 6:=a1 (M':=62415) (A':=F) [(6,9),(12,15),(9,21),(8,20),(7,19),(6,18),(0,3)] (a2 (b2 o7)) x5
lemma zS:J 3994575 F 7:=a7 oL (G x5 (G zR Z)) tT
lemma zT:J 6125015 F 7:=a1 (M':=3994575) (A':=F) [(21,22),(15,16),(9,10),(3,4)] (a3 (b3 o7)) zS
lemma zU:J 323826880 F 6:=a1 (M':=184595147) (A':=F) [(0,28),(0,3),(0,1),(1,6),(3,7),(1,12),(12,22),(12,15),(12,13),(0,24),(9,19),(7,27),(6,25),(3,18),(1,16),(0,10)] (a2 (b3 o7)) x4
lemma zV:J 5592384 F 4:=a1 (M':=3461952) (A':=F) [(21,22),(15,16),(9,10)] (a3 (b4 o7)) i1
lemma zW:J 117469632 F 4:=a1 (M':=3461952) (A':=F) [(20,21),(21,26),(20,25),(18,24),(13,15),(7,9)] (a2 (b4 o7)) i1
lemma zX:J 392000960 F 7:=a7 oM (G zU (G Dh (G zV (G zW Z)))) tU
lemma Dn:J 318846163 F 6:=a1 (M':=62415) (A':=F) [(8,7),(7,28),(14,25),(2,9),(9,24),(8,16),(7,15),(2,3),(2,6),(3,10),(2,4),(1,12)] (a3 (a9 o7)) x5
lemma zY:J 392000983 F 9:=a7 oN (G Dm (G zT (G zX (G Dn (G De (G G2 (G Df Z))))))) tV
lemma zZ:J 25088062912 F 9:=a1 (M':=392000983) (A':=F) [(4,34),(2,32),(1,31),(0,30)] (a2 (a9 o7)) zY
lemma qa:J 1005567680 (B 2047) 8:=a7 oO (G (a6 2047 (a5 Cu)) Z) tW
lemma qb:J 989859579 F 7:=a7 oP (G j7 (G C0 Z)) tX
lemma qc:J 64340627136 F 7:=a1 (M':=989859579) (A':=F) [(5,35),(4,34),(3,33),(1,31),(0,30)] (a3 (b2 o9)) qb
lemma qd:J 64356335296 (B 2047) 9:=a7 oQ (G qa (G (a6 2047 (a5 qc)) Z)) tY
lemma qe:J 51254590400 F 9:=a1 (M':=788724719) (A':=F) [(5,35),(3,33),(2,32),(1,31),(0,30)] (a2 (b2 o9)) Cz
lemma Xy:U 68719476672 (B 2015) 12 []:=c1 eN (G Gc Z) Ub
lemma Xz:U 68719476672 (B 1023) 12 [67645734912]:=c1 eO (G (b6 (a3 (b3 o9)) Gl) Z) Uc
lemma Ya:U 68719476672 (B 2043) 12 [17452565520,67645734912]:=c1 eP (G q5u Z) Ud
lemma Yb:U 68719476672 (B 2031) 12 [258048,17452565520,67645734912]:=c1 eQ (G H9 Z) Ue
lemma Yc:U 68719476672 (B 2045) 12 [1056964608,258048,17452565520,67645734912]:=c1 eR (G Gq Z) Uf
lemma Yd:U 68719476672 (B 1535) 12 [4032,1056964608,258048,17452565520,67645734912]:=c1 eS (G D3 Z) Ug
lemma Ye:U 68719476672 (B 1791) 12 [8726282760,4032,1056964608,258048,17452565520,67645734912]:=c1 eT (G Gr Z) Uh
lemma Yf:U 68719476672 (B 1983) 12 [4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912]:=c1 eU (G q5A Z) Ui
lemma Yg:U 68719476672 (B 1919) 12 [1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912]:=c1 eV (G q5B Z) Uj
lemma Yh:U 68719476672 (B 2039) 12 [2181570690,1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912]:=c1 eW (G Gs Z) Uk
lemma Nm:U 68719476672 (B 2047) 12 [16515072,2181570690,1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912]:=c1 Rb (G Gl (G yH (G (a6 2047 (a5 yS)) (G (a6 2047 (a5 yX)) (G (a6 2047 (a5 zO)) (G (a6 2047 (a5 zZ)) (G qd (G (a6 2047 (a5 qe)) Z)))))))) Mj
lemma Nn:U 68719476672 (B 2047) 12 [2181570690,1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912]:=c6 16515072 (a2 (b3 o9)) Yh Nm
lemma No:U 68719476672 (B 2047) 12 [1090785345,4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912]:=c6 2181570690 (a3 (b4 o9)) Yg Nn
lemma Np:U 68719476672 (B 2047) 12 [4363141380,8726282760,4032,1056964608,258048,17452565520,67645734912]:=c6 1090785345 (a2 (b4 o9)) Yf No
lemma Nq:U 68719476672 (B 2047) 12 [8726282760,4032,1056964608,258048,17452565520,67645734912]:=c6 4363141380 (a3 (a9 o9)) Ye Np
lemma Nr:U 68719476672 (B 2047) 12 [4032,1056964608,258048,17452565520,67645734912]:=c6 8726282760 (a2 (a9 o9)) Yd Nq
lemma Ns:U 68719476672 (B 2047) 12 [1056964608,258048,17452565520,67645734912]:=c6 4032 (a3 (b2 p0)) Yc Nr
lemma Nt:U 68719476672 (B 2047) 12 [258048,17452565520,67645734912]:=c6 1056964608 (a2 (b2 p0)) Yb Ns
lemma Nu:U 68719476672 (B 2047) 12 [17452565520,67645734912]:=c6 258048 (a3 (b3 p0)) Ya Nt
lemma Nv:U 68719476672 (B 2047) 12 [67645734912]:=c6 17452565520 (a2 (b3 p0)) Xz Nu
lemma Nw:U 68719476672 (B 2047) 12 []:=c6 67645734912 (a3 (b4 p0)) Xy Nv
lemma G7:J 68719476672 (B 2047) 12:=l4 Nw
lemma G8:J 352408917 (B 4062) 8:=a1 (M':=14180156224) (A':=(B 4063)) [(28,14),(28,21),(16,12),(14,20),(12,18),(21,10),(20,4),(18,2),(16,27),(14,26),(12,24),(10,9),(9,0),(4,33),(2,32),(0,30)] (a2 (b4 p0)) n0
lemma G9:J 3461965 (B 4062) 8:=a1 (M':=14180156224) (A':=(B 4063)) [(15,3),(14,2),(12,0),(15,27),(14,26),(12,24),(3,33),(2,32),(0,30)] (a3 (a9 p0)) n0
lemma Do:J 218104653 (B 3806) 7:=a7 oR (G (a6 3806 (a5 G0)) Z) tZ
lemma qf:J 469763868 (B 3806) 7:=a1 (M':=218104653) (A':=(B 3806)) [(6,28),(6,24),(9,27),(8,26),(6,10),(0,4)] (a2 (a9 p0)) Do
lemma qg:J 477103900 (B 3806) 8:=a7 oS (G qf Z) uA
lemma qh:J 477216796 (B 3806) 8:=a1 (M':=477103900) (A':=(B 3806)) [(10,16),(9,15),(8,14)] (a3 (b2 p3)) qg
lemma qi:J 3461133 (B 3806) 7:=a1 (M':=218104653) (A':=(B 3806)) [(21,6),(20,8),(18,9),(9,24),(8,26),(6,27),(9,15),(8,14),(6,12),(0,3)] (a2 (b2 p3)) Do
lemma qj:J 221564941 (B 3806) 8:=a7 oT (G qi Z) uB
lemma qk:J 218157901 (B 3806) 8:=a1 (M':=221564941) (A':=(B 3806)) [(24,27),(9,6),(12,15),(9,18),(8,20),(6,21),(0,3)] (a3 (b3 p3)) qj
lemma Dp:J 494260253 (B 4062) 9:=a1 (M':=31632773120) (A':=(B 2015)) [(4,34),(3,33),(2,32),(0,30)] (a2 (b3 p3)) I5
lemma ql:J 425985625 (B 3998) 7:=a1 (M':=46892321472) (A':=(B 2031)) [(28,22),(22,21),(22,18),(18,10),(28,33),(18,9),(21,4),(18,27),(22,30),(21,6),(18,24),(10,31),(9,7),(7,0),(6,25),(4,35),(3,11),(0,29)] (a3 (b4 p3)) I1
lemma C3:J 352322901 (B 3055) 7:=a7 oU Z uC
lemma qm:J 3408717 (B 3998) 7:=a1 (M':=352322901) (A':=(B 3055)) [(21,8),(20,6),(18,10),(10,9),(9,2),(8,0),(6,4),(4,3),(3,26),(2,24),(0,28)] (a2 (b4 p3)) C3
lemma qn:J 5592405 (B 4062) 8:=a1 (M':=14180156224) (A':=(B 4063)) [(22,16),(16,12),(14,10),(12,4),(22,21),(21,2),(16,27),(14,26),(12,24),(10,9),(9,0),(4,33),(2,32),(0,30)] (a3 (a9 p3)) n0
lemma qo:J 426088000 F 6:=a1 (M':=184595147) (A':=F) [(6,28),(7,0),(7,3),(3,1),(1,12),(12,22),(12,13),(0,24),(9,27),(7,21),(6,25),(3,18),(1,16),(0,10)] (a2 (a9 p3)) x4
lemma Dq:J 425985625 F 6:=a1 (M':=721423083) (A':=F) [(28,3),(3,22),(9,27),(22,0),(3,6),(9,24),(3,21),(9,7),(7,18),(6,25),(1,10),(1,5),(3,11),(1,4),(0,29)] (a3 (b2 p4)) j7
lemma qp:J 426088025 F 7:=a7 oV (G qo (G Dq Z)) uD
lemma qq:J 14180155392 (B 3839) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(30,25),(27,32),(26,33),(25,24),(24,31),(20,21),(18,19)] (a2 (b2 p4)) e0
lemma qr:J 14176748352 (B 3839) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(25,27),(27,30),(30,26),(27,31),(26,33),(25,24),(24,32),(9,8),(9,6),(9,19),(8,21),(6,20)] (a3 (b3 p4)) e0
lemma qs:J 13962052416 (B 3839) 5:=a1 (M':=13962052416) (A':=(B 3583)) [(8,30),(6,33),(9,32),(9,18),(8,21),(6,20)] (a2 (b3 p4)) z9
lemma v0:J 14180156224 (B 3839) 8:=a7 oW (G qq (G qr (G qs Z))) uE
lemma v2:J 486541149 (B 4094) 8:=a1 (M':=14180156224) (A':=(B 3839)) [(10,4),(28,21),(21,33),(21,3),(4,2),(10,0),(10,18),(9,24),(0,30),(4,20),(3,26),(2,32),(0,8)] (a3 (b4 p4)) v0
lemma qt:J 30541987840 (B 2015) 7:=a7 oX (G Ha Z) uF
lemma qu:J 477216796 (B 4062) 7:=a1 (M':=30541987840) (A':=(B 2015)) [(4,34),(3,33),(2,32)] (a2 (b4 p4)) qt
lemma qv:J 54093 (B 4094) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(15,12),(14,9),(14,6),(12,3),(6,2),(12,0),(15,31),(14,25),(12,19),(9,32),(8,26),(6,20),(3,33),(2,27),(0,21)] (a3 (a9 p4)) e0
lemma Yi:U 494262109 (B 3806) 11 []:=c1 eX (G (b6 (a2 (a9 p4)) Ge) (G (b6 (a3 (b2 p5)) G8) (G (b6 (a2 (b2 p5)) G9) (G qh (G qk Z))))) Ul
lemma Yj:U 494262109 (B 3998) 11 [4363141380]:=c1 eY (G (b6 (a3 (b3 p5)) Dp) (G (b6 (a2 (b3 p5)) G8) (G ql (G qm Z)))) Um
lemma Yk:U 494262109 (B 4062) 11 [1090785345,4363141380]:=c1 eZ (G Dp (G qn (G (a6 4062 (a5 qp)) (G G8 (G (b6 (a3 (b4 p5)) v2) (G G9 (G qu (G (b6 (a2 (b4 p5)) qv) Z)))))))) Un
lemma Yl:U 494262109 (B 4062) 11 [4363141380]:=c6 1090785345 (a3 (a9 p5)) Yj Yk
lemma Ym:U 494262109 (B 4062) 11 []:=c6 4363141380 (a2 (a9 p5)) Yi Yl
lemma z6:J 494262109 (B 4062) 11:=l4 Ym
lemma qw:J 5506389 (B 3063) 7:=a1 (M':=352322901) (A':=(B 3055)) [(22,28),(20,26),(18,24)] (a3 (b2 p6)) C3
lemma qx:J 425984025 (B 2559) 7:=a7 oY Z uG
lemma qy:J 425984025 (B 3007) 7:=a7 oZ Z uH
lemma Dr:J 7516221440 F 3:=a1 (M':=910) (A':=F) [(7,8),(1,2),(9,32),(8,31),(7,30),(3,14),(2,13),(1,12)] (a2 (b2 p6)) n1
lemma Ds:J 7516221888 (B 4089) 7:=a7 pA (G (a6 4089 (a5 Dr)) Z) uI
lemma qz:J 436209306 (B 2943) 7:=a1 (M':=7516221888) (A':=(B 4089)) [(28,27),(28,25),(28,8),(27,32),(25,14),(14,10),(10,9),(10,7),(9,31),(8,3),(7,13),(4,1),(4,6),(3,30),(1,12)] (a3 (b3 p6)) Ds
lemma q10:J 201327372 F 3:=a1 (M':=1820) (A':=F) [(10,27),(4,26),(3,8)] (a2 (b3 p6)) s0
lemma q11:J 469763868 (B 2815) 7:=a7 pB (G (a6 2815 (a5 q10)) Z) uJ
lemma q12:J 318768320 F 3:=a1 (M':=1820) (A':=F) [(4,3),(4,2),(3,28),(2,25),(3,9),(2,8),(4,24),(3,7),(2,6)] (a3 (b4 p6)) s0
lemma Dt:J 323749056 (B 3069) 6:=a7 pC (G (a6 3069 (a5 q12)) Z) uK
lemma q13:J 425985600 (B 3069) 6:=a1 (M':=323749056) (A':=(B 3069)) [(19,27),(22,28),(19,25),(19,21),(18,24),(7,9)] (a2 (b4 p6)) Dt
lemma C4:J 1950 F 4:=a7 pD (G s0 Z) uL
lemma q14:J 452986560 F 4:=a1 (M':=1950) (A':=F) [(4,1),(1,28),(7,9),(1,8),(4,27),(3,25),(2,24),(1,6)] (a3 (a9 p6)) C4
lemma q15:J 7079616 F 4:=a1 (M':=1950) (A':=F) [(4,3),(3,1),(1,22),(1,8),(4,21),(3,19),(2,18),(1,6)] (a2 (a9 p6)) C4
lemma q16:J 460064448 (B 3069) 8:=a7 pE (G q13 (G Dt (G (a6 3069 (a5 q14)) (G (a6 3069 (a5 q15)) Z)))) uM
lemma C5:J 11995710144 F 5:=a1 (M':=184550091) (A':=F) [(3,33),(1,31),(0,30)] (a3 (b2 l9)) j6
lemma C6:J 11998593024 F 5:=a1 (M':=184550091) (A':=F) [(24,27),(3,6),(1,7),(0,9),(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] (a2 (b2 l9)) j6
lemma q17:J 3271557312 F 3:=a1 (M':=1820) (A':=F) [(4,2),(10,31),(2,30),(8,25),(2,9),(2,3),(4,24),(3,7),(2,6)] (a3 (b3 l9)) s0
lemma q18:J 11998593728 (B 4063) 7:=a7 pF (G (a6 4063 (a5 C5)) (G (a6 4063 (a5 C6)) (G (a6 4063 (a5 q17)) (G (a6 4063 (a5 s1)) Z)))) uN
lemma q19:J 460064448 (B 3071) 7:=a1 (M':=11998593728) (A':=(B 4063)) [(22,10),(28,33),(9,27),(22,30),(21,6),(9,18),(18,24),(10,31),(9,7),(7,19),(6,25)] (a2 (b3 l9)) q18
lemma q1a:J 494143296 F 6:=a1 (M':=721423083) (A':=F) [(28,6),(6,11),(6,26),(11,0),(7,3),(3,1),(11,22),(1,24),(9,27),(0,29),(7,21),(6,25),(5,20),(3,18),(1,10),(0,8)] (a3 (b4 l9)) j7
lemma q1b:J 221511693 F 5:=a1 (M':=54093) (A':=F) [(12,15),(6,9),(15,27),(14,26),(12,24),(9,21),(8,20),(6,18),(0,3)] (a2 (b4 l9)) e8
lemma Du:J 469763868 F 5:=a1 (M':=54093) (A':=F) [(6,9),(6,8),(9,28),(8,27),(6,26),(6,12),(9,15),(8,14),(6,10),(0,4)] (a3 (a9 l9)) e8
lemma q1c:J 494143325 F 8:=a7 pG (G q1a (G Dq (G q1b (G Du (G Dk (G Dj (G Cv Z))))))) uO
lemma Yn:U 528222175 (B 3055) 10 []:=c1 fA (G C3 Z) Uo
lemma Yo:U 528222175 (B 3063) 10 [1056964608]:=c1 fB (G qw Z) Up
lemma Yp:U 528222175 (B 3070) 10 [16515072,1056964608]:=c1 fC (G (b6 (a2 (a9 l9)) v2) Z) Uq
lemma Yq:U 528222175 (B 2559) 10 [63,16515072,1056964608]:=c1 fD (G qx Z) Ur
lemma Yr:U 528222175 (B 3007) 10 [8726282760,63,16515072,1056964608]:=c1 fE (G qy Z) Us
lemma Ys:U 528222175 (B 2943) 10 [1090785345,8726282760,63,16515072,1056964608]:=c1 fF (G qz Z) Ut
lemma Yt:U 528222175 (B 2815) 10 [2181570690,1090785345,8726282760,63,16515072,1056964608]:=c1 fG (G q11 Z) Uu
lemma Yu:U 528222175 (B 3069) 10 [4363141380,2181570690,1090785345,8726282760,63,16515072,1056964608]:=c1 fH (G q16 Z) Uv
lemma Yv:U 528222175 (B 3071) 10 [4032,4363141380,2181570690,1090785345,8726282760,63,16515072,1056964608]:=c1 fI (G q19 (G (a6 3071 (a5 Dm)) (G (a6 3071 (a5 q1c)) (G (a6 3071 (a5 Du)) (G Dd (G (a6 3071 (a5 C0)) (G (a6 3071 (a5 Dl)) (G (a6 3071 (a5 Di)) Z)))))))) Uw
lemma Yw:U 528222175 (B 3071) 10 [4363141380,2181570690,1090785345,8726282760,63,16515072,1056964608]:=c6 4032 (a3 (b2 p7)) Yu Yv
lemma Nx:U 528222175 (B 3071) 10 [2181570690,1090785345,8726282760,63,16515072,1056964608]:=c6 4363141380 (a2 (b2 p7)) Yt Yw
lemma Ny:U 528222175 (B 3071) 10 [1090785345,8726282760,63,16515072,1056964608]:=c6 2181570690 (a3 (b3 p7)) Ys Nx
lemma Nz:U 528222175 (B 3071) 10 [8726282760,63,16515072,1056964608]:=c6 1090785345 (a2 (b3 p7)) Yr Ny
lemma Oa:U 528222175 (B 3071) 10 [63,16515072,1056964608]:=c6 8726282760 (a3 (b4 p7)) Yq Nz
lemma Ob:U 528222175 (B 3071) 10 [16515072,1056964608]:=c6 63 (a2 (b4 p7)) Yp Oa
lemma Oc:U 528222175 (B 3071) 10 [1056964608]:=c6 16515072 (a3 (a9 p7)) Yo Ob
lemma Od:U 528222175 (B 3071) 10 []:=c6 1056964608 (a2 (a9 p7)) Yn Oc
lemma Dv:J 528222175 (B 3071) 10:=l4 Od
lemma C7:J 33814218688 (B 3071) 10:=a1 (M':=528222175) (A':=(B 3071)) [(4,34),(3,33),(2,32),(1,31),(0,30)] (a3 (b2 m0)) Dv
lemma z7:J 2929344 (B 3583) 5:=a7 pH (G (a6 3583 (a5 H8)) Z) uQ
lemma Dw:J 5059776 (B 3071) 5:=a1 (M':=2929344) (A':=(B 3583)) [(21,22),(15,16),(9,10)] (a2 (b2 m0)) z7
lemma q1d:J 318846144 F 4:=a1 (M':=58254) (A':=F) [(14,8),(8,2),(8,13),(2,28),(14,25),(13,7),(2,15),(7,24),(8,16),(7,9),(1,3),(3,12),(2,10),(1,6)] (a3 (b3 m0)) G3
lemma q1e:J 323826880 (B 3067) 7:=a7 pI (G (b6 (a2 (b3 m0)) Dw) (G (a6 3067 (a5 q1d)) Z)) uR
lemma q1f:J 323825683 (B 3067) 7:=a1 (M':=45801974400) (A':=(B 2043)) [(24,22),(22,19),(28,35),(19,18),(18,33),(24,31),(22,11),(19,9),(18,7),(16,17),(12,15),(12,13),(11,4),(9,1),(7,0),(4,29),(1,27),(0,25)] (a3 (b4 m0)) H7
lemma q1g:J 323826899 (B 3067) 9:=a7 pJ (G q1e (G q1f (G (a6 3067 (a5 Dn)) (G (b6 (a2 (b3 m0)) Dw) Z)))) uS
lemma q1h:J 1073483775 (B 3071) 11:=a7 pK (G Dv Z) uT
lemma q1i:J 13086229248 F 3:=a1 (M':=1820) (A':=F) [(8,10),(2,4),(10,33),(8,3),(4,32),(3,27),(2,26)] (a2 (b4 m0)) s0
lemma k8:J 15267267456 (B 3583) 6:=a7 pL (G (a6 3583 (a5 q1i)) Z) uU
lemma q1j:J 15267323904 (B 3583) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(9,15),(8,14),(7,13)] (a3 (a9 m0)) k8
lemma q1k:J 238608384 (B 3583) 5:=a1 (M':=3461952) (A':=(B 3583)) [(9,8),(9,6),(8,18),(18,27),(6,12),(12,26),(9,25),(8,19),(6,13)] (a2 (a9 m0)) C2
lemma Dx:J 15270993920 (B 3579) 8:=a7 pM (G (b6 (a3 (b2 m1)) q1j) (G (b6 (a2 (b2 m1)) q1k) (G Gm Z))) uV
lemma q1l:J 13962052416 (B 3575) 7:=a1 (M':=352322901) (A':=(B 3055)) [(4,2),(2,0),(0,33),(4,32),(2,30),(0,28),(4,26),(2,24),(0,21),(0,10),(4,20),(2,18),(0,9)] (a3 (b3 m1)) C3
lemma q1m:J 187432960 F 3:=a1 (M':=910) (A':=F) [(9,27),(8,25),(7,24),(3,21),(2,19),(1,18)] (a2 (b3 m1)) n1
lemma q1n:J 187433664 (B 3581) 7:=a7 pN (G (a6 3581 (a5 q1m)) Z) uW
lemma q1o:J 221512512 (B 3583) 5:=a1 (M':=3461952) (A':=(B 3583)) [(15,27),(14,26),(12,24)] (a3 (b4 m1)) C2
lemma Dy:J 14180155392 F 5:=a1 (M':=54093) (A':=F) [(0,3),(0,12),(2,14),(3,15),(3,6),(2,8),(0,9),(15,33),(14,32),(12,30),(9,27),(8,26),(6,24),(3,21),(2,20),(0,18)] (a2 (b4 m1)) e8
lemma q1p:J 238551936 (B 3583) 5:=a1 (M':=3461952) (A':=(B 3583)) [(9,8),(8,6),(6,18),(18,27),(9,26),(8,25),(6,19),(9,15),(8,14),(6,12),(6,7)] (a3 (a9 m1)) C2
lemma Yx:U 16361718720 (B 3575) 9 []:=c1 fJ (G q1l Z) Ux
lemma Yy:U 16361718720 (B 3581) 9 [16515072]:=c1 fK (G q1n Z) Uy
lemma Yz:U 16361718720 (B 3551) 9 [4032,16515072]:=c1 fL (G (b6 (a2 (a9 m1)) n0) Z) Uz
lemma Za:U 16361718720 (B 3583) 9 [67645734912,4032,16515072]:=c1 fM (G e0 (G q1o (G (a6 3583 (a5 C5)) (G k8 (G (a6 3583 (a5 Dy)) (G q1p (G (a6 3583 (a5 A3)) (G (a6 3583 (a5 C6)) Z)))))))) Va
lemma Zb:U 16361718720 (B 3583) 9 [4032,16515072]:=c6 67645734912 (a3 (b2 p8)) Yz Za
lemma Zc:U 16361718720 (B 3583) 9 [16515072]:=c6 4032 (a2 (b2 p8)) Yy Zb
lemma Zd:U 16361718720 (B 3583) 9 []:=c6 16515072 (a3 (b3 p8)) Yx Zc
lemma H0:J 16361718720 (B 3583) 9:=l4 Zd
lemma q1q:J 13962104832 (B 3839) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(26,27),(27,30),(30,25),(27,18),(26,15),(25,14),(20,21),(18,12),(18,19),(15,32),(14,33),(12,31)] (a2 (b3 p8)) e0
lemma q1r:J 13958697792 (B 3839) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(25,27),(27,30),(30,26),(27,15),(26,14),(25,12),(9,8),(9,6),(15,31),(14,33),(12,32),(9,19),(8,21),(6,20)] (a3 (b4 p8)) e0
lemma Dz:J 13962105664 (B 3835) 8:=a7 pO (G (b6 (a2 (b4 p8)) q1q) (G (b6 (a3 (a9 p8)) q1r) Z)) uX
lemma q1s:J 13962104832 (B 3955) 8:=a7 pP Z uY
lemma Ea:J 15267323904 (B 3963) 6:=a7 pQ (G (a6 3963 (a5 H6)) Z) uZ
lemma q1t:J 7633661952 (B 3963) 6:=a1 (M':=15267323904) (A':=(B 3963)) [(30,33),(24,27),(12,15)] (a2 (a9 p8)) Ea
lemma q1u:J 187478016 (B 3967) 5:=a1 (M':=2929344) (A':=(B 3583)) [(18,21),(21,19),(21,6),(19,9),(18,7),(12,15),(12,13),(9,27),(7,25),(6,24)] (a3 (b2 p9)) z7
lemma q1v:J 184595136 (B 3967) 5:=a1 (M':=2929344) (A':=(B 3583)) [(19,21),(21,27),(19,25),(18,24),(13,15),(7,9)] (a2 (b2 p9)) z7
lemma q1w:J 187478720 (B 3963) 7:=a7 pR (G (b6 (a3 (b3 p9)) q1u) (G (b6 (a2 (b3 p9)) q1v) Z)) vA
lemma q1x:J 7516221888 (B 3963) 5:=a7 pS (G (a6 3963 (a5 Dr)) Z) vB
lemma q1y:J 15036112896 (B 3963) 5:=a1 (M':=7516221888) (A':=(B 3963)) [(30,33),(6,12),(12,21),(8,20),(7,19),(6,15)] (a3 (b4 p9)) q1x
lemma q1z:J 7518056448 F 4:=a1 (M':=58254) (A':=F) [(3,14),(3,13),(2,15),(15,32),(14,8),(13,7),(1,9),(9,31),(8,30),(7,20),(3,19),(2,18),(1,12)] (a2 (b4 p9)) G3
lemma q1A:J 16110120960 (B 3963) 7:=a7 pT (G q1y (G (a6 3963 (a5 q1z)) Z)) vC
lemma q1B:J 16106189760 (B 3963) 7:=a1 (M':=16110120960) (A':=(B 3963)) [(30,33),(9,6),(12,15),(9,18),(8,20),(7,19),(6,21)] (a3 (a9 p9)) q1A
lemma q1C:J 11995710144 (B 3967) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(30,26),(27,31),(26,24),(25,33),(24,32),(7,9),(6,8)] (a2 (a9 p9)) k8
lemma q1D:J 11998593024 (B 3967) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(26,30),(26,27),(30,25),(27,32),(26,24),(25,33),(24,31),(8,9),(9,21),(8,19),(7,18)] (a3 (b2 q0)) k8
lemma q1E:J 3272343744 F 4:=a1 (M':=1950) (A':=F) [(4,2),(2,7),(2,1),(10,31),(7,30),(8,25),(7,9),(1,3),(4,24),(3,19),(2,18),(1,6)] (a2 (b2 q0)) C4
lemma q1F:J 10907812480 F 4:=a1 (M':=1950) (A':=F) [(4,10),(4,2),(2,8),(2,3),(10,33),(9,1),(8,31),(4,27),(3,25),(2,21),(1,19)] (a3 (b3 q0)) C4
lemma v3:J 11998593728 (B 3967) 8:=a7 pU (G q1C (G q1D (G (a6 3967 (a5 A3)) (G (a6 3967 (a5 q1E)) (G (a6 3967 (a5 q1F)) Z))))) vD
lemma Eb:J 7633662400 (B 4027) 8:=a1 (M':=15270993920) (A':=(B 3579)) [(30,33),(24,27),(12,6),(12,15),(8,20),(7,19),(6,21)] (a2 (b3 q0)) Dx
lemma q1G:J 16361718720 (B 4031) 9:=a1 (M':=16361718720) (A':=(B 3583)) [(30,33),(24,27),(9,18),(8,20),(7,19),(6,21)] (a3 (b4 q0)) H0
lemma q1H:J 11995710144 (B 4079) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(30,32),(30,26),(26,9),(26,24),(8,33),(24,27),(9,7),(8,6),(7,31),(6,25)] (a2 (b4 q0)) k8
lemma Ec:J 11998593024 (B 4079) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(30,32),(30,8),(26,24),(24,33),(24,9),(9,25),(8,31),(9,21),(8,19),(7,18)] (a3 (a9 q0)) k8
lemma H1:J 11998593728 (B 4079) 8:=a7 pV (G q1H (G Ec (G (a6 4079 (a5 A3)) Z))) vE
lemma Ed:J 187478016 (B 4087) 5:=a1 (M':=2929344) (A':=(B 3583)) [(6,12),(18,9),(18,15),(15,19),(12,7),(12,13),(9,27),(7,25),(6,24)] (a2 (a9 q0)) z7
lemma Ee:J 16361717760 F 7:=a1 (M':=251659215) (A':=F) [(26,24),(26,27),(27,25),(27,2),(26,0),(25,3),(24,1),(3,8),(2,6),(1,9),(0,7),(9,33),(8,32),(7,31),(6,30),(3,21),(2,20),(1,19),(0,18)] (a3 (b2 q1)) z5
lemma q1I:J 7518028224 (B 4087) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(30,13),(30,14),(15,18),(13,33),(14,31),(18,32),(15,8),(14,7),(13,6),(8,21),(7,19),(6,20)] (a2 (b2 q1)) j5
lemma q1J:J 11814044352 (B 4087) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(30,20),(21,33),(20,18),(19,31),(18,32),(7,6),(9,15),(7,13),(6,14)] (a3 (b3 q1)) j5
lemma q1K:J 13962052416 (B 4087) 5:=a1 (M':=13962052416) (A':=(B 3583)) [(30,6),(6,33),(6,21),(18,9),(9,32),(6,20),(6,8)] (a2 (b3 q1)) z9
lemma q1L:J 15270936576 F 5:=a1 (M':=54093) (A':=F) [(14,12),(12,15),(2,0),(2,3),(3,8),(2,6),(0,9),(15,33),(14,32),(12,31),(9,27),(8,26),(6,25),(3,21),(2,20),(0,19)] (a3 (b4 q1)) e8
lemma Ef:J 16357786560 F 7:=a1 (M':=251659215) (A':=F) [(27,1),(26,0),(25,3),(24,2),(7,9),(6,8),(3,33),(2,32),(1,31),(0,30)] (a2 (b4 q1)) z5
lemma q1M:J 11814044352 (B 4093) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(20,30),(30,19),(30,21),(21,14),(20,18),(19,13),(18,15),(15,9),(14,7),(13,6),(9,32),(7,31),(6,33)] (a3 (a9 q1)) j5
lemma q1N:J 184595136 (B 4093) 5:=a1 (M':=2929344) (A':=(B 3583)) [(12,6),(6,27),(12,25),(18,24),(13,7),(12,19),(7,15),(7,9),(6,21)] (a2 (a9 q1)) z7
lemma q1O:J 7633633728 F 5:=a1 (M':=54093) (A':=F) [(12,15),(12,14),(15,32),(14,31),(12,30),(0,26),(0,9),(6,8),(3,25),(2,24),(0,7)] (a3 (b2 q2)) e8
lemma q1P:J 13962052416 (B 4093) 5:=a1 (M':=13962052416) (A':=(B 3583)) [(20,30),(8,33),(6,21)] (a2 (b2 q2)) z9
lemma q1Q:J 14176748352 F 5:=a1 (M':=54093) (A':=F) [(3,15),(2,14),(0,12),(15,33),(14,32),(12,30),(3,27),(2,26),(0,24)] (a3 (b3 q2)) e8
lemma q1R:J 15036056448 (B 4093) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(20,21),(15,9),(14,8),(13,7),(9,32),(8,33),(7,31)] (a2 (b3 q2)) j5
lemma Eg:J 13962105664 (B 4091) 7:=a1 (M':=13962105664) (A':=(B 3963)) [] (a3 (b4 q2)) Db
lemma q1S:J 16357848000 F 8:=a1 (M':=251720655) (A':=F) [(3,33),(2,32),(1,31),(0,30)] (a2 (b4 q2)) G5
lemma q1T:J 16361779200 F 8:=a1 (M':=251720655) (A':=F) [(24,27),(3,6),(2,8),(1,7),(0,9),(12,15),(9,33),(8,32),(7,31),(6,30),(3,21),(2,20),(1,19),(0,18)] (a3 (a9 q2)) G5
lemma Eh:J 7516221888 (B 4091) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(30,14),(15,12),(15,8),(15,6),(14,33),(13,31),(12,32),(8,21),(7,19),(6,20)] (a2 (a9 q2)) j5
lemma Ei:J 15267323904 F 5:=a1 (M':=184550091) (A':=F) [(25,24),(25,27),(27,1),(1,0),(25,3),(24,33),(3,7),(1,6),(0,9),(9,32),(7,31),(6,26),(3,15),(1,14),(0,13)] (a3 (b2 q3)) j6
lemma Ej:J 11998638080 F 6:=a1 (M':=184595147) (A':=F) [(24,27),(3,6),(1,7),(0,9),(12,15),(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] (a2 (b2 q3)) x4
lemma Ek:J 15036112896 (B 4091) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(20,21),(15,32),(14,33),(13,31)] (a3 (b3 q3)) j5
lemma q1U:J 16110121920 (B 4091) 8:=a7 pW (G Eg (G Eh (G Ek Z))) vF
lemma El:J 7633661952 F 5:=a1 (M':=184550091) (A':=F) [(24,27),(27,32),(25,0),(25,3),(24,1),(3,6),(1,9),(0,7),(9,31),(7,30),(6,26),(3,14),(1,13),(0,12)] (a2 (b3 q3)) j6
lemma q1V:J 11995755200 F 6:=a1 (M':=184595147) (A':=F) [(3,33),(1,31),(0,30)] (a3 (b4 q3)) x4
lemma q1W:J 16110120960 F 6:=a1 (M':=62415) (A':=F) [(3,6),(2,8),(1,7),(0,9),(12,15),(9,33),(8,32),(7,31),(6,30),(3,21),(2,20),(1,19),(0,18)] (a2 (b4 q3)) x5
lemma Ze:U 16361780160 (B 3579) 10 []:=c1 fN (G Dx Z) Vb
lemma Zf:U 16361780160 (B 3583) 10 [258048]:=c1 fO (G H0 Z) Vc
lemma Zg:U 16361780160 (B 3583) 10 []:=c6 258048 (a3 (a9 q3)) Ze Zf
lemma Zh:U 16361780160 (B 3835) 10 [8726282760]:=c1 fP (G Dz Z) Vd
lemma Zi:U 16361780160 (B 3839) 10 [258048,8726282760]:=c1 fQ (G v0 Z) Ve
lemma Zj:U 16361780160 (B 3839) 10 [8726282760]:=c6 258048 (a2 (a9 q3)) Zh Zi
lemma Zk:U 16361780160 (B 3955) 10 [4363141380,8726282760]:=c1 fR (G q1s Z) Vf
lemma Zl:U 16361780160 (B 3963) 10 [16515072,4363141380,8726282760]:=c1 fS (G q1t (G q1w (G q1B (G Ea Z)))) Vg
lemma Zm:U 16361780160 (B 3963) 10 [4363141380,8726282760]:=c6 16515072 (a3 (b2 q4)) Zk Zl
lemma Zn:U 16361780160 (B 3967) 10 [258048,4363141380,8726282760]:=c1 fT (G v3 Z) Vh
lemma Oe:U 16361780160 (B 3967) 10 [4363141380,8726282760]:=c6 258048 (a2 (b2 q4)) Zm Zn
lemma Of:U 16361780160 (B 4027) 10 [2181570690,4363141380,8726282760]:=c1 Rc (G Eb Z) Mk
lemma Og:U 16361780160 (B 4031) 10 [258048,2181570690,4363141380,8726282760]:=c1 Rd (G q1G Z) Ml
lemma Oh:U 16361780160 (B 4031) 10 [2181570690,4363141380,8726282760]:=c6 258048 (a3 (b3 q4)) Of Og
lemma Oi:U 16361780160 (B 4063) 10 [1090785345,2181570690,4363141380,8726282760]:=c1 Re (G n0 Z) Mm
lemma Oj:U 16361780160 (B 4079) 10 [67645734912,1090785345,2181570690,4363141380,8726282760]:=c1 Rf (G H1 Z) Mn
lemma Ok:U 16361780160 (B 4083) 10 [1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c1 Rg (G (b6 (a2 (b3 q4)) Ed) Z) Mo
lemma Ol:U 16361780160 (B 4087) 10 [258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c1 Rh (G (a6 4087 (a5 Ee)) (G q1I (G q1J (G q1K (G (a6 4087 (a5 A4)) (G (a6 4087 (a5 q1L)) (G (a6 4087 (a5 Dy)) (G (a6 4087 (a5 C6)) (G (a6 4087 (a5 G6)) (G Ed Z)))))))))) Mp
lemma Om:U 16361780160 (B 4087) 10 [1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c6 258048 (a3 (b4 q4)) Ok Ol
lemma On:U 16361780160 (B 4089) 10 [16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c1 Ri (G Ds Z) Mq
lemma Oo:U 16361780160 (B 4093) 10 [258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c1 Rj (G (a6 4093 (a5 Ef)) (G q1M (G q1N (G (a6 4093 (a5 C1)) (G (a6 4093 (a5 q1O)) (G q1P (G (a6 4093 (a5 C5)) (G (a6 4093 (a5 q1Q)) (G q1R (G (a6 4093 (a5 A4)) Z)))))))))) Mr
lemma Op:U 16361780160 (B 4093) 10 [16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c6 258048 (a2 (b4 q4)) On Oo
lemma Oq:U 16361780160 (B 4091) 10 [4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c1 Rk (G Eg (G (a6 4091 (a5 q1S)) (G (a6 4091 (a5 q1T)) (G Eh (G (a6 4091 (a5 Ei)) (G (a6 4091 (a5 Ej)) (G (a6 4091 (a5 A4)) (G q1U (G (a6 4091 (a5 G6)) (G (a6 4091 (a5 C1)) (G Ek (G (a6 4091 (a5 El)) (G (a6 4091 (a5 q1V)) Z))))))))))))) Ms
lemma Os:U 16361780160 F 10 [258048,4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c1 Rl (G Ee (G Ef (G A3 (G Ei (G C5 (G C1 (G El (G A4 (G q1W (G Ej Z)))))))))) Mt
lemma Ot:U 16361780160 F 10 [4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c6 258048 (a3 (a9 q4)) Oq Os
lemma Ou:U 16361780160 F 10 [16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c6 4032 (a2 (a9 q4)) Op Ot
lemma Ov:U 16361780160 F 10 [1056964608,67645734912,1090785345,2181570690,4363141380,8726282760]:=c6 16515072 (a3 (b2 q5)) Om Ou
lemma Ow:U 16361780160 F 10 [67645734912,1090785345,2181570690,4363141380,8726282760]:=c6 1056964608 (a2 (b2 q5)) Oj Ov
lemma Ox:U 16361780160 F 10 [1090785345,2181570690,4363141380,8726282760]:=c6 67645734912 (a3 (b3 q5)) Oi Ow
lemma Oy:U 16361780160 F 10 [2181570690,4363141380,8726282760]:=c6 1090785345 (a2 (b3 q5)) Oh Ox
lemma Oz:U 16361780160 F 10 [4363141380,8726282760]:=c6 2181570690 (a3 (b4 q5)) Oe Oy
lemma Pa:U 16361780160 F 10 [8726282760]:=c6 4363141380 (a2 (b4 q5)) Zj Oz
lemma Pb:U 16361780160 F 10 []:=c6 8726282760 (a3 (a9 q5)) Zg Pa
lemma i9:J 16361780160 F 10:=l4 Pb
lemma q1X:J 13958697792 (B 4063) 6:=a1 (M':=15270936576) (A':=(B 3583)) [(27,30),(30,21),(27,15),(14,12),(21,9),(12,8),(12,6),(15,31),(14,25),(12,19),(9,32),(8,26),(6,20)] (a2 (a9 q5)) e0
lemma q1Y:J 7516221888 (B 4063) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(30,33),(12,6),(12,15),(8,20),(7,19),(6,21)] (a3 (b2 q6)) j5
lemma q1Z:J 3271569408 F 3:=a1 (M':=910) (A':=F) [(3,8),(3,2),(2,7),(9,31),(8,30),(7,25),(3,24),(2,13),(1,12)] (a2 (b2 q6)) n1
lemma Em:J 11995754496 (B 3967) 5:=a7 pX (G (a6 3967 (a5 q1Z)) Z) vG
lemma q20:J 15032443776 (B 4063) 5:=a1 (M':=11995754496) (A':=(B 3967)) [(25,31),(31,13),(25,32),(13,14),(25,9),(9,8),(13,27),(14,33),(13,15),(9,24),(8,30),(7,12)] (a3 (b3 q6)) Em
lemma C8:J 16106189760 (B 4063) 7:=a7 pY (G q1X (G q1Y (G q20 Z))) vH
lemma q21:J 16110120960 (B 4063) 7:=a1 (M':=16106189760) (A':=(B 4063)) [(30,33),(6,9),(12,15),(9,21),(8,20),(7,19),(6,18)] (a2 (b3 q6)) C8
lemma q22:J 7635468288 (B 4063) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(30,33),(27,24),(9,8),(24,32),(9,25),(8,7),(7,31),(9,20),(8,19),(7,18)] (a3 (b4 q6)) k8
lemma En:J 7633661952 (B 4063) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(30,33),(27,24),(9,8),(24,32),(9,25),(8,7),(7,31),(9,14),(8,13),(7,12)] (a2 (b4 q6)) k8
lemma q23:J 15267323904 (B 4063) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(27,32),(9,31),(8,25),(9,15),(8,14),(7,13)] (a3 (a9 q6)) k8
lemma q24:J 16361779200 (B 2015) 9:=a7 pZ (G (b6 (a2 (a9 q6)) q21) (G (b6 (a2 (a9 m4)) I4) (G (b6 (a3 (b2 m2)) q22) (G (b6 (a2 (b2 m2)) En) (G (b6 (a3 (b3 m2)) q23) (G (a6 2015 (a5 C6)) Z)))))) vI
lemma q25:J 255651855 (B 4062) 9:=a1 (M':=16361779200) (A':=(B 2015)) [(3,33),(2,32),(1,31),(0,30)] (a2 (b3 m2)) q24
lemma Eo:J 62415 (B 4094) 7:=a1 (M':=16106189760) (A':=(B 4063)) [(3,33),(2,32),(1,31),(0,30)] (a3 (b4 m2)) C8
lemma q26:J 3993615 (B 4094) 7:=a1 (M':=16106189760) (A':=(B 4063)) [(21,6),(20,8),(19,7),(18,9),(12,15),(9,3),(8,2),(7,1),(6,0),(3,30),(2,32),(1,31),(0,33)] (a2 (b4 m2)) C8
lemma q27:J 1835463 (B 4094) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(18,8),(8,7),(8,14),(7,13),(18,15),(15,2),(14,1),(13,0),(8,20),(7,19),(6,21),(2,32),(1,31),(0,33)] (a3 (a9 m2)) j5
lemma q28:J 3670926 (B 4094) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(9,3),(8,2),(7,1),(9,15),(8,14),(7,13),(3,33),(2,32),(1,31)] (a2 (a9 m2)) j5
lemma q2a:J 29127 (B 4094) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(8,2),(7,1),(12,0),(12,15),(8,20),(7,19),(6,21),(2,32),(1,31),(0,33)] (a3 (b2 q7)) j5
lemma q2b:J 3727374 (B 4094) 5:=a1 (M':=15036112896) (A':=(B 4063)) [(3,33),(2,32),(1,31)] (a2 (b2 q7)) j5
lemma Ep:J 3994575 (B 4062) 9:=a7 qA (G G9 (G (b6 (a3 (b3 q7)) Eo) (G (b6 (a2 (b3 q7)) q26) (G (b6 (a3 (b4 q7)) q27) (G (b6 (a2 (b4 q7)) q28) (G (b6 (a3 (a9 q7)) q2a) (G (b6 (a2 (a9 q7)) q2b) Z))))))) vJ
lemma q2c:J 24702185472 (B 2015) 7:=a1 (M':=16106189760) (A':=(B 4063)) [(30,34),(30,33),(8,7),(7,9),(6,12),(12,22),(12,15),(9,20),(8,19),(7,18),(6,16)] (a3 (b2 q8)) C8
lemma q2d:J 29451091968 (B 2031) 7:=a7 qB (G (b6 (a2 (b2 q8)) Ec) Z) vK
lemma q2e:J 25087967232 (B 2015) 7:=a1 (M':=29451091968) (A':=(B 2031)) [(32,27),(28,34),(27,26),(26,33),(25,30),(24,31),(20,21),(18,19)] (a3 (b3 q8)) q2d
lemma q2f:J 7518056448 (B 4063) 5:=a1 (M':=11995754496) (A':=(B 3967)) [(32,31),(31,13),(13,20),(25,19),(13,18),(20,33),(19,15),(18,27),(15,14),(14,30),(13,12),(12,24)] (a2 (b3 q8)) Em
lemma q2g:J 25088061440 (B 2015) 9:=a7 qC (G q2c (G q2e (G Gz (G (b6 (a2 (b2 m2)) En) (G (b6 (a3 (b4 q8)) q2f) Z))))) vL
lemma q2h:J 50164067200 (B 4062) 9:=a1 (M':=25088061440) (A':=(B 2015)) [(34,35),(30,33),(28,29),(24,27),(17,15),(15,11),(17,16),(16,8),(15,12),(12,7),(11,22),(9,18),(8,20),(7,19)] (a2 (b4 q8)) q2g
lemma q2i:J 6125015 (B 4062) 9:=a1 (M':=3994575) (A':=(B 4062)) [(21,22),(15,16),(9,10),(3,4)] (a3 (a9 q8)) Ep
lemma q2j:J 392000983 (B 4062) 10:=a7 qD (G q2i Z) vM
lemma q2k:J 119275527 (B 4094) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(24,20),(20,19),(20,18),(20,8),(24,32),(20,25),(19,7),(18,31),(8,2),(8,1),(7,0),(2,27),(1,9),(0,33)] (a2 (a9 q8)) k8
lemma q2l:J 234881934 (B 4094) 6:=a1 (M':=15267267456) (A':=(B 3583)) [(2,32),(1,31),(8,25),(3,33),(2,27),(1,9)] (a3 (b2 q9)) k8
lemma iS:U 68719476735 (B 2014) 13 (B 2014):=c4 bU (G q5f Z) gC
lemma iT:U 68719476735 (B 2015) 13 (B 2015):=c4 bV (G (b6 (a2 (b2 q9)) G7) Z) gD
lemma iU:U 68719476735 (B 2031) 13 (B 2031):=c4 bW (G H9 Z) gE
lemma iV:U 68719476735 (B 2039) 13 (B 2039):=c4 bX (G Gs Z) gF
lemma iW:U 68719476735 (B 2043) 13 (B 2043):=c4 bY (G (b6 (a3 (b3 q9)) G7) Z) gG
lemma iX:U 68719476735 (B 2045) 13 (B 2045):=c4 bZ (G Gq Z) gH
lemma iY:U 68719476735 (B 2046) 13 (B 2046):=c4 cA (G Gd Z) gI
lemma iZ:U 68719476735 (B 2047) 13 (B 2047):=c4 cB (G G7 Z) gJ
lemma jA:U 68719476735 (B 3038) 13 (B 3038):=c4 cC (G (b6 (a2 (b3 q9)) z6) Z) gK
lemma jB:U 68719476735 (B 3039) 13 (B 3039):=c4 cD (G (b6 (a3 (b4 q9)) C7) Z) gL
lemma jC:U 68719476735 (B 3055) 13 (B 3055):=c4 cE (G (b6 (a2 (b4 q9)) C7) Z) gM
lemma jD:U 68719476735 (B 3063) 13 (B 3063):=c4 cF (G (b6 (a3 (a9 q9)) C7) Z) gN
lemma jE:U 68719476735 (B 3067) 13 (B 3067):=c4 cG (G q1g Z) gO
lemma jF:U 68719476735 (B 3069) 13 (B 3069):=c4 cH (G (b6 (a2 (a9 q9)) C7) Z) gP
lemma jG:U 68719476735 (B 3070) 13 (B 3070):=c4 cI (G (b6 (a2 (a9 l9)) v2) Z) gQ
lemma jH:U 68719476735 (B 3071) 13 (B 3071):=c4 cJ (G q1h Z) gR
lemma jI:U 68719476735 (B 3550) 13 (B 3550):=c4 cK (G (b6 (a3 (b2 r3)) z6) Z) gS
lemma jJ:U 68719476735 (B 3551) 13 (B 3551):=c4 cL (G (b6 (a2 (a9 m1)) n0) Z) gT
lemma jK:U 68719476735 (B 3567) 13 (B 3567):=c4 cM (G (a6 3567 (a5 i9)) Z) gU
lemma jL:U 68719476735 (B 3575) 13 (B 3575):=c4 cN (G (a6 3575 (a5 i9)) Z) gV
lemma jM:U 68719476735 (B 3579) 13 (B 3579):=c4 cO (G (a6 3579 (a5 i9)) Z) gW
lemma jN:U 68719476735 (B 3581) 13 (B 3581):=c4 cP (G (a6 3581 (a5 i9)) Z) gX
lemma jO:U 68719476735 (B 3582) 13 (B 3582):=c4 cQ (G (b6 (a2 (b2 r3)) v2) Z) gY
lemma jP:U 68719476735 (B 3583) 13 (B 3583):=c4 cR (G H0 Z) gZ
lemma jQ:U 68719476735 (B 3806) 13 (B 3806):=c4 cS (G (b6 (a3 (b3 r3)) z6) Z) hB
lemma jR:U 68719476735 (B 3807) 13 (B 3807):=c4 cT (G (b6 (a2 (b3 r3)) v0) Z) hC
lemma jS:U 68719476735 (B 3823) 13 (B 3823):=c4 cU (G (b6 (a3 (b4 r3)) v0) Z) hE
lemma jT:U 68719476735 (B 3831) 13 (B 3831):=c4 cV (G (b6 (a2 (b4 r3)) v0) Z) hG
lemma jU:U 68719476735 (B 3835) 13 (B 3835):=c4 cW (G Dz Z) hH
lemma jV:U 68719476735 (B 3837) 13 (B 3837):=c4 cX (G (b6 (a3 (a9 r3)) v0) Z) hI
lemma jW:U 68719476735 (B 3838) 13 (B 3838):=c4 cY (G (b6 (a2 (a9 r3)) v2) Z) hJ
lemma jX:U 68719476735 (B 3839) 13 (B 3839):=c4 cZ (G v0 Z) hO
lemma jY:U 68719476735 (B 3934) 13 (B 3934):=c4 dA (G (b6 (a3 (b2 r4)) v3) (G (b6 (a2 (b2 r4)) q25) (G (b6 (a3 (b3 r4)) Ep) (G (b6 (a2 (b3 r4)) q2h) (G (b6 (a3 (b4 r4)) q2j) Z))))) hQ
lemma jZ:U 68719476735 (B 3935) 13 (B 3935):=c4 dB (G (b6 (a2 (b4 r4)) v3) Z) hU
lemma kA:U 68719476735 (B 3951) 13 (B 3951):=c4 dC (G (b6 (a3 (a9 r4)) v3) Z) hV
lemma kB:U 68719476735 (B 3959) 13 (B 3959):=c4 dD (G (b6 (a2 (a9 r4)) v3) Z) hW
lemma kC:U 68719476735 (B 3963) 13 (B 3963):=c4 dE (G (a6 3963 (a5 i9)) Z) hX
lemma kD:U 68719476735 (B 3965) 13 (B 3965):=c4 dF (G (b6 (a3 (b2 r5)) v3) Z) hY
lemma kE:U 68719476735 (B 3966) 13 (B 3966):=c4 dG (G (b6 (a2 (b2 r5)) q2k) (G (b6 (a3 (b3 r5)) v3) (G (b6 (a2 (b3 r5)) q2l) (G (b6 (a3 (b4 r5)) Eo) Z)))) hZ
lemma kF:U 68719476735 (B 3967) 13 (B 3967):=c4 dH (G (a6 3967 (a5 i9)) Z) iA
lemma kG:U 68719476735 (B 3998) 13 (B 3998):=c4 dI (G (b6 (a2 (b4 r5)) z6) Z) iB
lemma kH:U 68719476735 (B 3999) 13 (B 3999):=c4 dJ (G (b6 (a3 (a9 r5)) n0) Z) iC
lemma kI:U 68719476735 (B 4015) 13 (B 4015):=c4 dK (G (b6 (a2 (a9 r5)) H1) Z) iD
lemma kJ:U 68719476735 (B 4023) 13 (B 4023):=c4 dL (G (a6 4023 (a5 i9)) Z) iE
lemma kK:U 68719476735 (B 4027) 13 (B 4027):=c4 dM (G Eb Z) iF
lemma kL:U 68719476735 (B 4029) 13 (B 4029):=c4 dN (G (a6 4029 (a5 i9)) Z) iG
lemma kM:U 68719476735 (B 4030) 13 (B 4030):=c4 dO (G (b6 Mi v2) Z) iH
lemma kN:U 68719476735 (B 4031) 13 (B 4031):=c4 dP (G (a6 4031 (a5 i9)) Z) iI
lemma kO:U 68719476735 (B 4062) 13 (B 4062):=c4 dQ (G z6 Z) iJ
lemma kP:U 68719476735 (B 4063) 13 (B 4063):=c4 dR (G n0 Z) iK
lemma kQ:U 68719476735 (B 4079) 13 (B 4079):=c4 dS (G H1 Z) iL
lemma kR:U 68719476735 (B 4087) 13 (B 4087):=c4 dT (G (a6 4087 (a5 i9)) Z) iM
lemma kS:U 68719476735 (B 4091) 13 (B 4091):=c4 dU (G (a6 4091 (a5 i9)) Z) iN
lemma kT:U 68719476735 (B 4093) 13 (B 4093):=c4 dV (G (a6 4093 (a5 i9)) Z) iO
lemma kU:U 68719476735 (B 4094) 13 (B 4094):=c4 dW (G v2 Z) iP
lemma kV:U 68719476735 (B 4095) 13 (B 4095):=c4 dX (G i9 Z) iQ
abbrev O6:List ℕ:=[2014,2015,2031,2039,2043,2045,2046,2047,3038,3039,3055,3063,3067,3069,3070,3071,3550,3551,3567,3575,3579,3581,3582,3583,3806,3807,3823,3831,3835,3837,3838,3839,3934,3935,3951,3959,3963,3965,3966,3967,3998,3999,4015,4023,4027,4029,4030,4031,4062,4063,4079,4087,4091,4093,4094,4095]
abbrev Ln:List E:=T 68719476735 6594475654 [] F
abbrev Kn:List (List E):=Ln.sublists.filter (fun l=>b8 68719476735 [] l&&V 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jl:Kn.all (fun l=>O6.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Hp {m:ℕ} (h:U 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬i6 (c3 68719476735) (d6 68719476735) 6594475654 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Im x (L3 F m x hx)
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
theorem Kb
  (every:∀ m ∈ O6,U 68719476735 (B m) 13 (B m)):B2 68719476735 13:=by
 apply a5
 apply l4
 have chk:X 68719476735 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Jh (E1 (A:=F) chk) Z
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Jl l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Hp (every m hm) zs hz hp
lemma Jy:B2 68719476735 13:=Kb (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iS (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iT (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iU (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iV (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iW (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iX (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iY (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) iZ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jA (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jB (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jC (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jD (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jE (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jF (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jG (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jH (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jI (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jJ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jK (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jL (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jM (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jN (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jO (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jP (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jQ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jR (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jS (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jT (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jU (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jV (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jW (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jX (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jY (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) jZ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kA (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kB (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kC (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kD (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kE (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kF (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kG (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kH (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kI (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kJ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kK (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kL (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kM (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kN (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kO (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kP (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kQ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kR (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kS (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kT (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kU (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) kV Z))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,F7 g) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6594475654:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e2 d4 (H3 d4) (d2 m6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Md i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d2 m6 i=0
      . exact Or.inl hx0
      . by_cases hx1:d2 m6 i=d4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Jz U1 (Nat.le_of_not_lt h))
 have hfin:d2 (z4 C.gates m6) C.output=e3:=by
  rw [← Mc,d2,Kk,List.map_map]
  congr 1;unfold m6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=M0 (Le C.gates hF E0.1 E0.2.1 12 m6 (H3 d4) U1 fU hinv C.output hfin) hs
 rw [← E0.2.2] at hb
 exact Jy hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem kX (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6594475654:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125333__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def F8:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[9,10]⟩,⟨.or,[5,6]⟩,⟨.or,[2,7]⟩,⟨.and,[1,12]⟩,⟨.or,[0,13]⟩,⟨.or,[14,15]⟩,⟨.or,[9,16]⟩,⟨.or,[4,8]⟩,⟨.not,[19]⟩,⟨.and,[17,20]⟩,⟨.and,[18,19]⟩,⟨.and,[3,6]⟩,⟨.or,[21,22]⟩,⟨.or,[23,24]⟩],25⟩
theorem kW:PEqualNP.MetaComplexity.FanInTwo F8:=by
 intro g hg
 simp only [F8,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125333__k14_aux
open PEqualNP.Outside.V_meta_125333__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125333__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6594475654 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6594475654 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨F8, kW, ?_, ?_, ?_⟩, fun C hb hrb hr => kX C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
