import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125451__k14_aux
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
def U1 (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def j1 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,U1 bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e3:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',j1 bop uop s z s'/\e3 zs s'
variable {bop uop goal}
theorem J4 {k n:ℕ} {av:Finset α} (h:e6 bop uop goal k av) (hle:k<=n) :
  e6 bop uop goal n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem z3 {k:ℕ} {av1 av2:Finset α} (h:e6 bop uop goal k av1) (hsub:av1 ⊆ av2) :
  e6 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem B7 {u:ℕ} {av0 av1 av2:Finset α}
  (h:e8 bop uop u av0 av1) (hsub:av2 ⊆ av1):e8 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem H9 {u m:ℕ} {av0 av:Finset α}
  (hr:e8 bop uop u av0 av) (hb:e6 bop uop goal m av) :
  e6 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using z3 hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem G6 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av) :
  e8 bop uop (u+1) av0 av:=Or.inl h
theorem H0 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av)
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
theorem H1 {u:ℕ} {av0 av:Finset α} (h:e8 bop uop u av0 av)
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
theorem Cm {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e8 bop uop u av0 s) (hs:j1 bop uop s z s') :
  e8 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B7 (H0 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact B7 (H1 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem H4 {k:ℕ} {av:Finset α} (h:e6 bop uop goal k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e3 bop uop goal zs s:=by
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
theorem Ca {zs:List α} {s:Finset α} (h:e3 bop uop goal zs s) :
  e6 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
  have hb:=ih htl
  have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,z3 hb hsub⟩)
  . exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,z3 hb hsub⟩)
theorem m5 {zs:List α} {s:Finset α} (h:e3 bop uop goal zs s) :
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
theorem Bv (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:e3 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem C0 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e3 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=m5 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def C8 (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,U1 bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i6:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',C8 bop uop ls s z s'/\i6 z zs s'
variable {bop uop goal}
theorem u0 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i6 bop uop goal ls zs s) :
  e3 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Cx {s0 s1 f3:Finset ℕ} {z1 z2:ℕ}
  (h1:j1 bop uop s0 z1 s1) (h2:j1 bop uop s1 z2 f3)
  (hnot:¬ C8 bop uop z1 s1 z2 f3) :
  (∃ s' ⊆ s0,j1 bop uop s' z1 f3) \/
  (z2 < z1/\∃ sm,j1 bop uop s0 z2 sm/\j1 bop uop sm z1 f3):=by
 rcases h1 with ⟨A1,g0,hok1,hz1_0,hs0,hs1⟩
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
 have hz1_nr1:z1 ∉ g0:=fun hm=>hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq:g0=A2 ∪ Q:=by
  ext x
  have hmem:x ∈ insert z1 g0<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 g0=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [hz1_nr1,hz1_nA2,hz1_nQ]
  . simpa [Finset.mem_insert,hx] using hmem
 by_cases hz2_0:z2 ∈ s0
 . left
   have hz2_nr1:z2 ∉ g0:=fun hm=>hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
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
def v2:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\v2 xs ys)
 | _,_=>False
lemma Bu (pfx:List ℕ) {xs ys:List ℕ} (h:v2 xs ys) :
  v2 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Db:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ v2 ys xs:=by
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
def g6 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,j1 bop uop s0 z sm/\g6 bop uop zs sm s
lemma Ck {p q:List ℕ} {s0 s1 f3:Finset ℕ}
  (h1:g6 bop uop p s0 s1) (h2:g6 bop uop q s1 f3) :
  g6 bop uop (p++q) s0 f3:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Cy {p:List ℕ} {s0 s1 f3:Finset ℕ} {z:ℕ}
  (h1:g6 bop uop p s0 s1) (h2:j1 bop uop s1 z f3) :
  g6 bop uop (p++[z]) s0 f3 :=
 Ck h1 ⟨f3,h2,rfl⟩
lemma Bl {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:g6 bop uop p s0 s1) (h2:e3 bop uop goal q s1) :
  e3 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Cf {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:g6 bop uop p s0 s) :
  e8 bop uop p.length av0 s:=by
 have h0:e8 bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 f3:Finset ℕ),
   e8 bop uop u av0 s1->g6 bop uop p s1 f3->e8 bop uop (u+p.length) av0 f3:=by
  intro p;induction p with
  | nil=>intro u s1 f3 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 f3 hr ⟨sm,hst,htr⟩
   have hr':=Cm hr hst
   have res:=ih (u+1) sm f3 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Cj {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e3 bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e3 bop uop goal ys s')->¬ v2 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   g6 bop uop pfx s0 s ->
   e3 bop uop goal sfx s ->
   i6 bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next,hst2,htr_tl⟩
  have hpor2:C8 bop uop (pfx.getLastD 0) s z2 s_next:=by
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
    have hsplit:∃ s_prev,g6 bop uop prev_rev.reverse s0 s_prev/\j1 bop uop s_prev z1 s:=by
     rw [hp] at hreach
     have go:∀ L s_cur,g6 bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,g6 bop uop L s_cur s_prev/\j1 bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold g6 at hr
       rcases hr with ⟨sm,hs1,hsm⟩
       unfold g6 at hsm;subst hsm
       exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm,j1 bop uop s_cur u sm/\g6 bop uop (us++[z1]) sm s at hr
       rcases hr with ⟨sm,hsu,htr_u⟩
       obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
       exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
    rcases Cx hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:e8 bop uop prev_rev.reverse.length av0 s' :=
       B7 (Cf hs0 hr_prev) hs'sub
      have htr_short:e3 bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:e6 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Ca htr_short
      have hb_all:e6 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       H9 hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=H4 hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:e3 bop uop goal ys s0 :=
       Bl hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:v2 ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact Bu prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':g6 bop uop (pfx++[z2]) s0 s_next:=Cy hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem Dc {k:ℕ} {av0:Finset ℕ} (h:e6 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,i6 bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=H4 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e3 bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e3 bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e3 bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Db t (fun xs=>∃ s ⊆ av0,e3 bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Cj hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem n1 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Ev {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ei {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem y7 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma K4 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma t4 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d7 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma z4 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma h9 (x:ℕ):a7 x 0=x % 64:=by rw [z4];simp
lemma h8 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [z4,z4,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m6 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w7 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma G2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [h9] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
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
  have h0:y % 64<=x % 64:=by simpa [h9] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [h8] using hle (l+1) (Nat.succ_lt_succ hl)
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
def g5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g5 L
def j5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j5 K rest
lemma t9:∀ (L x:ℕ),x < 64^L ->
  (x&&&g5 L=g5 L<->∀ l < L,32<=a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g5]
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
  unfold g5
  have hm:(32+64*g5 L) % 64=32:=by omega
  have hd:(32+64*g5 L)/64=g5 L:=by omega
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
lemma G5 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (j5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j5
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [h9];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [h8]
     have hdiv:((32+K - p.2)+64*j5 K rest)/64=j5 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma w2 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma D8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma D3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma De {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Df {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Di {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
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
def b5 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e1 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma K1 (M a b:ℕ):b5 M a b=b5 M b a:=by
 simp [b5,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma i0 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma i4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w6 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma G7 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e1 M' av (a&&&M')) (hb:e1 M' av (b&&&M'))
  (hz:z ∈ b5 M a b) :
  e1 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b5 M' a' b'):=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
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
     . rw [i4] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma G8 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e1 M' av (a&&&M')) (hz:z ∈ d5 M a) :
  e1 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d5 M' a'):=by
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
lemma i9 (M' w:ℕ):d2 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d2;simp
theorem Bn {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e3 (b5 M) (d5 M) target zs s ->
   (∀ w ∈ s,e1 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d2 M' w=true)).card<=zs.length /\
    e6 (b5 M') (d5 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d2 M' target=false:=by
   cases h:d2 M' target
   . rfl
   . rcases (i9 M' target).mp h with h0 | h1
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
  have hinv_rest:∀ w ∈ rest,e1 M' av (w&&&M'):=fun w hw =>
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
     rw [i9] at hfa hfb ⊢
     simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [i0]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [i4]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d2 M' a=true\/d2 M' b=true\/d2 M' z=true
    . have hz_in:e1 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i9 M' a).mp hfa with h0 | h1
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h0];left;simp
           . rw [i4,h0,Nat.zero_or];exact hb_inv
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [i4,h1,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i9 M' b).mp hfb with h0 | h1
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h0];left;simp
           . rw [i4,h0,Nat.or_zero];exact ha_inv
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [i0,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [i4,h1,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i9 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e1 M' av (w&&&M'):=fun w hw =>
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
      rcases G7 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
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
    have hflat_eq:d2 M' z=d2 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i9,i9,w6 hsub]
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
    . have hz_in:e1 M' av (z&&&M'):=by
       rcases (i9 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e1 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases G8 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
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
def m1:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m1 l
theorem C9 (l:List Bool) (i:ℕ):(m1 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m1]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m1,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m1];cases b
   . simp
   . simp;omega
def i8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m1 (pairs.map fun pq=>w.testBit pq.1)
def i7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m1 (pairs.map fun pq=>w.testBit pq.2)
lemma H7 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [i8,C9,H7]
lemma i2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [i7,C9,H7]
lemma Fn (pairs:List (ℕ×ℕ)) (a b:ℕ):i8 pairs (a&&&b)=i8 pairs a&&&i8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Hc (pairs:List (ℕ×ℕ)) (a b:ℕ):i8 pairs (a|||b)=i8 pairs a|||i8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Fc (pairs:List (ℕ×ℕ)) (a b:ℕ):i7 pairs (a&&&b)=i7 pairs a&&&i7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i2,i2,i2]
 split_ifs <;> simp
lemma Hb (pairs:List (ℕ×ℕ)) (a b:ℕ):i7 pairs (a|||b)=i7 pairs a|||i7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i2,i2,i2]
 split_ifs <;> simp
lemma Fo {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  i8 pairs (M^^^a)=(2^pairs.length - 1)^^^i8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Fd {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  i7 pairs (M^^^a)=(2^pairs.length - 1)^^^i7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i2,i2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def w8 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def D4 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def k3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>D4 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!D4 (p,q)).map fun q=>(p,q))
lemma C1 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ k3 M target cells<->pq ∈ w8 M target cells:=by
 simp only [k3,w8,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:D4 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma I3 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ k3 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [C1] at hpq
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
def g2 (w:E):Prop :=
 w.lo0=w.lo&&&a9/\w.hi0=w.hi&&&a9/\w.s00=w.s0&&&a9
lemma j7 (x y:ℕ):(x&&&a9)&&&(y&&&a9)=(x&&&y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
lemma j3 (x y:ℕ):(x&&&a9)|||(y&&&a9)=(x|||y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
lemma l7 (x y:ℕ):(x&&&a9)^^^(y&&&a9)=(x^^^y)&&&a9:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases a9.testBit r <;> rfl
structure J where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def b2 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def v9 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem j9 (n:ℕ) (f:ℕ->Bool):b2 n f=f n:=by cases n <;> rfl
theorem t1 {α:Type} (n:ℕ) (f:ℕ->α):v9 n f=f n:=by cases n <;> rfl
def e0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h5 (x y:Bool):e0 x y=(x||y):=by cases x <;> rfl
def i1 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def t0 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Fr (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only [d7]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Er (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):t0 ls a s=true:=by
 unfold t0;simp only [d7]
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
theorem r5 (d:Bool):a8 d []=0:=rfl
theorem j6 (d:Bool) (w:E) (ws:List E):a8 d (w::ws)=(d0 d w)|||a8 d ws:=rfl
theorem I8 (d:Bool) (l1 l2:List E):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [r5]
 | cons x xs ih=>simp [j6,ih,Nat.or_assoc]
theorem C6 (d:Bool) (ws:List E) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(d0 d w).testBit r):=by
 induction ws with
 | nil=>simp [r5]
 | cons w ws ih=>simp [j6,ih]
def u6 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun c3 sA=>Nat.beq (Nat.lor c3 sA) m60)
  (fun w tl ih =>
   v9 (Nat.land w.hi w.s1) (fun wA =>
   v9 (a8 true tl) (fun suf =>
   fun c3 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b2 (Nat.lor c3 w.s0) (fun g0 =>
      b2 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e0
          (Bool.rec (motive:=fun _=>Bool) false (ih g0 sA) (Nat.beq (Nat.lor (Nat.lor g0 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih g0 sA) (Nat.beq (Nat.lor (Nat.lor g0 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) m60))
        (Nat.beq g0 c3))))
     true (Nat.beq (Nat.lor c3 sA) m60))))
  ws
def u7 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (u6 m60 ws 0 0) true (Nat.beq (a8 false ws) m60)
def E4 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Hd (z:ℕ) (ws:List E):E4 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (E4 z xs) true (Nat.beq z x.tt)=_
  rw [d7,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def f7 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (E4 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem H8 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  f7 cell z ws=true:=by
 unfold f7;simp only [d7,Hd]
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
def m0 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem x2 (xs:List E):∀ acc k,m0 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change m0 xs (x::acc) k=_;rw [ih];simp
def g9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem J7 (target:ℕ) (ws:List E):g9 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g9];rfl
  | cons _ _=>simp [g9]
def j8 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e0 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e0 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def r8 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e0 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b2 (Nat.land a.tt b.tt) fun ab =>
     b2 (Nat.lor a.tt b.tt) fun aob =>
      e0 (Nat.beq a.tt target)
      (e0 (Nat.beq b.tt target)
      (e0 (Nat.beq ab target)
      (e0 (Nat.beq aob target)
      (e0 (Nat.beq ab ngoal)
      (e0 (Nat.beq aob ngoal)
       (b2 (Nat.xor cell a.tt) fun na =>
       b2 (Nat.xor cell b.tt) fun nb =>
        e0 (Nat.beq (Nat.land na b.tt) target)
        (e0 (Nat.beq (Nat.lor na b.tt) target)
        (e0 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b2 (Nat.land a.tt b.tt) fun ab =>
      b2 (Nat.lor a.tt b.tt) fun aob =>
       e0 (Nat.beq a.tt target)
       (e0 (Nat.beq b.tt target)
       (e0 (Nat.beq c.tt target)
       (e0 (Nat.beq (Nat.land ab c.tt) target)
       (e0 (Nat.beq (Nat.lor aob c.tt) target)
       (e0 (Nat.beq (Nat.lor ab c.tt) target)
       (e0 (Nat.beq (Nat.land aob c.tt) target)
       (e0 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (e0 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (e0 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def v6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem N6 (ws:List E):v6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v6 _+1=_+1;rw [ih]
def p5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (u7 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a8 false c) m60))
  chkT
def b6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def A5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def c8 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem n2 (ws:List E):b6 ws=a8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (b6 ws)=Nat.lor w.s0 (a8 false ws);rw [ih]
theorem K3 (ws:List E):A5 ws=a8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (A5 ws)=Nat.lor w.s1 (a8 true ws);rw [ih]
theorem D2 {ws:List E} (h:∀ w ∈ ws,g2 w) :
  c8 ws=b6 ws&&&a9:=by
 induction ws with
 | nil=>simp [c8,b6]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||c8 ws)=(w.s0|||b6 ws)&&&a9
  rw [hw.2.2,htl,j3]
def D0 (m60 m63:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 b2 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    b2 (Nat.xor zlo zhi) fun zs1 =>
    b2 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (m0 mid post fun m=>m0 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (b6 pre) (b6 mid)) (b6 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (c8 post)) zs00) m63)
def D1 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b2 (Nat.lor x y) fun zc =>
 b2 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (D0 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (f7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def k0 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (D1 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i1 ls a.tt b.tt tt)
def n0 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (k0 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (k0 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def u5 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (n0 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def H2 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b2 (Nat.xor zlo zhi) fun zs1 =>
 b2 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    b2 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     m0 mid post fun m=>m0 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (b6 post)) zs0) m60)
def H3 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b2 (Nat.lor x y) fun zc =>
 b2 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (H2 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (f7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (H3 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i1 ls a.tt b.tt tt)
def y8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (u3 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (u3 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def B8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (y8 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def N3 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b2 (Nat.xor zlo zhi) fun zs1 =>
 b2 (Nat.lor (Nat.lor pmCut (A5 post)) zs1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b2 (Nat.land zlo zs1) fun zs0 =>
   b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b2 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m0 mid post fun m=>m0 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  e0
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>p5 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e0
   (Bool.rec (motive:=fun _=>Bool) false
    (b2 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e0
   (Bool.rec (motive:=fun _=>Bool) false
    (b2 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b2 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>p5 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def N4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b2 (Nat.lor x y) fun zc =>
 b2 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (N3 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (f7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (N4 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i1 ls a.tt b.tt tt)
def A0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (v4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (v4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def D7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (A0 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def U2 (m60 m63 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a:E) (preCut:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 b2 (Nat.lor (Nat.lor preCut (A5 post)) a.s1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b2 (Nat.xor m60 a.lo) fun zlo =>
   b2 (Nat.xor m60 a.hi) fun zhi =>
   b2 (Nat.land a.hi a.s1) fun zs0 =>
   b2 (Nat.xor m63 a.lo0) fun zlo0 =>
   b2 (Nat.xor m63 a.hi0) fun zhi0 =>
   b2 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m0 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  e0
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b2 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>p5 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pza (nw::a::r))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))
def U3 (cell m60 m63 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 b2 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (U2 m60 m63 guard maxNext sz next a preCut pre post tt pz0)
    (f7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def B2 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E):Bool :=
 b2 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (U3 cell m60 m63 guard maxNext sz pz next ws a preCut pre post tt)
   (t0 ls a.tt tt)
def F2 (cell m60 m63 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (B2 cell m60 m63 guard maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def w9:ℕ:=1267650600228229401496703205375
def Bf {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma A6 {α:Type} (b:Bool) (f:Bool->α):Bf b f=f b:=by
 cases b <;> rfl
def t5 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b2 (v6 ws) fun sz =>
  b2 (Nat.succ nk) fun maxNext =>
   e0 (g9 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (e0 (D7 cell m60 guard maxNext sz ls pz next ws ws [] 0)
        (F2 cell m60 m63 guard maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (u5 cell m60 m63 guard ls pz next ws ws [] 0)
       (B8 cell m60 guard ls pz next ws ws [] 0)
       isSmall)
      (Nat.beq (b6 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def N (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 v9 (Nat.land m60 a9) fun m63 =>
  Bf (Nat.ble m60 w9) fun isSmall =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
    (fun _ _ ws=>g9 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
      (fun _ _ ws=>j8 target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
        (fun _ _ ws=>r8 cell target ngoal ws)
        (fun k2 _=>t5 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih)
        k1)
      k)
def f8 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def i5 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List J :=
 if chkT then (if Nat.beq (a8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if u7 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem J5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  p5 m60 chkT chkS next ls pz c=(i5 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold p5 i5;simp only [d7]
 cases chkT <;> cases chkS <;> cases Nat.beq (a8 false c) m60 <;> cases u7 m60 c <;> simp
def f2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List J :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f7 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a8 d post)) (if d then zs1 else zs0)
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
def g8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List J
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d0 d b
  let r:=f8 pre mid post
  f2 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  f2 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  g8 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d0 d a
  g8 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g1 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def r7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r post:List E):List J :=
 let tt:=Nat.xor cell a.tt
 if !t0 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f7 cell tt ws then [] else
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
  then i5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then i5 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def l9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::post,pre,preCut =>
  r7 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  l9 cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (d0 d a))
def h6 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=v6 st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a8 false st0.ws) m60 then g1 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  g1 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  l9 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma C7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem K0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  v4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f2 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold v4 N4 N3 f2 f8
 simp only [j9,d7,x2,h5,J5,K3,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i1 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f7 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C7,hd,Bool.and_assoc]
 . cases i1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f7 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          C7,hd,Bool.and_assoc]
theorem Ds (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   A0 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g8 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (A0 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (v4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (v4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d7,d7,ih,K0,K0]
  simp only [g8,d0,d7,List.any_append]
  cases (f2 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f8 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f2 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f8 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem J0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   D7 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g1 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (D7 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (A0 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d7,ih,Ds]
  simp only [g1,d0,d7,List.any_append]
  cases (g8 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Jt (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut:ℕ) (pre post:List E) :
  B2 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws a preCut pre post =
   (r7 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold B2 U3 U2 r7
 simp only [j9,d7,x2,h5,J5,K3,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases t0 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases f7 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,C7,hd,Bool.and_assoc]
theorem N9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   F2 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws rem pre preCut =
    (l9 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (F2 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut a.s1)) true
   (B2 cell m60 (Nat.land m60 a9) guard maxNext sz ls pz next ws a preCut pre post)=_
  rw [d7,ih,Jt]
  simp only [l9,d0,d7,List.any_append]
  cases (r7 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem H6 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) :
  k0 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (b6 pre) (b6 mid)) (f8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold k0 D1 D0 f2 f8
 simp only [j9,d7,x2,n2,i5,Bool.false_and]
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
theorem Cs (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut0,
   n0 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (b6 pre) (b6 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [n0] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (n0 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (k0 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (k0 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [d7,d7] at h
  simp only [g8,d0,d7,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact H6 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact H6 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (b6 pre) (b6 mid)) b.s0=Nat.lor (b6 pre) (b6 (b::mid)):=by
     change ((b6 pre|||b6 mid)|||b.s0)=(b6 pre|||(b.s0|||b6 mid))
     rw [Nat.or_assoc,Nat.or_comm (b6 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Ct (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   u5 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (b6 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [u5] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (u5 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (n0 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [d7] at h
  simp only [g1,d0,d7,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (b6 pre) (b6 [])=b6 pre:=by
     change b6 pre|||0=b6 pre;simp
    rw [← h0]
    exact Cs cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (b6 pre) a.s0=b6 (a::pre):=by
     change b6 pre|||a.s0=a.s0|||b6 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem G4 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pre mid post:List E) (isOr:Bool)
  (ha:g2 a) (hb:g2 b) (hpre:∀ w ∈ pre,g2 w) (hmid:∀ w ∈ mid,g2 w)
  (hpost:∀ w ∈ post,g2 w) :
  (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (b6 pre) (b6 mid)) (f8 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  k0 cell m60 (Nat.land m60 a9) guard ls pz next ws a b
   (Nat.lor (c8 pre) (c8 mid)) pre mid post isOr=true:=by
 unfold k0 D1 D0 f2 f8
 simp only [j9,d7,x2,n2,i5,Bool.false_and]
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
 have hpm0:Nat.lor (c8 pre) (c8 mid)=(Nat.lor (a8 false pre) (a8 false mid))&&&a9:=by
  change c8 pre|||c8 mid=(a8 false pre|||a8 false mid)&&&a9
  rw [D2 hpre,D2 hmid,n2,n2,j3]
 have hpost0:c8 post=a8 false post&&&a9:=by
  rw [D2 hpost,n2]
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
      rw [ha.1,hb.1,ha.2.1,hb.2.1,j7,j7,l7,j7]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (c8 pre) (c8 mid)) (c8 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 a9)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a8 false pre|||a8 false mid)&&&a9)|||(a8 false post&&&a9)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&a9)=m60&&&a9
      rw [j3,j3];exact congrArg (·&&&a9) hm60'
     have hp':i1 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':f7 cell (Nat.land a.tt b.tt) ws=true:=by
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
      rw [ha.1,hb.1,ha.2.1,hb.2.1,j3,j3,l7,j7]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (c8 pre) (c8 mid)) (c8 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 a9)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a8 false pre|||a8 false mid)&&&a9)|||(a8 false post&&&a9)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&a9)=m60&&&a9
      rw [j3,j3];exact congrArg (·&&&a9) hm60'
     have hp':i1 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by
      simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by
      simpa using hg
     have hf':f7 cell (Nat.lor a.tt b.tt) ws=true:=by
      simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Bq (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) (ha:g2 a) (hpre:∀ w ∈ pre,g2 w) :
  ∀ rem mid,(∀ w ∈ rem,g2 w)->(∀ w ∈ mid,g2 w) ->
   (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (b6 pre) (b6 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   n0 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre rem mid
    (Nat.lor (c8 pre) (c8 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g8] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:g2 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,g2 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g8,d0,d7,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (n0 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (c8 pre) (c8 mid)) b.s00)) true
    (k0 cell m60 (Nat.land m60 a9) guard ls pz next ws a b (Nat.lor (c8 pre) (c8 mid)) pre mid post true))
   true
   (k0 cell m60 (Nat.land m60 a9) guard ls pz next ws a b (Nat.lor (c8 pre) (c8 mid)) pre mid post false)=true
  rw [d7,d7]
  rcases h with (hf | ht) | hr
  . rw [G4 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [G4 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (b6 pre) (b6 mid)) b.s0=Nat.lor (b6 pre) (b6 (b::mid)):=by
     change ((b6 pre|||b6 mid)|||b.s0)=(b6 pre|||(b.s0|||b6 mid))
     rw [Nat.or_assoc,Nat.or_comm (b6 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (c8 pre) (c8 mid)) b.s00=Nat.lor (c8 pre) (c8 (b::mid)):=by
     change ((c8 pre|||c8 mid)|||b.s00)=(c8 pre|||(b.s00|||c8 mid))
     rw [Nat.or_assoc,Nat.or_comm (c8 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Br (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre,(∀ w ∈ rem,g2 w)->(∀ w ∈ pre,g2 w) ->
   (g1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (b6 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   u5 cell m60 (Nat.land m60 a9) guard ls pz next ws rem pre (c8 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g1] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:g2 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,g2 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g1,d0,d7,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (u5 cell m60 (Nat.land m60 a9) guard ls pz next ws rest (a::pre) (Nat.lor (c8 pre) a.s00)) true
   (n0 cell m60 (Nat.land m60 a9) guard ls pz next ws a pre rest [] (c8 pre))=true
  rw [d7]
  rcases h with hi | hr
  . have h0:Nat.lor (b6 pre) (b6 [])=b6 pre:=by change b6 pre|||0=b6 pre;simp
    have h00:Nat.lor (c8 pre) (c8 [])=c8 pre:=by change c8 pre|||0=c8 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Bq cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (b6 pre) a.s0=b6 (a::pre):=by
     change b6 pre|||a.s0=a.s0|||b6 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (c8 pre) a.s00=c8 (a::pre):=by
     change c8 pre|||a.s00=a.s00|||c8 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem G3 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u3 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u3 H3 H2 f2 f8
 simp only [j9,d7,x2,n2,i5,Bool.false_and]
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
       cases f7 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f7 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Bp (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   y8 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (y8 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (u3 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (u3 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [d7,d7,ih,G3 cell m60 guard maxNext,G3 cell m60 guard maxNext]
  simp only [g8,d0,d7,List.any_append]
  cases (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f8 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f8 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem G0 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   B8 cell m60 guard ls pz next ws rem pre preCut =
    (g1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (B8 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (y8 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [d7,ih,Bp cell m60 guard maxNext]
  simp only [g1,d0,d7,List.any_append]
  cases (g8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Es (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J) :
  t5 cell target m60 (Nat.land m60 a9) isSmall guard nk next st0.ls st0.pz st0.ws=true ->
   (g9 target st0.ws||(h6 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true:=by
 unfold t5 h6
 simp only [j9,h5,d7,J0,N9,n2,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (v6 st0.ws) (Nat.succ (Nat.succ nk))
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
         exact Ct cell m60 (Nat.land m60 a9) guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] 0 hrest
       . simp only [↓reduceIte] at hrest
         rw [G0 cell m60 guard (Nat.succ nk)] at hrest
         exact hrest
theorem Dh (cell target m60:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J)
  (hlow:∀ w ∈ st0.ws,g2 w) :
  (g9 target st0.ws||(h6 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws))=true ->
   t5 cell target m60 (Nat.land m60 a9) isSmall guard nk next st0.ls st0.pz st0.ws=true:=by
 unfold t5 h6
 simp only [j9,h5,d7,J0,N9,n2,Bool.or_eq_true]
 intro h
 rcases h with hg | hrest
 . exact Or.inl hg
 . right
   cases hsz:Nat.beq (v6 st0.ws) (Nat.succ (Nat.succ nk))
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
         exact Br cell m60 guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
       . simp only [↓reduceIte]
         rw [G0 cell m60 guard (Nat.succ nk)]
         exact hrest
theorem J3 (cell target ngoal m60 guard k:ℕ) (ls pz:ℕ) (ws:List E) :
  N cell target ngoal m60 guard (k+3) ls pz ws =
   t5 cell target m60 (Nat.land m60 a9) (Nat.ble m60 w9) guard (k+2)
    (N cell target ngoal m60 guard (k+2)) ls pz ws:=by
 unfold N;rw [t1,A6]
theorem C4 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g9 target s.ws)=true)
  (h2:(L.flatMap (h6 cell m60 guard (k+2))).all
   (fun s=>!N cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!N cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [J3]
 have hng:g9 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [Bool.not_eq_true']
 cases h:t5 cell target m60 (Nat.land m60 a9) (Nat.ble m60 w9) guard (k+2)
   (N cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws
 . rfl
 . exfalso
   have himp:=Es cell target m60 (Nat.ble m60 w9) guard (k+2)
    (N cell target ngoal m60 guard (k+2)) s h
   rw [hng,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨c,hc,hnc⟩:=himp
   have hm:c ∈ L.flatMap (h6 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def O (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def V (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (O l)) guard) guard &&
 Nat.beq (a8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then u7 m60 l else true)
end FastEval
section Soundness
def x1 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure c7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=i8 pairs w.tt
 hhi:w.hi=i7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&a9
 hhi0:w.hi0=w.hi&&&a9
 hs00:w.s00=w.s0&&&a9
 ha:x1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:x1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Eg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w):g2 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma k5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) :
  x1 w.c lanes.length (fun l=>d2 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w7]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=D8 ha1 hb1
 refine ⟨h1,fun he=>(i9 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma u2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Gi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c7 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0&&&b.lo0,a.hi0&&&b.hi0,(a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [i0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Fn]
 . rw [ha.hhi,hb.hhi,Fc]
 . dsimp only;rw [ha.hlo0,hb.hlo0,j7]
 . dsimp only;rw [ha.hhi0,hb.hhi0,j7]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,j7,j7,l7,j7]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w7]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i0]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨w2 ha.hb.1,fun l hl=>?_⟩
   rw [m6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i0,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Lu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c7 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0|||b.lo0,a.hi0|||b.hi0,(a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [i4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Hc]
 . rw [ha.hhi,hb.hhi,Hb]
 . dsimp only;rw [ha.hlo0,hb.hlo0,j3]
 . dsimp only;rw [ha.hhi0,hb.hhi0,j3]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,j3,j3,l7,j7]
 . refine ⟨w2 ha.ha.1,fun l hl=>?_⟩
   rw [m6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w7]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i4]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m7 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Gj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c7 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&a9
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  let lo0:=m63^^^a.lo0
  let hi0:=m63^^^a.hi0
  c7 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,lo0,hi0,lo0&&&(lo0^^^hi0),a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Fo (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Fd (fun pq h=>(hM_p pq h).2)]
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
 . dsimp only;rw [ha.hlo0,l7]
 . dsimp only;rw [ha.hhi0,l7]
 . dsimp only;rw [ha.hlo0,ha.hhi0,l7,l7,l7,j7]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i2]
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
lemma Bx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l<=a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m6,w7]
 . exact Cl h1 h2 h3 h4
 . exact Cu h1 h2 h3 h4
lemma Ex (M p q a b z:ℕ) (hz:z ∈ b5 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Fs (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma x0 (M p q a b z:ℕ) (hz:z ∈ b5 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ej (M p q a b z:ℕ) (hz:z ∈ b5 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma q9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:e3 (b5 M) (d5 M) target zs (ws.map E.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [C6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Bv (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Ex M pairs[r].1 pairs[r].2) (Fs M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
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
lemma u4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:e3 (b5 M) (d5 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=m5 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [C6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=C0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (x0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u2 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u2 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bm {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),e3 (b5 M) (d5 M) target zs s->s.card=zs.length ->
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
  have htcard:=m5 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=C0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (x0 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases x0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases x0 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Ej M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=C0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (x0 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma z5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c7 M pairs lanes w)
  (R S:Finset ℕ) (c3 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),c3.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->c3.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor c3 sA) (a8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d9,d9]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,C6,Nat.testBit_two_pow_sub_one]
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
lemma Bs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (c3 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),c3.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->c3.testBit r=false/\sA.testBit r=false) ->
   u6 (2^pairs.length - 1) ws c3 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S c3 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor c3 sA) (2^pairs.length - 1)=true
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
  intro hnd hwf R S c3 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (v9 (Nat.land w.hi w.s1) (fun wA=>v9 (a8 true rest) (fun suf =>
   fun c3 sA=>Bool.rec (b2 (Nat.lor c3 w.s0) (fun g0=>b2 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e0
     (Bool.rec false (u6 (2^pairs.length - 1) rest g0 sA) (Nat.beq (Nat.lor (Nat.lor g0 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (u6 (2^pairs.length - 1) rest c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (u6 (2^pairs.length - 1) rest g0 sA) (Nat.beq (Nat.lor (Nat.lor g0 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (u6 (2^pairs.length - 1) rest c3 s1) (Nat.beq (Nat.lor (Nat.lor c3 s1) suf) (2^pairs.length - 1)))
     (Nat.beq g0 c3))))
    true (Nat.beq (Nat.lor c3 sA) (2^pairs.length - 1))))) c3 sA=true
  simp only [t1,j9,d7]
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
     rw [d9,Nat.testBit_lor,u2 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->c3.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d9,Nat.testBit_lor,e5,y9 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor c3 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d9,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d9,Nat.testBit_lor,u2 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),c3.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d9,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d9,Nat.testBit_lor,e5,y9 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [d9,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d9,Nat.testBit_lor,u2 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d9,Nat.testBit_lor,e5,y9 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=z5 rest hwf_r (R.erase w.tt) (S.erase w.tt) c3 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [d9,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d9,Nat.testBit_lor,u2 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d9,Nat.testBit_lor,e5,y9 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=z5 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c3 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c3 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h5,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=z5 rest hwf_r R (S.erase w.tt) c3 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) c3 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=z5 rest hwf_r (R.erase w.tt) S (Nat.lor c3 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor c3 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma B9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:e3 (b5 M) (d5 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  u7 (2^pairs.length - 1) ws=true:=by
 unfold u7;rw [d7]
 by_cases h0:Nat.beq (a8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=m5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=u4 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bm hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bs ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma G9 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e3 (b5 M) (d5 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j8 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=y7 hnd h
  simp [j8,h5,ha]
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
     simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [j8,h5,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j8,h5,Bool.or_eq_true,Nat.beq_eq,e5];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j8,h5,Bool.or_eq_true,Nat.beq_eq,d9];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=y7 hnd hs'
    simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j8,h5,hx,hae]
lemma Cq {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e3 (b5 M) (d5 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  r8 M target (M^^^target) ws=true:=by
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
 . have hr1:=G9 hnd h h1
   cases ws with
   | nil=>simp [j8] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [r8,j8] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j8,h5,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [r8,j9,h5,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j8] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=m5 h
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [r8,h5,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [r8,j9,h5,Bool.or_eq_true,Nat.beq_eq,e5,d9,t4]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [r8,j9,h5,Bool.or_eq_true,Nat.beq_eq,e5,d9]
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
def d4 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Ce {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d4 ws l<=((ws.map E.tt).toFinset.filter (fun t=>d2 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d4]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(k5 hwf_w).2 l hl
  simp only [d4,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>d2 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d2 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d4 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j2 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e8 (b5 M_l) (d5 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,e1 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d4 ws l=32+u+k
lemma w5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b5 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:j2 avM_fn lanes k pz ws)
  (htr:e3 (b5 M) (d5 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g5 lanes.length=g5 lanes.length:=by
 rw [t9 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e1 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Bn hsub_l ht0_l ht1_l zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=H9 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (J4 hb_all (by omega))
 have hfc:=Ce hnd hwf hl
 omega
lemma Cb {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   (c ∈ f2 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a8 d l1)) (f8 pre (l1.reverse++acc) post) post false \/
    c ∈ f2 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a8 d l1)) (f8 pre (l1.reverse++acc) post) post true) ->
   c ∈ g8 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,g8,List.mem_append,List.reverse_nil,r5,d9,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,g8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,j6,d9,Nat.or_assoc] using hc
lemma Cc {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:J),
   (c ∈ f2 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (f8 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ f2 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (f8 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g1 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g1,List.mem_append,List.reverse_nil,r5,d9,Nat.or_zero] at hc ⊢
  left;exact Cb l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g1,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,j6,d9,Nat.or_assoc] using hc
lemma Dg {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   c ∈ r7 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (a8 d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ l9 cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,l9,List.mem_append,List.reverse_nil,r5,d9,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,l9,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,j6,d9,Nat.or_assoc] using hc
lemma I2 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d4 l1 l=d4 l2 l :=
 (hp.map _).sum_eq
lemma Bt {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c7 M pairs lanes a) (hwf_b:c7 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b5 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j2 avM_fn lanes (k+1) pz ws)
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
  j2 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=k5 hwf_a
 have hbc_bl:=k5 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=w2 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact r3 (r3 hwf_a.ha.1 hwf_b.ha.1) (w2 hwf_a.hb.1)
  . exact r3 (w2 hwf_a.ha.1) (r3 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m6,w7]
  . exact Df h1 h2 h3 h4
  . exact Di h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m6]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (D3 h1 h2).1
 have hadd:=G2 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h7 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Bx hwf_a hwf_b isOr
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
    e8 (b5 M_l) (d5 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e1 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a7 a.c l+a7 b.c l+d4 r l:=by
   rw [I2 hperm l];simp only [d4,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d4 (nw::r) l=a7 nw.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases G7 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,G6 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m6,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,H0 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m6,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:e1 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i9 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h0];left;simp
         . rw [i4,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [i4,h1,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i9 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h0];left;simp
         . rw [i4,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [i0,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [i4,h1,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(De hca1 hcb1).2 hone
      rw [m6] at hpz0_eq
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
   have hsc:d4 (nw::b::r) l=a7 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d4 (nw::a::r) l=a7 a.c l+d4 (nw::r) l:=by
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
   have hsc:d4 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Bz {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c7 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d5 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j2 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j2 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=k5 hwf_a
 have hsub0:=h7 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e8 (b5 M_l) (d5 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e1 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a7 a.c l+d4 r l:=by
   rw [I2 hperm l];simp only [d4,List.map_cons,List.sum_cons]
  have hsum_nwr:d4 (nw::r) l=a7 a.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases G8 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,G6 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,H1 hr_av ha' hz',?_,by omega⟩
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
     rw [hnw_tt,w6 (hL_sub _ hmem)]
     rcases (i9 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
   have hsc:d4 (nw::a::r) l=a7 a.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Ed {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b5 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:j2 avM_fn lanes (k+3) pz ws)
  (hpor:i6 (b5 M) (d5 M) target ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ h6 M (2^pairs.length - 1) (g5 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
    j2 avM_fn lanes (k+2) c.pz c.ws /\
    i6 (b5 M) (d5 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=u0 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=y7 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=u0 htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=m5 htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (t9 lanes.length pz hinv.1).mp (w5 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g5 lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ i5 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold i5;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=B9 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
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
      z ∈ b5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ g1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
        j2 avM_fn lanes (k+2) c.pz c.ws /\
        i6 (b5 M) (d5 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:c7 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c7 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:f7 M z ws=true :=
      H8 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i1 ls a.tt b.tt z=true:=Fr ls a.tt b.tt z hpor_ab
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
     have hwf_nw:c7 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 zlo0 zhi0 zs00 za zb zc nw ⊢
      . subst hz_eq;exact Gi hwf_a hwf_b
      . subst hz_eq;exact Lu hwf_a hwf_b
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
     have hli:=Bt (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c7 M pairs lanes w) /\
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
     have hstep_inv':j2 avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w5 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t9 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t9 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a7 cpz l<=a7 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=k5 hwf_a;have hbc_bl:=k5 hwf_b
       have h31:∀ j < lanes.length,31<=a7 pz0 j:=by
        intro j hj
        have hq:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(k5 hwf_nw).2 j hj |>.1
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
      simp [r,I8,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ f2 M m60 gd d (k+3) ws.length ls pz ws a b (d0 d a) (d0 d b)
       (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) r post isOr:=by
      unfold f2
      have hpor':i1 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e5,d9,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,e5,d9,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':f7 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e5,d9,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)) (if d then zs1 else zs0) =
        d0 d nw|||a8 d r:=by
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
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d0 d nw|||a8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e5,d9,t4] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d0 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,j6] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a8 d r) (d0 d b)) m60=true:=by
         rw [Nat.beq_eq,d9,← hcut,j6,j6]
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
         rw [Nat.beq_eq,d9,← hcut,j6,j6]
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g1 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Cc l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:f8 (l0.reverse++[]) l1.reverse post=r:=by simp [f8,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold h6;simp only [N6]
    split_ifs with htight hcut0
    . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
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
      obtain ⟨l0,l1,post,hws | hws⟩:=K4 hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (K1 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=K4 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>q9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (K1 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>q9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:f7 M z ws=true :=
     H8 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:t0 ls a.tt z=true:=Er ls a.tt z (by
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
    have hwf_a:c7 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let m63:=m60&&&a9
    let zlo0:=m63^^^a.lo0
    let zhi0:=m63^^^a.hi0
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
    have hwf_nw:c7 M pairs lanes nw:=by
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
    have hli:=Bz (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,c7 M pairs lanes w:=by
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
     rw [t9 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(t9 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=k5 hwf_a
       have hsa:=h7 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:a8 true cws=m60:=q9 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)=a8 true r:=by
     simp [r,I8]
    have hun:⟨z,cpz,cws⟩ ∈ r7 M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (a8 true l0)) r post:=by
     unfold r7
     have hpor':t0 ls a.tt (Nat.xor M a.tt)=true:=by simpa [t4,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':f7 M (Nat.xor M a.tt) ws=true:=by simpa [t4,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
       Nat.xor (Nat.land m60 a9) a.lo0,Nat.xor (Nat.land m60 a9) a.hi0,
       Nat.land (Nat.xor (Nat.land m60 a9) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 a9) a.lo0) (Nat.xor (Nat.land m60 a9) a.hi0)),
       a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq,m63,zlo0,zhi0]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a8 true l0)) (a8 true post)) a.s1=d0 true nw|||a8 true r:=by
      rw [hbase_cut,d9,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d0 true nw|||a8 true r) m60=true:=by simpa [Nat.beq_eq,j6] using hcut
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
    have hmem_un:⟨z,cpz,cws⟩ ∈ l9 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ l9 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Dg l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold h6;simp only [N6]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Dd {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b5 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
   j2 avM_fn lanes k pz ws ->
   i6 (b5 M) (d5 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   N M target (M^^^target) (2^pairs.length - 1) (g5 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=y7 hnd hpor
  simp [N,t1,A6,J7,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   unfold N;rw [t1,A6]
   exact G9 hnd (u0 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    unfold N;rw [t1,A6]
    exact Cq hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (u0 hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    rw [J3]
    apply Dh M target (2^pairs.length - 1) (Nat.ble (2^pairs.length - 1) w9) (g5 lanes.length) (k+2)
     (N M target (M^^^target) (2^pairs.length - 1) (g5 lanes.length) (k+2)) ⟨ls,pz,ws⟩
     (fun w hw=>Eg (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [J7,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Ed hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def k7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*k7 tt rest
def k8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*k8 tt rest
lemma Cg (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x1 (k7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [k7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold k7
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*k7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [h8]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*k7 tt rest)/64 =
       k7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ch (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x1 (k8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [k8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold k8
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*k8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [h8]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*k8 tt rest)/64 =
       k8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma J9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (hlen:ws.length<=63) :
  O ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (O ws) l=d4 ws l/\d4 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [O,d4,z4],by simp [d4]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=k5 hwf_w
  have hadd:=G2 lanes.length w.c (O rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+O rest) l=a7 w.c l+d4 rest l /\
   a7 w.c l+d4 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def d8:ℕ:=36
def d3:ℕ:=68719476735
def e2:ℕ:=15987642219
lemma Em:d3=2^d8 - 1:=by decide +kernel
lemma m9 (r:ℕ):d3.testBit r=decide (r < d8):=by
 rw [Em,Nat.testBit_two_pow_sub_one]
def K5:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qv (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l8:List (List Bool):=K5.map Qv
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def F3 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def z8 (M k:ℕ):Prop:=¬ e6 (b5 M) (d5 M) (e2&&&M) k (F3 M)
def v5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (i8 pairs w.tt)&&Nat.beq w.hi (i7 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo a9)&&Nat.beq w.hi0 (Nat.land w.hi a9) &&
 Nat.beq w.s00 (Nat.land w.s0 a9) &&
 Nat.beq w.a (k7 w.tt lanes)&&Nat.beq w.b (k8 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def t8 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=i8 pairs w
 let hi:=i7 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo a9
 let hi0:=Nat.land hi a9
 let s00:=Nat.land s0 a9
 let a:=k7 w lanes
 let b:=k8 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def j0:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j0 xs acc else j0 xs (x::acc)
lemma J6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:v5 M pairs lanes w=true):c7 M pairs lanes w:=by
 unfold v5 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e5,d9,t4] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Cg w.tt lanes
 . rw [hb];exact Ch w.tt lanes
def g3 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d1 (E:List (List Bool)) (i:ℕ):ℕ:=m1 (E.map fun w=>w.getD i false)
theorem Dk (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j4 (E:List (List Bool)) (i r:ℕ) :
  (d1 E i).testBit r=(E.getD r []).getD i false:=by
 rw [d1,C9,Dk]
theorem D6 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem D5 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Dm {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g3 w g).getD i false=w.getD i false:=by
 simp only [g3,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Dl {w:List Bool} {g:Gate} :
  (g3 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g3,List.getD_eq_getElem?_getD]
theorem J1 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g3 w g)).getD r []=if r < E.length then g3 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem D9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d1 (E.map (fun w=>g3 w g)) i=d1 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,j4,J1]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Dm (by rw [hl _ (D6 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [D5 (Nat.le_of_not_lt h)]
theorem Dv {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):d1 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (D6 h)];exact hi)
 . rw [D5 (Nat.le_of_not_lt h)];rfl
theorem Ew {E:List (List Bool)} (hN:E.length=d8) (i r:ℕ) (hr:d8<=r) :
  (d1 E i).testBit r=false:=by
 rw [j4,D5 (by omega)];rfl
lemma K2 {x:ℕ} (hx:∀ r,d8<=r->x.testBit r=false):x&&&d3=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m9]
 by_cases h:r < d8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma K7 {x:ℕ} (hx:∀ r,d8<=r->x.testBit r=false):x|||d3=d3:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m9]
 by_cases h:r < d8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def E0 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l3 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d8<=r->z.testBit r=false)) :
  d1 (E.map (fun w=>g3 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,J1]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Dl (w:=E.getD r []) (g:=g)
   rw [hl _ (D6 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Dy {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d8) (av:Finset ℕ) (hinv:∀ i,e1 d3 av (d1 E i))
  (g:Gate) (hg:E0 g) :
  ∃ z,(e1 d3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b5 d3 a b) \/
    (∃ a ∈ av,z ∈ d5 d3 a)) /\
   d1 (E.map (fun w=>g3 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ew hN
 have hmk:∀ r,d8<=r->d3.testBit r=false:=fun r hr=>by rw [m9];simp;omega
 have hmk':∀ r,r < d8->d3.testBit r=true:=fun r hr=>by rw [m9];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d1 E i,Or.inl (hinv i),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨d1 E i,Or.inl (hinv i),l3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨d3^^^d1 E i,?_,l3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^d1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^d1 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d1 E i&&&d1 E j,?_,l3 hl hN _ _ ?_⟩
    . by_cases hz0:d1 E i&&&d1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d1 E i&&&d1 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,K2 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,K2 (hi i)];exact hinv i
            . by_cases he:d1 E i=d1 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d1 E i|||d1 E j,?_,l3 hl hN _ _ ?_⟩
    . by_cases hz0:d1 E i|||d1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d1 E i|||d1 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,K7 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,K7 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d1 E i=d1 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d3^^^d1 E i,?_,l3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^d1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^d1 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨d1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def x3 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g3 w g)) E
theorem Ec (gs:List Gate) :
  ∀ E,x3 gs E=E.map (fun w=>gs.foldl g3 w):=by
 induction gs with
 | nil=>intro E;simp [x3]
 | cons g gs ih=>intro E;show x3 gs (E.map (fun w=>g3 w g))=_;rw [ih,List.map_map];rfl
theorem Et (gs:List Gate) (hg:∀ g ∈ gs,E0 g)
  (ht0:e2≠0) (ht1:e2≠d3) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=d8 ->
   (∀ i,e1 d3 av (d1 E i))->∀ o,d1 (x3 gs E) o=e2 ->
   e6 (b5 d3) (d5 d3) e2 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Dy hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g3 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g3,hl w0 hw0]
  have hN':(E.map (fun w=>g3 w g)).length=d8:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,e1 d3 av (d1 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [D9 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,e1 d3 (insert z av) (d1 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D9 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,e1 d3 (insert z av) (d1 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D9 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Op:l8.length=d8:=by decide +kernel
lemma N5:∀ w ∈ l8,w.length=12:=by decide +kernel
lemma C2:e2≠0/\e2≠d3/\e2&&&d3=e2:=by decide +kernel
lemma Fb:(List.range 12).all (fun i =>
  let x:=d1 l8 i
  Nat.beq x 0||Nat.beq x d3||(F.map (fun u=>Nat.land u d3)).contains x)=true:=by decide +kernel
lemma Fa:m1 (K5.map (fun p=>(15987642219:ℕ).testBit (6*p.1.val+p.2.val)))=e2:=by decide +kernel
def m8 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Cr (i j w k:Nat) :
  (m8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m8]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m8,if_pos h] using h
   . simp only [m8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m8,if_pos h] using h.symm
   . simp only [m8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m8
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e7:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m8 i j (e7 xs w)
def C5:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (C5 xs)
theorem w3 (xs:List (Nat×Nat)) (w k:Nat) :
  (e7 xs w).testBit k=w.testBit (C5 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Cr i j _ k).trans (ih _)
theorem Co (xs:List (Nat×Nat)):Function.Injective (e7 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(C5 xs).surjective k
 simpa only [w3] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Cn (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a&&&b)=e7 xs a&&&e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_land]
theorem Cw (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a|||b)=e7 xs a|||e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_lor]
theorem Cp (xs:List (Nat×Nat)) (a b:Nat) :
  e7 xs (a^^^b)=e7 xs a^^^e7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_xor]
theorem Ci (xs:List (Nat×Nat)):e7 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [w3]
theorem Cd (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  e6 (b5 m) (d5 m) g k s ->
  e6 (b5 (e7 xs m)) (d5 (e7 xs m))
   (e7 xs g) k (s.image (e7 xs)):=by
 let f:=e7 xs
 have fi:Function.Injective f:=Co xs
 have z0:f 0=0:=Ci xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Cn xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Cw xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Cp xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def e9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e6 (b5 M) (d5 M) (e2&&&M) k (e9 M A)
def u9:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u9 xs (am/2) else u9 xs (am/2)
def B (am:ℕ):List ℕ:=u9 F am
theorem a4 {M k:ℕ} (h:H M F k):z8 M k:=h
theorem Eh {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e9 M A ⊆ e9 M A':=by
 intro x hx
 simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem G1 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (z3 hb (Eh h))
theorem b4 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 G1 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem I7 (L:List ℕ):∀ (am a:ℕ),a ∈ u9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u9] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u9] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem a5 (am:ℕ) {M k:ℕ} (h:z8 M k):H M (B am) k :=
 G1 (fun a ha=>I7 F am a ha) h
def U (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i6 (b5 M) (d5 M) (e2&&&M) 0 zs S
theorem q8 {M K:ℕ} {A:List ℕ} (h:U M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Dc hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem f5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def d6 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def T (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=k3 M target (List.range d8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j0 raw []).map (t8 pairs lanes)
def k6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=k3 M target (List.range d8)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e2 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g5 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e2 p.1) 0&&!Nat.beq (Nat.land e2 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (v5 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem H5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  U M A K req:=by
 unfold k6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,t4,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=I3 M target (List.range d8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b5 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e2&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw =>
  J6 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':i6 (b5 M) (d5 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=u0 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=J9 hwf_l (by omega)
 have hsub_bi:=h7 lanes.length (j5 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j2 (fun M'=>e9 M' A) lanes K (binit - O l) l:=by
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
 have hgd_l:(binit - O l)&&&guard=guard:=by
  rw [hguard]
  exact w5 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q9 hpairs hwf_l htr'
    rw [hl,r5] at h1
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
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,C1,w8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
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
    . simp only [Bool.not_false];exact q9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u4 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B9 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d6 M req l=true:=by
  simp only [d6,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Dd (avM_fn:=fun M'=>e9 M' A) ht0 ht1 hpairs hL_props K 0
  (binit - O l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (O l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !N M target ngoal m60 guard K 0 (binit - O l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Ee (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e7 xs M=M')
  (hT:e7 xs (e2&&&M)=e2&&&M')
  (hA:(e9 M A).image (e7 xs)=e9 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Cd xs M (e2&&&M) k (e9 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
def X (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=k3 M target (List.range d8)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e2 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g5 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e2 p.1) 0&&!Nat.beq (Nat.land e2 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Cz (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  k6 M target ngoal m60 guard binit K lanes inpw A =
   (X M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (v5 M (k3 M target (List.range d8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem I5:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j0 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [j0]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [j0,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [j0,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Da:∀ (xs acc:List ℕ),acc.Nodup->(j0 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j0,if_pos hc];exact ih acc h
  . rw [j0,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem T8 (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(t8 pairs lanes w).tt=w:=by simp [t8,t1]
theorem Dz (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (t8 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,T8]
theorem J8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (T M target lanes A).map E.tt =
   j0 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Dz _ _ _
theorem Dw {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  v5 M pairs lanes (t8 pairs lanes y)=true:=by
 unfold v5 t8
 simp only [t1,hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem J2 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ T M target lanes A) :
  ∃ x ∈ A,w=t8 (k3 M target (List.range d8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [T,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(I5 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem C3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:X M target ngoal m60 guard binit K lanes=true) :
  k6 M target ngoal m60 guard binit K lanes (T M target lanes A) A=true:=by
 rw [Cz,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [J8];exact Da _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=J2 hw
   exact Dw (by rw [e5,e5,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((T M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [J8]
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
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,(T8 _ _ _).symm⟩)
def v0:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::v0 ws (m/2) else v0 ws (m/2)
theorem z9 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a6 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a6 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Bw {M:ℕ} {req:List ℕ} {I l:List E}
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
theorem e4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M req (T M target lanes A)).filter
   (fun l=>d6 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  U M A K req:=by
 have hchkA:=C3 (A:=A) hchk
 apply H5 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold k6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (T M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a6 M req (T M target lanes A):=Bw hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M [] (T M target lanes A)).filter
   (V m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine q8 (e4 (req:=[]) hchk hL ?_)
 simpa [d6] using hRoots
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Ei ha hl
theorem Dj {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ i6 (b5 M) (d5 M) target 0 zs (l.map E.tt).toFinset) :
  U M A K req:=by
 unfold k6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,t4,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=I3 M target (List.range d8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e6 (b5 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e2&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw =>
  J6 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':i6 (b5 M) (d5 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=u0 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=J9 hwf_l (by omega)
 have hsub_bi:=h7 lanes.length (j5 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j2 (fun M'=>e9 M' A) lanes K (binit - O l) l:=by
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
 have hgd_l:(binit - O l)&&&guard=guard:=by
  rw [hguard]
  exact w5 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=q9 hpairs hwf_l htr'
    rw [hl,r5] at h1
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
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,C1,w8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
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
    . simp only [Bool.not_false];exact q9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u4 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B9 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:d6 M req l=true:=by
  simp only [d6,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem a2 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a3 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem c2 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a2 (a2 h)
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a3 (a2 h)
theorem b8 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a2 (a3 h)
theorem b9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a3 (a3 h)
def A4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def Y (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e7 xs M) M' &&
 Nat.beq (e7 xs (Nat.land e2 M)) (Nat.land e2 M') &&
 let y5:=(A4 M A).map (e7 xs)
 let L2:=A4 M' A'
 y5.all (fun x=>L2.contains x)&&L2.all (fun x=>y5.contains x)
theorem Bk {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ A4 M A<->x ∈ e9 M A:=by
 simp only [A4,e9,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e5]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Z (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:Y xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold Y at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e5,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Ee xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Bk]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Bo {l inpw:List E}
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
       if V m60 guard binit K inpw then
        !N M target ngoal m60 guard K 0 (Nat.sub binit (O inpw)) inpw
       else true)=true) :
  U M A K A:=by
 have hchkA:=C3 (A:=A) hchk
 apply H5 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold k6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ T M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold k6 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ T M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=T M target lanes A:=Bo hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Du (cell target ngoal m60 guard k:ℕ) (st0:J)
  (h1:!g9 target st0.ws=true)
  (h2:(h6 cell m60 guard (k+2) st0).all
   (fun s=>!N cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  !N cell target ngoal m60 guard (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=C4 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
theorem F9 {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g9 target (T M target lanes A)=true)
  (h2:(h6 M m60 guard (k+2) ⟨0,Nat.sub binit (O (T M target lanes A)),T M target lanes A⟩).all
   (fun s=>!N M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  U M A (k+3) A:=by
 apply c5 hchk hL
 dsimp only
 split_ifs
 . exact Du M target ngoal m60 guard k _ h1 h2
 . rfl
abbrev Bg:List (ℕ×ℕ):=[]
abbrev jR:List E:=T 1430 1282 Bg F
abbrev kB (k:ℕ) (s:J):Bool:=!N 1430 1282 148 0x1ff 0 k s.ls s.pz s.ws
abbrev c3:List J:=((a6 1430 [] jR).filter (V 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev y5:List (ℕ×ℕ):=[(1430,4)]
abbrev jS:List E:=T 369100182 268436738 y5 (B 4094)
abbrev kC (k:ℕ) (s:J):Bool:=!N 369100182 268436738 100663444 0xfffff 32 k s.ls s.pz s.ws
abbrev g0:List J:=((a6 369100182 [] jS).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Bh:List (ℕ×ℕ):=[]
abbrev jT:List E:=T 22900899861 4563402753 Bh (B 4094)
abbrev kD (k:ℕ) (s:J):Bool:=!N 22900899861 4563402753 18337497108 0x3ffff 0 k s.ls s.pz s.ws
abbrev kL:List J:=((a6 22900899861 [] jT).filter (V 0x3ffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Bi:List (ℕ×ℕ):=[(20719861779,7),(23991418902,7),(22900899861,6)]
abbrev jU:List E:=T 25081937943 6710886403 Bi (B 4079)
abbrev kE (k:ℕ) (s:J):Bool:=!N 25081937943 6710886403 18371051540 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev kM:List J:=((a6 25081937943 [] jU).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (O l),l⟩)
abbrev Bj:List (ℕ×ℕ):=[(1835015,4)]
abbrev jV:List E:=T 1835463 1048899 Bj (B 4094)
abbrev kF (k:ℕ) (s:J):Bool:=!N 1835463 1048899 786564 0xfffff 32 k s.ls s.pz s.ws
abbrev kN:List J:=((a6 1835463 [] jV).filter (V 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[]
abbrev bZ:List E:=T 455 323 Y8 F
abbrev eB (k:ℕ) (s:J):Bool:=!N 455 323 132 0xff 0 k s.ls s.pz s.ws
abbrev gD:List J:=((a6 455 [] bZ).filter (V 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(7516192775,4)]
abbrev cA:List E:=T 7516193223 6442451267 Y9 F
abbrev eC (k:ℕ) (s:J):Bool:=!N 7516193223 6442451267 1073741956 0x3ffff 32 k s.ls s.pz s.ws
abbrev gE:List J:=((a6 7516193223 [] cA).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(1430,4)]
abbrev cB:List E:=T 1495 1347 Z0 F
abbrev eD (k:ℕ) (s:J):Bool:=!N 1495 1347 148 0x7fff 32 k s.ls s.pz s.ws
abbrev gF:List J:=((a6 1495 [] cB).filter (V 0x7fff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(39738146853,7),(7518027783,7),(40812150822,6),(41875931175,5),(10223655,5)]
abbrev cC:List E:=T 41886154791 6451888163 Z1 (B 4094)
abbrev eE (k:ℕ) (s:J):Bool:=!N 41886154791 6451888163 35434266628 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev gG:List J:=((a6 41886154791 [] cC).filter (V 0x7ffffffff 545392672 596519009 8)).map (fun l=>⟨0,Nat.sub 596519009 (O l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(6442451334,4)]
abbrev cD:List E:=T 7516221895 6442451267 Z2 (B 4027)
abbrev eF (k:ℕ) (s:J):Bool:=!N 7516221895 6442451267 1073770628 0xfffffffff 32 k s.ls s.pz s.ws
abbrev gH:List J:=((a6 7516221895 [] cD).filter (V 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(455,4)]
abbrev cE:List E:=T 1864135 1048899 Z3 (B 3835)
abbrev eG (k:ℕ) (s:J):Bool:=!N 1864135 1048899 815236 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev gI:List J:=((a6 1864135 [] cE).filter (V 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(455,4)]
abbrev cF:List E:=T 29127 323 Z4 F
abbrev eH (k:ℕ) (s:J):Bool:=!N 29127 323 28804 0xfffff 32 k s.ls s.pz s.ws
abbrev gJ:List J:=((a6 29127 [] cF).filter (V 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(58254,5)]
abbrev cG:List E:=T 234939278 134218506 Z5 (B 4091)
abbrev eI (k:ℕ) (s:J):Bool:=!N 234939278 134218506 100720772 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev gK:List J:=((a6 234939278 [] cG).filter (V 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(7516221895,8),(7518056455,8),(1864135,8),(7518056896,7)]
abbrev cH:List E:=T 7518056903 6443499843 Z6 (B 3835)
abbrev eJ (k:ℕ) (s:J):Bool:=!N 7518056903 6443499843 1074557060 0xffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev gL:List J:=((a6 7518056903 [] cH).filter (V 0xffffffffffffff 8521760 9050209 9)).map (fun l=>⟨0,Nat.sub 9050209 (O l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[]
abbrev cI:List E:=T 22900899861 4563402753 Z7 (B 3999)
abbrev eK (k:ℕ) (s:J):Bool:=!N 22900899861 4563402753 18337497108 0x3ffff 0 k s.ls s.pz s.ws
abbrev gM:List J:=((a6 22900899861 [] cI).filter (V 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(23622321558,7),(20401095891,7),(7516193223,6)]
abbrev cJ:List E:=T 24696063447 6442452291 Z8 (B 3967)
abbrev eL (k:ℕ) (s:J):Bool:=!N 24696063447 6442452291 18253611156 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev gN:List J:=((a6 24696063447 [] cJ).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (O l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(1430,4)]
abbrev cK:List E:=T 369100182 268436738 Z9 F
abbrev eM (k:ℕ) (s:J):Bool:=!N 369100182 268436738 100663444 0xfffff 32 k s.ls s.pz s.ws
abbrev gO:List J:=((a6 369100182 [] cK).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(1835015,4)]
abbrev cL:List E:=T 1835463 1048899 Aa F
abbrev eN (k:ℕ) (s:J):Bool:=!N 1835463 1048899 786564 0xfffff 32 k s.ls s.pz s.ws
abbrev gP:List J:=((a6 1835463 [] cL).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(22554083349,6),(20406075411,6),(7518027783,6),(23628087318,6),(5767190,4),(5505045,4),(4980755,4),(1835015,4)]
abbrev cM:List E:=T 24702091287 6447693827 Ab F
abbrev eO (k:ℕ) (s:J):Bool:=!N 24702091287 6447693827 18254397460 0xfffffffff 142971416741920 k s.ls s.pz s.ws
abbrev gQ:List J:=((a6 24702091287 [] cM).filter (V 0xfffffffff 142971416741920 156374986528865 7)).map (fun l=>⟨0,Nat.sub 156374986528865 (O l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(910,4)]
abbrev cN:List E:=T 234881934 134218506 Ac (B 4094)
abbrev eP (k:ℕ) (s:J):Bool:=!N 234881934 134218506 100663428 0xfffff 32 k s.ls s.pz s.ws
abbrev gR:List J:=((a6 234881934 [] cN).filter (V 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(318768339,6),(369100182,6)]
abbrev cO:List E:=T 385877463 268436803 Ad F
abbrev eQ (k:ℕ) (s:J):Bool:=!N 385877463 268436803 117440660 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev gS:List J:=((a6 385877463 [] cO).filter (V 0xfffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (O l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(7516193223,6),(7516221447,5),(7516221888,5),(29127,5)]
abbrev cP:List E:=T 7516221895 6442451267 Ae F
abbrev eR (k:ℕ) (s:J):Bool:=!N 7516221895 6442451267 1073770628 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev gT:List J:=((a6 7516221895 [] cP).filter (V 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨0,Nat.sub 8788064 (O l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(455,4)]
abbrev cQ:List E:=T 7516193223 6442451267 Af (B 3807)
abbrev eS (k:ℕ) (s:J):Bool:=!N 7516193223 6442451267 1073741956 0x3ffff 32 k s.ls s.pz s.ws
abbrev gU:List J:=((a6 7516193223 [] cQ).filter (V 0x3ffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(20719861779,7),(23991418902,7),(22900899861,6)]
abbrev cR:List E:=T 25081937943 6710886403 Ag (B 3071)
abbrev eT (k:ℕ) (s:J):Bool:=!N 25081937943 6710886403 18371051540 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev gV:List J:=((a6 25081937943 [] cR).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (O l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(39738146853,6),(7518027783,6),(39728447525,4),(1835015,4)]
abbrev cS:List E:=T 41886154791 6451888163 Ah (B 4031)
abbrev eU (k:ℕ) (s:J):Bool:=!N 41886154791 6451888163 35434266628 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev gW:List J:=((a6 41886154791 [] cS).filter (V 0x7ffffffff 8521760 9320545 7)).map (fun l=>⟨0,Nat.sub 9320545 (O l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(22900899861,8)]
abbrev Lp:List E:=T 25081939415 6710887747 T1 (B 3999)
abbrev Ok (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Qw:List J:=((a6 25081939415 [] Lp).filter (fun l=>d6 25081939415 [] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(25081937943,9)]
abbrev Lq:List E:=T 25081939415 6710887747 T2 (B 4015)
abbrev Ol (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Qx:List J:=((a6 25081939415 [67645734912] Lq).filter (fun l=>d6 25081939415 [67645734912] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(24696063447,9)]
abbrev Lr:List E:=T 25081939415 6710887747 T3 (B 3903)
abbrev Om (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Qy:List J:=((a6 25081939415 [1056964608,67645734912] Lr).filter (fun l=>d6 25081939415 [1056964608,67645734912] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(20719862995,8),(352322901,6),(22548579669,6),(7516193223,6),(22900899861,6),(25081939392,7),(20401095891,6),(7633633735,7)]
abbrev O0:List E:=T 25081939415 6710887747 T4 (B 4031)
abbrev x4 (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev T9:List J:=((a6 25081939415 [2181570690,1056964608,67645734912] O0).filter (fun l=>d6 25081939415 [2181570690,1056964608,67645734912] l&&V 0xffffffffffffffff 142971416741920 151975866808545 9 l)).map (fun l=>⟨0,Nat.sub 151975866808545 (O l),l⟩)
abbrev x6:List J:=[126,125,127].map (fun m=>let l:=v0 O0 m;⟨0,Nat.sub 151975866808545 (O l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(7516193223,8)]
abbrev Ls:List E:=T 25081939415 6710887747 T5 (B 3807)
abbrev On (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Qz:List J:=((a6 25081939415 [1090785345] Ls).filter (fun l=>d6 25081939415 [1090785345] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(25081937943,9)]
abbrev Lt:List E:=T 25081939415 6710887747 T6 (B 3823)
abbrev Oo (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ra:List J:=((a6 25081939415 [67645734912,1090785345] Lt).filter (fun l=>d6 25081939415 [67645734912,1090785345] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(23991420310,8),(23622321558,6),(369100182,6),(7516193223,6),(23991418902,6),(23991420288,6),(22548579669,6)]
abbrev O1:List E:=T 25081939415 6710887747 T7 (B 3839)
abbrev x5 (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev U0:List J:=((a6 25081939415 [1056964608,67645734912,1090785345] O1).filter (fun l=>d6 25081939415 [1056964608,67645734912,1090785345] l&&V 0xffffffffffffffff 2233928386592 2443359172833 9 l)).map (fun l=>⟨0,Nat.sub 2443359172833 (O l),l⟩)
abbrev x7:List J:=[126,125,127].map (fun m=>let l:=v0 O1 m;⟨0,Nat.sub 2443359172833 (O l),l⟩)
abbrev M9:List (ℕ×ℕ):=[(25081937943,9)]
abbrev Gf:List E:=T 25081939415 6710887747 M9 (B 3951)
abbrev Gy (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ij:List J:=((a6 25081939415 [4363141380,1090785345] Gf).filter (fun l=>d6 25081939415 [4363141380,1090785345] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev N0:List (ℕ×ℕ):=[(24696063447,9)]
abbrev Gg:List E:=T 25081939415 6710887747 N0 (B 3967)
abbrev Gz (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ik:List J:=((a6 25081939415 [1056964608,4363141380,1090785345] Gg).filter (fun l=>d6 25081939415 [1056964608,4363141380,1090785345] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev N1:List (ℕ×ℕ):=[(25081937943,9),(318768339,7),(23991420288,7),(24696063447,8),(352322901,6)]
abbrev Gh:List E:=T 25081939415 6710887747 N1 (B 3071)
abbrev Ha (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Il:List J:=((a6 25081939415 [2181570690,4363141380,1090785345] Gh).filter (fun l=>d6 25081939415 [2181570690,4363141380,1090785345] l&&V 0xffffffffffffffff 545392672 595994784 9 l)).map (fun l=>⟨0,Nat.sub 595994784 (O l),l⟩)
abbrev N2:List (ℕ×ℕ):=[(20719862995,8),(23991420310,8),(7633633735,7),(23622321558,6),(369100182,6),(23991418902,6),(23991420288,6),(20401095891,6),(7516193223,6)]
abbrev K9:List E:=T 25081939415 6710887747 N2 F
abbrev l5 (k:ℕ) (s:J):Bool:=!N 25081939415 6710887747 18371051668 0xffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev N8:List J:=((a6 25081939415 [17452565520,2181570690,4363141380,1090785345] K9).filter (fun l=>d6 25081939415 [17452565520,2181570690,4363141380,1090785345] l&&V 0xffffffffffffffff 9150170671482912 10007999171930209 9 l)).map (fun l=>⟨0,Nat.sub 10007999171930209 (O l),l⟩)
abbrev q6:List J:=[254,253,251,247,255].map (fun m=>let l:=v0 K9 m;⟨0,Nat.sub 10007999171930209 (O l),l⟩)
abbrev z7:List J:=(q6.drop 4).flatMap (h6 25081939415 0xffffffffffffffff 9150170671482912 8)
abbrev Ai:List (ℕ×ℕ):=[(21815623680,4)]
abbrev cT:List E:=T 22906490880 4568645632 Ai (B 3835)
abbrev eV (k:ℕ) (s:J):Bool:=!N 22906490880 4568645632 18337845248 0xffffffff 32 k s.ls s.pz s.ws
abbrev gX:List J:=((a6 22906490880 [] cT).filter (V 0xffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(22900899861,6)]
abbrev cU:List E:=T 22900985877 4563402753 Aj (B 3835)
abbrev eW (k:ℕ) (s:J):Bool:=!N 22900985877 4563402753 18337583124 0x7ffffff 32 k s.ls s.pz s.ws
abbrev gY:List J:=((a6 22900985877 [] cU).filter (V 0x7ffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(5505045,4)]
abbrev cV:List E:=T 22554169365 4300210177 Ak (B 3835)
abbrev eX (k:ℕ) (s:J):Bool:=!N 22554169365 4300210177 18253959188 0xffffffff 32 k s.ls s.pz s.ws
abbrev gZ:List J:=((a6 22554169365 [] cV).filter (V 0xffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(22906490880,7),(22900985877,7),(357912597,7)]
abbrev cW:List E:=T 22906490901 4568645633 Al (B 3067)
abbrev eY (k:ℕ) (s:J):Bool:=!N 22906490901 4568645633 18337845268 0x3ffffffffffff 133152 k s.ls s.pz s.ws
abbrev hB:List J:=((a6 22906490901 [] cW).filter (V 0x3ffffffffffff 133152 137313 8)).map (fun l=>⟨0,Nat.sub 137313 (O l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(910,4)]
abbrev cX:List E:=T 3670926 3146506 Am (B 4094)
abbrev eZ (k:ℕ) (s:J):Bool:=!N 3670926 3146506 524420 0x3ffff 32 k s.ls s.pz s.ws
abbrev hC:List J:=((a6 3670926 [] cX).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev An:List (ℕ×ℕ):=[(369100182,7),(234881934,6),(436209306,6)]
abbrev cY:List E:=T 503318430 402654986 An (B 4094)
abbrev fA (k:ℕ) (s:J):Bool:=!N 503318430 402654986 100663444 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev hE:List J:=((a6 503318430 [] cY).filter (V 0x7ffffffff 133152 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (O l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(369100182,6)]
abbrev cZ:List E:=T 503318430 402654986 Ao F
abbrev fB (k:ℕ) (s:J):Bool:=!N 503318430 402654986 100663444 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev hG:List J:=((a6 503318430 [] cZ).filter (V 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(1573254,4)]
abbrev Ts:List E:=T 3670926 3146506 U4 F
abbrev Vy (k:ℕ) (s:J):Bool:=!N 3670926 3146506 524420 0x3ffff 32 k s.ls s.pz s.ws
abbrev Ye:List J:=((a6 3670926 [] Ts).filter (V 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(1835463,6),(3670926,5)]
abbrev Tt:List E:=T 3933135 3146571 U5 F
abbrev Vz (k:ℕ) (s:J):Bool:=!N 3933135 3146571 786564 0xffffffff 2080 k s.ls s.pz s.ws
abbrev Yf:List J:=((a6 3933135 [] Tt).filter (V 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (O l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(20406076627,8),(28998108864,7),(28991031003,7),(7079643,7),(28998107163,7),(27924103194,5),(6817434,5)]
abbrev Tu:List E:=T 28998108891 10743711307 U6 F
abbrev Wa (k:ℕ) (s:J):Bool:=!N 28998108891 10743711307 18254397584 0xfffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Yg:List J:=((a6 28998108891 [] Tu).filter (V 0xfffffffffffffff 2233928386592 2443325085792 8)).map (fun l=>⟨0,Nat.sub 2443325085792 (O l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(455,4)]
abbrev Tv:List E:=T 251659215 134218571 U7 (B 3583)
abbrev Wb (k:ℕ) (s:J):Bool:=!N 251659215 134218571 117440644 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev Yh:List J:=((a6 251659215 [] Tv).filter (V 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (O l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(503318430,7),(452986587,7),(251659215,7)]
abbrev Tw:List E:=T 520095711 402655051 U8 (B 3583)
abbrev Wc (k:ℕ) (s:J):Bool:=!N 520095711 402655051 117440660 0x3fffffffffffff 133152 k s.ls s.pz s.ws
abbrev Yi:List J:=((a6 520095711 [] Tw).filter (V 0x3fffffffffffff 133152 137313 8)).map (fun l=>⟨0,Nat.sub 137313 (O l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(419430425,4)]
abbrev Tx:List E:=T 31625052189 13287555081 U9 (B 3583)
abbrev Wd (k:ℕ) (s:J):Bool:=!N 31625052189 13287555081 18337497108 0xfffffffff 32 k s.ls s.pz s.ws
abbrev Yj:List J:=((a6 31625052189 [] Tx).filter (V 0xfffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (O l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(26850099225,6),(27924103194,6)]
abbrev Ty:List E:=T 28998107163 10743709707 V0 (B 3575)
abbrev We (k:ℕ) (s:J):Bool:=!N 28998107163 10743709707 18254397456 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev Yk:List J:=((a6 28998107163 [] Ty).filter (V 0x7ffffffff 2080 2210 8)).map (fun l=>⟨0,Nat.sub 2210 (O l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(23997186048,6),(22906404864,5)]
abbrev Tz:List E:=T 25087967232 6716129280 V1 F
abbrev Wf (k:ℕ) (s:J):Bool:=!N 25087967232 6716129280 18371837952 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev Yl:List J:=((a6 25087967232 [] Tz).filter (V 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (O l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(40359055360,7),(40349356069,7),(39738298405,7),(630607909,7)]
abbrev Ua:List E:=T 40359055397 4841275425 V2 (B 2043)
abbrev Wg (k:ℕ) (s:J):Bool:=!N 40359055397 4841275425 35517779972 0x3fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Ym:List J:=((a6 40359055397 [] Ua).filter (V 0x3fffffffffffff 8521760 8788065 8)).map (fun l=>⟨0,Nat.sub 8788065 (O l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(3933135,7),(1864135,7),(3461133,5),(58254,5)]
abbrev Ub:List E:=T 3994575 3146571 V3 F
abbrev Wh (k:ℕ) (s:J):Bool:=!N 3994575 3146571 848004 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Yn:List J:=((a6 3994575 [] Ub).filter (V 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨0,Nat.sub 9054240 (O l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(23628177408,5)]
abbrev Uc:List E:=T 24702185472 6447693824 V4 (B 3835)
abbrev Wi (k:ℕ) (s:J):Bool:=!N 24702185472 6447693824 18254491648 0xffffffff 32 k s.ls s.pz s.ws
abbrev Yo:List J:=((a6 24702185472 [] Uc).filter (V 0xffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(47244820524,5)]
abbrev Ud:List E:=T 47994552364 13567524904 V5 (B 4091)
abbrev Wj (k:ℕ) (s:J):Bool:=!N 47994552364 13567524904 34427027460 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev Yp:List J:=((a6 47994552364 [] Ud).filter (V 0x3fffffffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev V6:List (ℕ×ℕ):=[]
abbrev Ue:List E:=T 22554170688 4300211520 V6 (B 3835)
abbrev Wk (k:ℕ) (s:J):Bool:=!N 22554170688 4300211520 18253959168 0xfffffffff 0 k s.ls s.pz s.ws
abbrev Yq:List J:=((a6 22554170688 [] Ue).filter (V 0xfffffffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(44034330665,6)]
abbrev Uf:List E:=T 44722196521 9271509033 V7 (B 3579)
abbrev Wl (k:ℕ) (s:J):Bool:=!N 44722196521 9271509033 35450687488 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev Yr:List J:=((a6 44722196521 [] Uf).filter (V 0xffffffffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(47983017984,5),(40358903808,5)]
abbrev Ug:List E:=T 49085337600 13567524864 V8 (B 4091)
abbrev Wm (k:ℕ) (s:J):Bool:=!N 49085337600 13567524864 35517812736 0x7fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Ys:List J:=((a6 49085337600 [] Ug).filter (V 0x7fffffffffffffff 2080 2145 6)).map (fun l=>⟨0,Nat.sub 2145 (O l),l⟩)
abbrev L3:List (ℕ×ℕ):=[(40359055397,9)]
abbrev Ft:List E:=T 49085337645 13567524905 L3 (B 2043)
abbrev Gm (k:ℕ) (s:J):Bool:=!N 49085337645 13567524905 35517812740 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Hx:List J:=((a6 49085337645 [] Ft).filter (fun l=>d6 49085337645 [] l&&V 0xfffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev L5:List (ℕ×ℕ):=[(221564941,7),(48330362925,8),(49073541120,7),(47994552364,7),(44722196521,7)]
abbrev Fu:List E:=T 49085337645 13567524905 L5 (B 3579)
abbrev Gn (k:ℕ) (s:J):Bool:=!N 49085337645 13567524905 35517812740 0xfffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Hy:List J:=((a6 49085337645 [34905131040] Fu).filter (fun l=>d6 49085337645 [34905131040] l&&V 0xfffffffffffffffffffffffff 545392672 579479650 9 l)).map (fun l=>⟨0,Nat.sub 579479650 (O l),l⟩)
abbrev L7:List (ℕ×ℕ):=[(14176800781,7),(39738298405,7),(221564941,7),(47994552364,7),(49085337600,7)]
abbrev Fv:List E:=T 49085337645 13567524905 L7 (B 4091)
abbrev Go (k:ℕ) (s:J):Bool:=!N 49085337645 13567524905 35517812740 0xfffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Hz:List J:=((a6 49085337645 [8726282760,34905131040] Fv).filter (fun l=>d6 49085337645 [8726282760,34905131040] l&&V 0xfffffffffffffffffffffffff 545392672 579479714 9 l)).map (fun l=>⟨0,Nat.sub 579479714 (O l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(369100182,6)]
abbrev Uh:List E:=T 369190294 268436738 V9 F
abbrev Wn (k:ℕ) (s:J):Bool:=!N 369190294 268436738 100753556 0xffffffff 32 k s.ls s.pz s.ws
abbrev Yt:List J:=((a6 369190294 [] Uh).filter (V 0xffffffff 32 31 5)).map (fun l=>⟨0,Nat.sub 31 (O l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(503318430,7),(436314138,5),(369190294,6),(58254,5)]
abbrev Ui:List E:=T 503441310 402654986 W0 F
abbrev Wo (k:ℕ) (s:J):Bool:=!N 503441310 402654986 100786324 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Yu:List J:=((a6 503441310 [] Ui).filter (V 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨0,Nat.sub 9050272 (O l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(6922266,5)]
abbrev Uj:List E:=T 27924211354 10743711242 W1 (B 4091)
abbrev Wp (k:ℕ) (s:J):Bool:=!N 27924211354 10743711242 17180500112 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev Yv:List J:=((a6 27924211354 [] Uj).filter (V 0xffffffffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev L8:List (ℕ×ℕ):=[(28998107163,8)]
abbrev Fw:List E:=T 28998219483 10743711307 L8 (B 4087)
abbrev Gp (k:ℕ) (s:J):Bool:=!N 28998219483 10743711307 18254508176 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ia:List J:=((a6 28998219483 [] Fw).filter (fun l=>d6 28998219483 [] l&&V 0xfffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev M0:List (ℕ×ℕ):=[(28991141595,8),(7190235,8),(28998219456,8),(28998217755,8),(27924211354,7),(20401173715,7),(26850201625,7),(11814089408,7)]
abbrev Fx:List E:=T 28998219483 10743711307 M0 (B 4091)
abbrev Gq (k:ℕ) (s:J):Bool:=!N 28998219483 10743711307 18254508176 0xfffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Ib:List J:=((a6 28998219483 [16515072] Fx).filter (fun l=>d6 28998219483 [16515072] l&&V 0xfffffffffffffffffffffffff 142971416741920 151907130021985 9 l)).map (fun l=>⟨0,Nat.sub 151907130021985 (O l),l⟩)
abbrev M1:List (ℕ×ℕ):=[(28998108891,9)]
abbrev Fy:List E:=T 28998219483 10743711307 M1 F
abbrev Gr (k:ℕ) (s:J):Bool:=!N 28998219483 10743711307 18254508176 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ic:List J:=((a6 28998219483 [258048,16515072] Fy).filter (fun l=>d6 28998219483 [258048,16515072] l&&V 0xfffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev W2:List (ℕ×ℕ):=[]
abbrev Uk:List E:=T 255652800 137364288 W2 (B 3963)
abbrev Wq (k:ℕ) (s:J):Bool:=!N 255652800 137364288 118288512 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev Yw:List J:=((a6 255652800 [] Uk).filter (V 0xfffffffffffffff 0 0 6)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev M2:List (ℕ×ℕ):=[(238608398,7),(1864135,7),(255652800,7),(234939278,7)]
abbrev Fz:List E:=T 255652815 137364299 M2 (B 3963)
abbrev Gs (k:ℕ) (s:J):Bool:=!N 255652815 137364299 118288516 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Id:List J:=((a6 255652815 [] Fz).filter (fun l=>d6 255652815 [] l&&V 0x7ffffffffffffffffffffffff 8521760 9054370 9 l)).map (fun l=>⟨0,Nat.sub 9054370 (O l),l⟩)
abbrev M3:List (ℕ×ℕ):=[(1864135,8)]
abbrev Ga:List E:=T 255652815 137364299 M3 (B 3835)
abbrev Gt (k:ℕ) (s:J):Bool:=!N 255652815 137364299 118288516 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ie:List J:=((a6 255652815 [2181570690] Ga).filter (fun l=>d6 255652815 [2181570690] l&&V 0x7ffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev M4:List (ℕ×ℕ):=[(221564941,7),(3994575,8),(234939278,7),(1864135,7),(3461133,5),(29127,5),(3727374,5)]
abbrev Gb:List E:=T 255652815 137364299 M4 (B 4091)
abbrev Gu (k:ℕ) (s:J):Bool:=!N 255652815 137364299 118288516 0x7ffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev If:List J:=((a6 255652815 [4363141380,2181570690] Gb).filter (fun l=>d6 255652815 [4363141380,2181570690] l&&V 0x7ffffffffffffffffffffffff 2233928386592 2513168902242 9 l)).map (fun l=>⟨0,Nat.sub 2513168902242 (O l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(16110120975,8),(3994575,8),(7516221895,7),(11814089408,7),(7518056896,7),(11811205824,5),(13958696973,5),(58254,5)]
abbrev Ul:List E:=T 16110121935 15035532107 W3 (B 4091)
abbrev Wr (k:ℕ) (s:J):Bool:=!N 16110121935 15035532107 1074589828 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev Yx:List J:=((a6 16110121935 [] Ul).filter (V 0x7ffffffffffffffffffffffff 142971416741920 160842809747553 9)).map (fun l=>⟨0,Nat.sub 160842809747553 (O l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(520095711,9),(453097179,8),(503441310,8),(419532825,5),(58254,5),(436314138,5)]
abbrev Um:List E:=T 520222687 402655051 W4 (B 3583)
abbrev Ws (k:ℕ) (s:J):Bool:=!N 520222687 402655051 117567636 0x7ffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Yy:List J:=((a6 520222687 [] Um).filter (V 0x7ffffffffffffffffffffffff 34905131040 39268259936 9)).map (fun l=>⟨0,Nat.sub 39268259936 (O l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(3407885,4)]
abbrev Un:List E:=T 3408717 3146569 W5 (B 4094)
abbrev Wt (k:ℕ) (s:J):Bool:=!N 3408717 3146569 262148 0x3fff 32 k s.ls s.pz s.ws
abbrev Yz:List J:=((a6 3408717 [] Un).filter (V 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(11811160779,6),(27917289114,6)]
abbrev Uo:List E:=T 28991031003 10737419851 W6 (B 3581)
abbrev Wu (k:ℕ) (s:J):Bool:=!N 28991031003 10737419851 18253611152 0xffffffff 2080 k s.ls s.pz s.ws
abbrev Za:List J:=((a6 28991031003 [] Uo).filter (V 0xffffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (O l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(11811160779,6),(15032386446,6)]
abbrev Up:List E:=T 16106128335 15032386379 W7 (B 3581)
abbrev Wv (k:ℕ) (s:J):Bool:=!N 16106128335 15032386379 1073741956 0x7ffffff 2080 k s.ls s.pz s.ws
abbrev Zb:List J:=((a6 16106128335 [] Up).filter (V 0x7ffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (O l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(32212256670,8),(28991031003,8),(16106128335,8)]
abbrev Uq:List E:=T 33285998559 15032387403 W8 (B 3581)
abbrev Ww (k:ℕ) (s:J):Bool:=!N 33285998559 15032387403 18253611156 0x3ffffffffffff 133152 k s.ls s.pz s.ws
abbrev Zc:List J:=((a6 33285998559 [] Uq).filter (V 0x3ffffffffffff 133152 137313 9)).map (fun l=>⟨0,Nat.sub 137313 (O l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(23991510400,7)]
abbrev Ur:List E:=T 25082033600 6710887744 W9 (B 3835)
abbrev Wx (k:ℕ) (s:J):Bool:=!N 25082033600 6710887744 18371145856 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev Zd:List J:=((a6 25082033600 [] Ur).filter (V 0xfffffffffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(23991510400,7)]
abbrev Us:List E:=T 23997277568 6716130560 X0 (B 4091)
abbrev Wy (k:ℕ) (s:J):Bool:=!N 23997277568 6716130560 17281147008 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ze:List J:=((a6 23997277568 [] Us).filter (V 0xffffffffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(117440967,5)]
abbrev Ut:List E:=T 251659215 134218571 X1 F
abbrev Wz (k:ℕ) (s:J):Bool:=!N 251659215 134218571 117440644 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev Zf:List J:=((a6 251659215 [] Ut).filter (V 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (O l),l⟩)
abbrev X2:List (ℕ×ℕ):=[]
abbrev Uu:List E:=T 392000960 273679680 X2 (B 4091)
abbrev Xa (k:ℕ) (s:J):Bool:=!N 392000960 273679680 118321280 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev Zg:List J:=((a6 392000960 [] Uu).filter (V 0xfffffffffffffff 0 0 6)).map (fun l=>⟨0,Nat.sub 0 (O l),l⟩)
abbrev M5:List (ℕ×ℕ):=[(23991510400,8)]
abbrev Gc:List E:=T 25088062912 6716130624 M5 (B 3067)
abbrev Gv (k:ℕ) (s:J):Bool:=!N 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ig:List J:=((a6 25088062912 [] Gc).filter (fun l=>d6 25088062912 [] l&&V 0xffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (O l),l⟩)
abbrev M6:List (ℕ×ℕ):=[(7518056896,7),(23997276160,7),(20406076608,7),(23991510400,7)]
abbrev Gd:List E:=T 25088062912 6716130624 M6 (B 3963)
abbrev Gw (k:ℕ) (s:J):Bool:=!N 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Ih:List J:=((a6 25088062912 [17452565520] Gd).filter (fun l=>d6 25088062912 [17452565520] l&&V 0xffffffffffffffffffffffff 8521760 9054370 9 l)).map (fun l=>⟨0,Nat.sub 9054370 (O l),l⟩)
abbrev M7:List (ℕ×ℕ):=[(25082033600,8),(23997277568,8),(7518056896,7),(22906490880,7)]
abbrev Ge:List E:=T 25088062912 6716130624 M7 (B 3835)
abbrev Gx (k:ℕ) (s:J):Bool:=!N 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Ii:List J:=((a6 25088062912 [2181570690,17452565520] Ge).filter (fun l=>d6 25088062912 [2181570690,17452565520] l&&V 0xffffffffffffffffffffffff 8521760 9054305 9 l)).map (fun l=>⟨0,Nat.sub 9054305 (O l),l⟩)
abbrev M8:List (ℕ×ℕ):=[(7518056896,7),(23997276160,7),(23991510400,7),(22906406208,6),(392000960,7),(24702186944,8),(20406076608,6)]
abbrev K8:List E:=T 25088062912 6716130624 M8 (B 4091)
abbrev l4 (k:ℕ) (s:J):Bool:=!N 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev N7:List J:=((a6 25088062912 [4363141380,2181570690,17452565520] K8).filter (fun l=>d6 25088062912 [4363141380,2181570690,17452565520] l&&V 0xffffffffffffffffffffffff 2233928386592 2441194907810 9 l)).map (fun l=>⟨0,Nat.sub 2441194907810 (O l),l⟩)
abbrev q5:List J:=[239,255].map (fun m=>let l:=v0 K8 m;⟨0,Nat.sub 2441194907810 (O l),l⟩)
abbrev z6:List J:=(q5.take 1).flatMap (h6 25088062912 0xffffffffffffffffffffffff 2233928386592 8)
abbrev O2:List (ℕ×ℕ):=[(57797509173,9)]
abbrev Ju:List E:=T 68719476735 15987642219 O2 (B 2015)
abbrev O3:List (ℕ×ℕ):=[(41439725990,9)]
abbrev Jv:List E:=T 68719476735 15987642219 O3 (B 2031)
abbrev O4:List (ℕ×ℕ):=[(57996214326,9)]
abbrev Jw:List E:=T 68719476735 15987642219 O4 (B 2039)
abbrev O5:List (ℕ×ℕ):=[(41439881638,10)]
abbrev Jx:List E:=T 68719476735 15987642219 O5 (B 2043)
abbrev O6:List (ℕ×ℕ):=[(41439725990,9)]
abbrev Jy:List E:=T 68719476735 15987642219 O6 (B 2045)
abbrev O7:List (ℕ×ℕ):=[(41886154791,9)]
abbrev Jz:List E:=T 68719476735 15987642219 O7 (B 2046)
abbrev O8:List (ℕ×ℕ):=[(41439725990,9)]
abbrev Ka:List E:=T 68719476735 15987642219 O8 (B 2047)
abbrev O9:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kb:List E:=T 68719476735 15987642219 O9 (B 3039)
abbrev P0:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kc:List E:=T 68719476735 15987642219 P0 (B 3055)
abbrev P1:List (ℕ×ℕ):=[(57996214326,9)]
abbrev Kd:List E:=T 68719476735 15987642219 P1 (B 3063)
abbrev P2:List (ℕ×ℕ):=[(23991510400,8),(5059795,8),(22906490901,9)]
abbrev Ke:List E:=T 68719476735 15987642219 P2 (B 3067)
abbrev P3:List (ℕ×ℕ):=[(24696063447,9)]
abbrev Kf:List E:=T 68719476735 15987642219 P3 (B 3069)
abbrev P4:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kg:List E:=T 68719476735 15987642219 P4 (B 3070)
abbrev P5:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kh:List E:=T 68719476735 15987642219 P5 (B 3071)
abbrev P6:List (ℕ×ℕ):=[(28998108864,8),(49073356845,8),(32723435550,9),(63366234171,9),(29444015835,9)]
abbrev Ki:List E:=T 68719476735 15987642219 P6 (B 3551)
abbrev P7:List (ℕ×ℕ):=[(31625052189,8),(520095711,9),(51254394927,9),(33806092224,9),(32723435550,9),(29444015835,9)]
abbrev Kj:List E:=T 68719476735 15987642219 P7 (B 3567)
abbrev P8:List (ℕ×ℕ):=[(28998107163,9)]
abbrev Kk:List E:=T 68719476735 15987642219 P8 (B 3575)
abbrev P9:List (ℕ×ℕ):=[(49085337645,10),(28998219483,10),(255652815,10),(50176122926,10),(33806219200,10)]
abbrev Kl:List E:=T 68719476735 15987642219 P9 (B 3579)
abbrev Q0:List (ℕ×ℕ):=[(33285998559,10)]
abbrev Km:List E:=T 68719476735 15987642219 Q0 (B 3581)
abbrev Q1:List (ℕ×ℕ):=[(31625052189,8),(41886154791,9),(32723435550,9),(28998108891,9),(494141469,8)]
abbrev Kn:List E:=T 68719476735 15987642219 Q1 (B 3582)
abbrev Q2:List (ℕ×ℕ):=[(32723435550,9),(28998108891,9),(31625052189,8),(33806092224,9),(520095711,9),(51254394927,9),(64340623419,9)]
abbrev E2:List E:=T 68719476735 15987642219 Q2 (B 3583)
abbrev A3:List J:=h6 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 ⟨0,Nat.sub 2513169439012 (O E2),E2⟩
abbrev Q3:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Ko:List E:=T 68719476735 15987642219 Q3 (B 3807)
abbrev Q4:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kp:List E:=T 68719476735 15987642219 Q4 (B 3823)
abbrev Q5:List (ℕ×ℕ):=[(57996214326,9)]
abbrev Kq:List E:=T 68719476735 15987642219 Q5 (B 3831)
abbrev Q6:List (ℕ×ℕ):=[(7518056903,10)]
abbrev Kr:List E:=T 68719476735 15987642219 Q6 (B 3835)
abbrev Q7:List (ℕ×ℕ):=[(24696063447,9)]
abbrev Ks:List E:=T 68719476735 15987642219 Q7 (B 3837)
abbrev Q8:List (ℕ×ℕ):=[(41886154791,9)]
abbrev Kt:List E:=T 68719476735 15987642219 Q8 (B 3838)
abbrev Q9:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Ku:List E:=T 68719476735 15987642219 Q9 (B 3839)
abbrev R0:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kv:List E:=T 68719476735 15987642219 R0 (B 3935)
abbrev R1:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kw:List E:=T 68719476735 15987642219 R1 (B 3951)
abbrev R2:List (ℕ×ℕ):=[(57996214326,9)]
abbrev Kx:List E:=T 68719476735 15987642219 R2 (B 3959)
abbrev R3:List (ℕ×ℕ):=[(50176122926,10),(28998219483,10),(25088062912,10),(50164067246,10),(664697319,10)]
abbrev Ky:List E:=T 68719476735 15987642219 R3 (B 3963)
abbrev R4:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Kz:List E:=T 68719476735 15987642219 R4 (B 3965)
abbrev R5:List (ℕ×ℕ):=[(41886154791,9)]
abbrev La:List E:=T 68719476735 15987642219 R5 (B 3966)
abbrev R6:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Lb:List E:=T 68719476735 15987642219 R6 (B 3967)
abbrev R7:List (ℕ×ℕ):=[(22906404885,9)]
abbrev Lc:List E:=T 68719476735 15987642219 R7 (B 3999)
abbrev R8:List (ℕ×ℕ):=[(22906404885,9)]
abbrev Ld:List E:=T 68719476735 15987642219 R8 (B 4015)
abbrev R9:List (ℕ×ℕ):=[(22906404885,9)]
abbrev Le:List E:=T 68719476735 15987642219 R9 (B 4023)
abbrev S0:List (ℕ×ℕ):=[(49085337645,10),(28998219483,10),(255652815,10),(25088062912,10),(29444126427,10)]
abbrev Lf:List E:=T 68719476735 15987642219 S0 (B 4027)
abbrev S1:List (ℕ×ℕ):=[(24696063447,9)]
abbrev Lg:List E:=T 68719476735 15987642219 S1 (B 4029)
abbrev S2:List (ℕ×ℕ):=[(41886154791,9)]
abbrev Lh:List E:=T 68719476735 15987642219 S2 (B 4030)
abbrev S3:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Li:List E:=T 68719476735 15987642219 S3 (B 4031)
abbrev S4:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Lj:List E:=T 68719476735 15987642219 S4 (B 4063)
abbrev S5:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Lk:List E:=T 68719476735 15987642219 S5 (B 4079)
abbrev S6:List (ℕ×ℕ):=[(57996214326,9)]
abbrev Ll:List E:=T 68719476735 15987642219 S6 (B 4087)
abbrev S7:List (ℕ×ℕ):=[(50164067246,10),(49085337645,10),(42540628416,10),(28998219483,10),(255652815,10)]
abbrev E3:List E:=T 68719476735 15987642219 S7 (B 4091)
abbrev v3:List J:=h6 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 ⟨0,Nat.sub 596523235 (O E3),E3⟩
abbrev S8:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Lm:List E:=T 68719476735 15987642219 S8 (B 4093)
abbrev S9:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Ln:List E:=T 68719476735 15987642219 S9 (B 4094)
abbrev T0:List (ℕ×ℕ):=[(25081939415,10)]
abbrev Lo:List E:=T 68719476735 15987642219 T0 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jW:X 1430 1282 148 0x1ff 0 0 3 Bg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jX:X 369100182 268436738 100663444 0xfffff 32 34 6 y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jY:X 22900899861 4563402753 18337497108 0x3ffff 0 0 5 Bh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jZ:X 25081937943 6710886403 18371051540 0x7ffffffff 133152 141409 8 Bi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kA:X 1835463 1048899 786564 0xfffff 32 34 6 Bj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:X 455 323 132 0xff 0 0 3 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:X 7516193223 6442451267 1073741956 0x3ffff 32 33 5 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:X 1495 1347 148 0x7fff 32 32 4 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:X 41886154791 6451888163 35434266628 0x7ffffffff 545392672 596519009 8 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:X 7516221895 6442451267 1073770628 0xfffffffff 32 35 7 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:X 1864135 1048899 815236 0x7ffffffff 32 35 7 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dG:X 29127 323 28804 0xfffff 32 32 4 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dH:X 234939278 134218506 100720772 0x7ffffffff 32 33 6 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:X 7518056903 6443499843 1074557060 0xffffffffffffff 8521760 9050209 9 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:X 22900899861 4563402753 18337497108 0x3ffff 0 0 7 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:X 24696063447 6442452291 18253611156 0x7ffffffff 133152 141409 8 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:X 369100182 268436738 100663444 0xfffff 32 33 5 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:X 1835463 1048899 786564 0xfffff 32 33 5 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:X 24702091287 6447693827 18254397460 0xfffffffff 142971416741920 156374986528865 7 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dO:X 234881934 134218506 100663428 0xfffff 32 33 5 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dP:X 385877463 268436803 117440660 0xfffffffff 2080 2080 6 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:X 7516221895 6442451267 1073770628 0xfffffffff 8521760 8788064 6 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:X 7516193223 6442451267 1073741956 0x3ffff 32 35 7 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:X 25081937943 6710886403 18371051540 0x7ffffffff 133152 141409 8 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:X 41886154791 6451888163 35434266628 0x7ffffffff 8521760 9320545 7 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:X 25081939415 6710887747 18371051668 0xffffffffffffffff 32 33 9 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tl:X 25081939415 6710887747 18371051668 0xffffffffffffffff 32 32 9 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:X 25081939415 6710887747 18371051668 0xffffffffffffffff 32 32 9 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tn:X 25081939415 6710887747 18371051668 0xffffffffffffffff 142971416741920 151975866808545 9 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma To:X 25081939415 6710887747 18371051668 0xffffffffffffffff 32 33 9 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tp:X 25081939415 6710887747 18371051668 0xffffffffffffffff 32 32 9 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:X 25081939415 6710887747 18371051668 0xffffffffffffffff 2233928386592 2443359172833 9 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:X 25081939415 6710887747 18371051668 0xffffffffffffffff 32 32 9 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:X 25081939415 6710887747 18371051668 0xffffffffffffffff 32 32 9 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:X 25081939415 6710887747 18371051668 0xffffffffffffffff 545392672 595994784 9 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:X 25081939415 6710887747 18371051668 0xffffffffffffffff 9150170671482912 10007999171930209 9 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dU:X 22906490880 4568645632 18337845248 0xffffffff 32 34 6 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:X 22900985877 4563402753 18337583124 0x7ffffff 32 32 6 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dW:X 22554169365 4300210177 18253959188 0xffffffff 32 34 6 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dX:X 22906490901 4568645633 18337845268 0x3ffffffffffff 133152 137313 8 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dY:X 3670926 3146506 524420 0x3ffff 32 33 5 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dZ:X 503318430 402654986 100663444 0x7ffffffff 133152 137312 7 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eA:X 503318430 402654986 100663444 0x7ffffffff 32 32 6 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:X 3670926 3146506 524420 0x3ffff 32 32 4 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:X 3933135 3146571 786564 0xffffffff 2080 2144 6 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:X 28998108891 10743711307 18254397584 0xfffffffffffffff 2233928386592 2443325085792 8 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:X 251659215 134218571 117440644 0x7ffffffff 32 34 6 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:X 520095711 402655051 117440660 0x3fffffffffffff 133152 137313 8 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:X 31625052189 13287555081 18337497108 0xfffffffff 32 35 7 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:X 28998107163 10743709707 18254397456 0x7ffffffff 2080 2210 8 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:X 25087967232 6716129280 18371837952 0x7ffffffff 2080 2144 6 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:X 40359055397 4841275425 35517779972 0x3fffffffffffff 8521760 8788065 8 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:X 3994575 3146571 848004 0xffffffffffffffff 8521760 9054240 7 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:X 24702185472 6447693824 18254491648 0xffffffff 32 33 6 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:X 47994552364 13567524904 34427027460 0x3fffffffffffff 32 33 6 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:X 22554170688 4300211520 18253959168 0xfffffffff 0 0 5 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:X 44722196521 9271509033 35450687488 0xffffffffffffff 32 32 6 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:X 49085337600 13567524864 35517812736 0x7fffffffffffffff 2080 2145 6 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:X 49085337645 13567524905 35517812740 0xfffffffffffffffffffffffff 32 32 9 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:X 49085337645 13567524905 35517812740 0xfffffffffffffffffffffffff 545392672 579479650 9 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:X 49085337645 13567524905 35517812740 0xfffffffffffffffffffffffff 545392672 579479714 9 L7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vk:X 369190294 268436738 100753556 0xffffffff 32 31 5 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vl:X 503441310 402654986 100786324 0x7fffffffffffffff 8521760 9050272 7 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vm:X 27924211354 10743711242 17180500112 0xffffffffffffff 32 33 6 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:X 28998219483 10743711307 18254508176 0xfffffffffffffffffffffffff 32 33 9 L8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:X 28998219483 10743711307 18254508176 0xfffffffffffffffffffffffff 142971416741920 151907130021985 9 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:X 28998219483 10743711307 18254508176 0xfffffffffffffffffffffffff 32 32 9 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:X 255652800 137364288 118288512 0xfffffffffffffff 0 0 6 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:X 255652815 137364299 118288516 0x7ffffffffffffffffffffffff 8521760 9054370 9 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:X 255652815 137364299 118288516 0x7ffffffffffffffffffffffff 32 33 9 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:X 255652815 137364299 118288516 0x7ffffffffffffffffffffffff 2233928386592 2513168902242 9 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:X 16110121935 15035532107 1074589828 0x7ffffffffffffffffffffffff 142971416741920 160842809747553 9 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:X 520222687 402655051 117567636 0x7ffffffffffffffffffffffff 34905131040 39268259936 9 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vq:X 3408717 3146569 262148 0x3fff 32 33 5 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vr:X 28991031003 10737419851 18253611152 0xffffffff 2080 2145 7 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:X 16106128335 15032386379 1073741956 0x7ffffff 2080 2145 7 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:X 33285998559 15032387403 18253611156 0x3ffffffffffff 133152 137313 9 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:X 25082033600 6710887744 18371145856 0xfffffffffffffff 32 32 7 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:X 23997277568 6716130560 17281147008 0xffffffffffffff 32 32 7 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:X 251659215 134218571 117440644 0x7ffffffff 32 32 5 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vx:X 392000960 273679680 118321280 0xfffffffffffffff 0 0 6 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:X 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 32 33 9 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:X 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 8521760 9054370 9 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:X 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 8521760 9054305 9 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:X 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 2233928386592 2441194907810 9 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149861 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566821 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272421 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630343973 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169439012 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((Y [(25,26),(28,1),(26,34),(25,4),(4,2),(1,31),(2,30),(4,24),(4,7),(2,0),(1,10),(0,8)] 20719861779 369100182 (B 4079) (B 4094)&&Y [(7,10),(10,34),(8,32),(7,31),(4,25),(2,26),(1,28)] 23991418902 369100182 (B 4079) (B 4094))&&(Y [(28,0),(26,4),(24,2),(4,30),(2,34),(0,32)] 22900899861 22900899861 (B 4079) (B 4094)&&Y [(25,35),(25,31),(28,32),(26,34),(25,29),(24,30),(2,4),(1,5)] 57797509173 25081937943 (B 4063) (B 4079)))&&((Y [(1,20),(4,19),(2,18),(4,0),(2,7),(1,10),(0,8)] 1835015 1430 F F&&Y [(18,19),(20,8),(19,35),(18,7),(8,32),(7,30),(6,23),(0,5),(0,1)] 39738146853 1835463 (B 4094) (B 4094))&&(Y [(6,7),(18,19),(8,32),(7,31),(6,30),(0,1)] 7518027783 1835463 (B 4094) (B 4094)&&Y [(6,7),(8,32),(7,31),(6,30),(0,1)] 7516192775 455 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((Y [(30,35),(6,8),(6,7),(8,23),(7,20),(6,19),(0,5)] 40812150822 7516193223 F F&&Y [(1,0),(1,2),(4,35),(0,32),(2,31),(1,30),(4,10),(4,5),(2,7),(1,6),(0,8)] 41875931175 1495 F F)&&(Y [(0,1),(4,2),(1,23),(0,20),(2,19),(4,18),(4,6),(4,5),(2,7),(1,10),(0,8)] 10223655 1495 F F&&Y [(29,0),(0,30),(20,18),(0,26),(20,25),(0,11),(18,8),(11,1),(8,31),(0,19),(2,35),(1,23),(0,7)] 41439725990 41886154791 (B 2047) (B 4094)))&&((Y [(31,32),(30,34),(0,22),(5,23),(0,18),(2,19),(1,20),(0,4)] 57996214326 41886154791 (B 4087) (B 4094)&&Y [(6,32),(2,7),(0,31)] 6442451334 455 F F)&&(Y [(12,14),(12,13),(8,0),(7,2),(6,1),(2,30),(1,32),(0,31)] 7516221895 7516221895 (B 3835) (B 4027)&&Y [(6,7),(18,19),(12,13),(8,32),(7,31),(6,30),(0,1)] 7518056455 1864135 (B 3835) (B 3835))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:(((Y [(12,15),(6,9),(0,3)] 58254 29127 F F&&Y [(9,8),(8,7),(7,32),(9,31),(8,30),(7,27),(9,26),(8,25),(7,20),(7,15),(7,14),(7,13),(9,19),(8,3),(7,2),(3,18),(2,12),(1,6)] 7518056896 234939278 (B 4091) (B 4091))&&(((B 3835)).all (fun a=>((B 4091)).contains a)&&Y [(2,35),(20,29),(19,26),(18,25),(14,13),(13,12),(12,17),(1,32),(0,31),(2,30),(1,11),(0,8),(2,7),(1,6),(0,5)] 41439881638 7518056903 (B 2043) (B 3835)))&&((Y [(18,6),(18,0),(6,34),(0,32),(18,31),(6,20),(6,10),(0,19),(2,7),(0,4)] 23622321558 1835463 (B 3967) (B 4094)&&Y [(19,1),(1,34),(19,31),(7,30),(1,20),(1,10),(7,2),(1,8),(2,18),(2,4),(1,0),(0,6)] 20401095891 1835463 (B 3967) (B 4094))&&(Y [(26,28),(28,34),(26,32),(25,30),(8,10),(10,22),(8,20),(7,18),(2,4),(0,1)] 22554083349 369100182 F F&&Y [(25,28),(25,26),(28,34),(26,31),(25,30),(4,2),(1,22),(2,19),(4,18),(4,7),(2,0),(1,10),(0,8)] 20406075411 369100182 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((Y [(6,7),(18,19),(8,32),(7,31),(6,30),(0,1)] 7518027783 1835463 F F&&Y [(7,6),(7,8),(6,1),(1,0),(0,2),(2,34),(8,32),(7,31),(6,22),(0,19),(2,18),(1,20),(0,4)] 23628087318 1835463 F F)&&(Y [(10,22),(8,20),(7,19)] 5767190 1430 F F&&Y [(10,22),(8,20),(7,18),(0,1)] 5505045 1430 F F))&&((Y [(4,2),(1,22),(2,19),(4,18),(4,7),(2,0),(1,10),(0,8)] 4980755 1430 F F&&Y [(18,28),(28,22),(22,4),(4,34),(22,25),(4,24),(4,10),(18,7),(10,20),(7,2),(2,32),(4,19),(2,6),(0,31)] 20719862995 24702091287 F F)&&(Y [(6,9),(0,3)] 910 455 F F&&Y [(8,28),(24,2),(9,10),(8,27),(6,3),(3,7),(3,4),(2,25),(0,1)] 352322901 234881934 (B 4031) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((Y [(26,8),(8,34),(26,32),(2,30),(8,27),(8,10),(8,9),(2,6),(6,3),(3,25),(3,4),(2,7),(0,1)] 22548579669 234881934 (B 4031) (B 4094)&&Y [(28,32),(4,30),(2,24)] 22900899861 22900899861 (B 4031) (B 4094))&&(Y [(20,28),(19,25),(18,24),(8,10),(2,4)] 318768339 1835463 F F&&Y [(0,2),(24,26),(6,8),(4,34),(2,32),(1,31),(0,30)] 25081939392 385877463 F F))&&((Y [(19,20),(20,34),(19,31),(18,30),(1,10),(2,7),(2,4),(1,8),(0,6)] 20401095891 1835463 F F&&Y [(6,7),(12,13),(8,32),(7,31),(6,30),(0,1)] 7516221447 29127 F F)&&(Y [(6,8),(8,7),(12,14),(12,13),(8,0),(7,2),(6,1),(2,32),(1,31),(0,30)] 7516221888 29127 F F&&Y [(14,26),(13,25),(12,24)] 7633633735 7516221895 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((Y [(19,31),(31,1),(1,28),(28,22),(22,34),(19,4),(22,26),(19,25),(19,10),(4,8),(10,20),(8,32),(1,2),(4,18),(2,30),(1,0),(0,7)] 23991420310 24702091287 F F&&Y [(7,6),(7,8),(6,34),(8,32),(7,31),(6,1),(8,0),(7,2),(6,10),(0,19),(2,18),(1,20),(0,4)] 23622321558 1835463 F F)&&(Y [(7,10),(10,34),(8,32),(7,31),(4,25),(2,26),(1,28)] 23991418902 369100182 F F&&Y [(2,0),(2,1),(0,20),(2,18),(1,19),(20,34),(19,32),(18,31),(0,8),(8,6),(6,28),(2,26),(1,25),(0,10)] 23991420288 1835463 F F))&&((Y [(25,7),(7,34),(1,32),(25,30),(7,27),(7,10),(1,3),(7,6),(6,9),(3,26),(3,4),(1,0),(0,8)] 22548579669 234881934 (B 3839) (B 4094)&&Y [(2,8),(8,26),(2,1),(26,34),(7,25),(1,31),(8,30),(7,24),(2,0),(1,10),(0,28)] 20719861779 369100182 (B 3071) (B 4094))&&(Y [(4,10),(28,1),(4,25),(25,7),(10,34),(1,32),(7,31),(4,2),(2,26),(1,8)] 23991418902 369100182 (B 3071) (B 4094)&&Y [(4,34),(28,0),(4,24),(24,30),(4,2),(2,26),(0,32)] 22900899861 22900899861 (B 3071) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((Y [(1,28),(19,25),(7,24),(0,10),(7,18),(2,4),(1,20),(0,8)] 318768339 1835463 (B 3071) (B 4094)&&Y [(2,20),(8,1),(2,7),(1,19),(20,34),(19,32),(7,31),(8,6),(7,18),(6,28),(2,26),(1,25),(0,10)] 23991420288 1835463 (B 3071) (B 4094))&&(Y [(18,19),(20,8),(19,35),(18,7),(8,32),(7,30),(6,23),(0,5),(0,1)] 39738146853 1835463 F F&&Y [(4,35),(1,32),(2,30),(4,10),(4,5),(2,7),(1,0),(0,8)] 39728447525 1430 F F))&&((Y [(34,30),(31,32),(30,35),(10,0),(8,1),(7,2),(6,5),(5,4),(4,18),(2,19),(1,20),(0,23)] 24696063447 41886154791 (B 3071) (B 4031)&&Y [(1,28),(25,24),(24,7),(7,3),(7,10),(1,27),(7,6),(6,9),(3,2),(3,4),(2,26),(1,0),(0,8)] 352322901 234881934 (B 3071) (B 4094))&&(((B 4015)).all (fun a=>((B 4079)).contains a)&&((B 3903)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((((B 4031)).all (fun a=>a==2181570690||((B 3903)).contains a)&&((B 4031)).all (fun a=>a==1056964608||((B 4015)).contains a))&&(((B 4031)).all (fun a=>a==67645734912||((B 3999)).contains a)&&((B 3823)).all (fun a=>((B 4079)).contains a)))&&((((B 3839)).all (fun a=>a==1056964608||((B 3823)).contains a)&&((B 3839)).all (fun a=>a==67645734912||((B 3807)).contains a))&&(((B 3951)).all (fun a=>((B 4079)).contains a)&&((B 3967)).all (fun a=>a==1056964608||((B 3951)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:((((F).all (fun a=>a==17452565520||((B 3071)).contains a)&&(F).all (fun a=>a==2181570690||((B 3967)).contains a))&&((F).all (fun a=>a==4363141380||((B 3839)).contains a)&&(F).all (fun a=>a==1090785345||((B 4031)).contains a)))&&((Y [(2,0),(0,1),(1,20),(0,18),(2,19),(20,34),(19,32),(18,31),(1,14),(14,12),(12,28),(0,8),(8,6),(6,26),(2,25),(1,16),(0,10)] 23991510400 1864135 (B 3067) (B 3835)&&Y [(20,22),(14,16),(8,10),(2,4)] 5059795 1864135 (B 3067) (B 3835))&&(Y [(7,1),(1,8),(1,6),(8,34),(7,32),(6,28),(2,26),(1,22),(0,20)] 21815623680 455 F F&&Y [(28,32),(26,34),(24,30),(20,22),(14,16)] 22906490880 22906490880 (B 3067) (B 3835))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((Y [(24,34),(4,26),(0,32)] 22900899861 22900899861 (B 3839) (B 4094)&&((B 3835)).all (fun a=>((B 3839)).contains a))&&(Y [(28,32),(26,34),(24,30),(14,16),(2,4)] 22900985877 22900985877 (B 3067) (B 3835)&&Y [(28,26),(28,32),(26,34),(24,30),(20,22),(14,16),(2,4)] 357912597 22554169365 (B 3067) (B 3835)))&&((Y [(34,30),(31,32),(30,35),(10,0),(8,1),(7,2),(6,5),(5,4),(4,18),(2,19),(1,20),(0,23)] 24696063447 41886154791 (B 4093) (B 4094)&&Y [(20,21),(21,28),(20,27),(19,25),(8,10),(2,4)] 436209306 3670926 (B 4094) (B 4094))&&(Y [(4,3),(3,1),(3,2),(1,34),(4,33),(2,31),(3,30),(1,28),(4,27),(3,25),(2,26),(1,22),(1,8),(4,21),(3,19),(2,18),(1,6)] 28998108864 503318430 (B 4063) (B 4094)&&Y [(4,1),(3,2),(1,28),(28,35),(2,25),(25,33),(2,26),(4,32),(3,30),(1,29),(2,24),(4,10),(4,5),(3,9),(2,7),(1,0),(0,8)] 49073356845 503318430 (B 4063) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((Y [(10,7),(18,34),(10,20),(7,2),(2,32),(4,19),(2,6),(0,31)] 20406076627 24702091287 F F&&Y [(4,3),(3,1),(3,2),(1,34),(4,33),(2,31),(3,30),(1,28),(4,27),(3,25),(2,26),(1,22),(1,8),(4,21),(3,19),(2,18),(1,6)] 28998108864 503318430 F F)&&(Y [(10,20),(4,19),(2,7)] 1573254 1430 F F&&Y [(19,21),(19,20),(21,34),(20,33),(19,31),(18,30),(1,10),(2,7),(3,9),(2,4),(1,8),(0,6)] 28991031003 3933135 F F))&&((Y [(20,22),(8,10),(2,4)] 7079643 3933135 F F&&Y [(25,28),(25,26),(28,34),(27,33),(26,31),(25,30),(4,2),(1,22),(3,21),(2,19),(4,18),(4,7),(3,9),(2,0),(1,10),(0,8)] 28998107163 503318430 F F)&&(Y [(19,20),(19,1),(21,3),(20,34),(19,2),(3,33),(1,31),(2,22),(2,7),(3,9),(2,4),(1,8)] 27924103194 3670926 F F&&Y [(20,22),(8,10),(2,4)] 6817434 3670926 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((Y [(0,32),(22,21),(21,18),(22,10),(21,9),(19,7),(18,28),(10,27),(9,26),(7,25),(6,20),(4,34),(3,33),(0,30),(1,31),(0,2)] 32723435550 28998108891 F F&&Y [(20,21),(21,28),(20,27),(19,25),(18,24),(8,10),(2,4)] 452986587 3933135 F F)&&(Y [(24,25),(24,27),(25,28),(24,26),(28,35),(27,34),(26,33),(25,31),(24,30),(0,1),(0,3),(1,23),(3,22),(0,21),(4,19),(2,18),(2,6),(4,7),(3,9),(2,5),(1,10),(0,8)] 63366234171 520095711 (B 3583) (B 3583)&&Y [(22,28),(21,27),(19,25),(18,24)] 29444015835 28998108891 F F))&&((Y [(6,7),(8,28),(7,27),(6,24),(2,4),(0,3),(0,1)] 419430425 455 F F&&Y [(4,3),(3,1),(1,28),(28,35),(25,24),(24,26),(4,33),(3,32),(0,31),(2,30),(1,29),(4,10),(4,5),(3,9),(2,7),(1,6),(0,8)] 51254394927 520095711 (B 3583) (B 3583))&&(Y [(0,2),(24,26),(6,8),(4,34),(3,33),(2,32),(1,31),(0,30)] 33806092224 520095711 (B 3583) (B 3583)&&Y [(25,27),(25,26),(27,34),(26,33),(25,30),(1,3),(3,22),(1,21),(2,18),(2,7),(3,9),(2,4),(1,0),(0,8)] 26850099225 234881934 (B 4087) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((Y [(19,20),(19,1),(21,3),(20,34),(19,2),(3,33),(1,31),(2,22),(2,7),(3,9),(2,4),(1,8)] 27924103194 3670926 (B 4087) (B 4094)&&((B 3575)).all (fun a=>((B 4087)).contains a))&&(((B 3575)).all (fun a=>((B 4087)).contains a)&&Y [(26,35),(28,32),(28,29),(26,34),(24,30),(20,23),(20,22),(14,17),(14,16)] 40359055360 22906490880 (B 2043) (B 3835)))&&((Y [(2,35),(0,32),(4,30),(2,34),(0,29),(4,26),(2,24),(14,17),(14,12),(12,16),(4,20),(4,5),(2,18),(0,22)] 40349356069 22554169365 (B 2043) (B 3835)&&Y [(2,18),(1,19),(0,8),(20,6),(19,7),(18,34),(8,32),(7,31),(6,28),(2,26),(1,25),(0,22)] 23997186048 1835463 F F)&&(Y [(1,13),(7,2),(2,14),(2,6),(1,0),(0,12),(14,34),(13,32),(12,30),(8,28),(7,26),(6,24),(2,22),(1,20),(0,18)] 22906404864 29127 F F&&Y [(19,35),(31,23),(19,25),(19,17),(17,14),(25,12),(12,5),(23,20),(5,2),(20,32),(19,0),(17,26),(17,18),(14,30),(12,24),(5,22),(2,34),(0,28)] 39738298405 25087967232 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((Y [(27,29),(24,25),(9,8),(9,7),(8,15),(15,23),(7,20),(7,13),(9,18),(8,17),(7,12),(3,5),(0,1)] 630607909 234939278 (B 4091) (B 4091)&&((B 2043)).all (fun a=>((B 4091)).contains a))&&(Y [(24,25),(9,8),(8,7),(7,21),(7,13),(9,20),(8,18),(7,12),(0,1)] 221564941 234939278 (B 4091) (B 4091)&&Y [(14,13),(13,12),(14,8),(13,7),(7,6),(12,2),(13,1),(6,31),(12,25),(12,19),(14,30),(13,24),(12,18),(8,32),(7,26),(6,20),(2,34),(1,28),(0,22)] 1864135 25087967232 F F))&&((Y [(6,12),(12,21),(12,13),(8,20),(7,18),(6,15),(0,3),(0,1)] 3461133 29127 F F&&Y [(18,21),(21,20),(20,19),(18,6),(21,9),(20,8),(19,35),(18,7),(6,12),(12,33),(12,13),(9,32),(8,30),(7,23),(6,17),(0,5),(0,1)] 48330362925 3994575 F F)&&(Y [(7,6),(7,8),(6,1),(1,0),(1,2),(0,13),(13,12),(13,14),(12,34),(8,32),(7,31),(6,22),(2,20),(1,19),(0,16)] 23628177408 29127 F F&&Y [(34,35),(32,31),(31,33),(22,29),(20,27),(19,26),(18,24),(16,17),(14,13),(13,15)] 49073541120 24702185472 (B 3579) (B 3835))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((Y [(7,13),(6,12),(13,35),(12,33),(8,32),(7,17),(6,15),(1,5),(0,3)] 47244820524 29127 F F&&Y [(34,35),(32,33),(22,23),(20,21),(16,17),(14,15),(5,10),(3,8),(0,6)] 44034330665 22554170688 (B 3579) (B 3835))&&(Y [(9,8),(9,7),(8,33),(8,25),(7,32),(7,13),(9,30),(8,24),(7,12),(0,1)] 14176800781 234939278 (B 4091) (B 4091)&&Y [(7,1),(6,0),(1,13),(0,12),(13,35),(12,33),(8,32),(7,29),(6,27),(2,26),(1,17),(0,15)] 47983017984 29127 F F))&&((Y [(1,13),(7,2),(2,14),(2,6),(1,0),(0,12),(14,35),(13,32),(12,30),(8,29),(7,26),(6,24),(2,23),(1,20),(0,18)] 40358903808 29127 F F&&((B 3579)).all (fun a=>((B 4091)).contains a))&&(((B 3579)).all (fun a=>((B 4091)).contains a)&&((B 4091)).all (fun a=>a==8726282760||((B 3579)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((((B 4091)).all (fun a=>a==34905131040||((B 2043)).contains a)&&Y [(25,28),(25,26),(28,34),(27,33),(26,31),(25,30),(4,2),(1,22),(3,21),(2,19),(4,18),(4,7),(3,9),(2,0),(1,10),(0,8)] 28998107163 503318430 (B 4087) (B 4094))&&(Y [(19,21),(19,20),(21,34),(20,33),(19,31),(18,30),(13,16),(13,14),(1,10),(2,7),(3,9),(2,4),(1,8),(0,6)] 28991141595 3994575 F F&&Y [(20,22),(14,16),(8,10),(2,4)] 7190235 3994575 F F))&&((Y [(8,7),(7,14),(6,12),(14,28),(12,27),(8,25),(7,16),(6,15),(2,4),(0,3)] 436314138 29127 F F&&Y [(3,1),(4,2),(2,34),(1,33),(3,31),(4,30),(2,28),(1,27),(4,25),(3,26),(2,22),(2,14),(1,21),(1,8),(4,19),(3,18),(2,12),(1,6)] 28998219456 503441310 F F)&&(Y [(25,28),(25,26),(28,34),(27,33),(26,31),(25,30),(1,3),(3,4),(4,22),(13,16),(4,14),(1,21),(3,19),(2,18),(4,12),(4,7),(3,9),(2,0),(1,10),(0,8)] 28998217755 503441310 F F&&Y [(8,7),(7,14),(6,12),(14,22),(12,21),(8,19),(7,16),(6,15),(2,4),(0,3)] 6922266 29127 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((Y [(25,16),(25,19),(25,13),(25,10),(16,7),(12,4),(19,1),(12,0),(16,24),(13,30),(12,18),(10,28),(7,34),(6,22),(4,26),(1,32),(0,20)] 20401173715 25087967232 F F&&Y [(26,27),(27,34),(26,33),(25,30),(9,7),(8,14),(14,22),(7,21),(7,13),(9,18),(8,16),(7,12),(2,4),(0,1)] 26850201625 234939278 (B 4091) (B 4091))&&(Y [(9,7),(7,33),(8,31),(9,30),(7,27),(8,26),(9,25),(7,21),(7,14),(7,13),(9,3),(8,19),(7,2),(3,18),(2,12),(1,6)] 11814089408 234939278 (B 4091) (B 4091)&&(F).all (fun a=>a==258048||((B 4091)).contains a)))&&(((F).all (fun a=>a==16515072||((B 4087)).contains a)&&Y [(9,21),(8,20),(7,19)] 238608398 234939278 (B 4091) (B 4091))&&(Y [(6,12),(12,21),(8,20),(7,19),(6,15),(0,3)] 3727374 29127 F F&&((B 3963)).all (fun a=>((B 4091)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2:(((((B 3963)).all (fun a=>((B 4091)).contains a)&&((B 4091)).all (fun a=>a==4363141380||((B 3835)).contains a))&&(((B 4091)).all (fun a=>a==2181570690||((B 3963)).contains a)&&Y [(6,7),(18,19),(12,13),(9,33),(8,32),(7,31),(6,30),(0,1)] 16110120975 3994575 F F))&&((Y [(6,12),(12,33),(12,14),(12,13),(8,31),(7,2),(6,1),(2,30),(1,15),(0,9)] 11811205824 29127 F F&&Y [(6,12),(12,33),(12,13),(8,32),(7,30),(6,15),(0,3),(0,1)] 13958696973 29127 F F)&&(Y [(2,3),(2,1),(3,35),(0,20),(1,21),(3,19),(0,18),(2,32),(21,33),(20,31),(19,30),(18,29),(1,14),(14,13),(13,12),(12,27),(3,26),(0,25),(2,23),(1,17),(0,8),(3,9),(2,7),(1,6),(0,5)] 50176122926 16110121935 (B 4091) (B 4091)&&Y [(20,21),(21,28),(20,27),(19,25),(18,24),(14,16),(8,10),(2,4)] 453097179 3994575 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k9:(((Y [(8,7),(7,14),(6,12),(14,28),(12,27),(12,13),(8,24),(7,16),(6,15),(2,4),(0,3),(0,1)] 419532825 29127 F F&&Y [(0,2),(24,26),(12,14),(6,8),(4,34),(3,33),(2,32),(1,31),(0,30)] 33806219200 520222687 (B 3583) (B 3583))&&(Y [(6,8),(6,7),(8,21),(7,20),(6,18),(0,3),(0,1)] 3407885 455 F F&&Y [(21,33),(20,31),(18,30),(7,2),(3,9),(2,1),(1,8),(0,6)] 11811160779 3408717 (B 4093) (B 4094)))&&((Y [(19,21),(19,20),(21,34),(20,33),(19,31),(1,10),(2,7),(3,9),(2,4),(1,8)] 27917289114 3670926 (B 4093) (B 4094)&&((B 3581)).all (fun a=>((B 4093)).contains a))&&(((B 3581)).all (fun a=>((B 4093)).contains a)&&Y [(0,32),(6,8),(4,34),(3,33),(0,30),(1,31),(0,2)] 32212256670 28991031003 (B 3581) (B 3581))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((Y [(6,8),(9,33),(8,32),(6,31),(9,3),(8,0),(6,2),(6,7),(3,21),(2,18),(0,20),(0,1)] 15032386446 3408717 (B 4093) (B 4094)&&((B 3581)).all (fun a=>((B 4093)).contains a))&&(Y [(24,25),(10,22),(9,21),(8,20),(7,18),(0,1)] 494141469 503318430 (B 4094) (B 4094)&&Y [(24,25),(24,28),(25,26),(24,0),(28,1),(27,3),(26,35),(25,4),(24,2),(1,34),(3,33),(0,31),(4,30),(2,29),(2,6),(4,7),(3,9),(2,5),(1,10),(0,8)] 64340623419 520095711 (B 3583) (B 3583)))&&((Y [(28,31),(22,32),(19,26),(14,13),(16,30),(14,18),(13,24)] 23997276160 25087967232 F F&&Y [(7,1),(1,34),(7,31),(25,30),(7,2),(2,26),(8,22),(7,4),(1,28),(4,19),(2,18),(1,6)] 20406076608 369100182 (B 3967) (B 4094))&&(Y [(28,31),(22,19),(22,14),(22,13),(19,10),(19,8),(14,7),(16,30),(14,18),(13,24),(10,32),(8,20),(7,26)] 23991510400 25087967232 F F&&Y [(14,26),(13,25),(12,24)] 117440967 29127 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((Y [(1,25),(7,8),(8,34),(1,2),(25,32),(1,26),(8,6),(2,0),(1,24),(0,9),(9,30),(8,3),(7,28),(6,27),(3,22),(2,20),(1,18),(0,10)] 22906406208 251659215 F F&&Y [(3,1),(4,2),(2,34),(1,32),(3,31),(4,30),(2,28),(1,27),(4,25),(3,26),(2,22),(2,15),(2,14),(1,20),(1,9),(1,8),(4,19),(3,18),(2,12),(1,6)] 24702186944 503441310 F F)&&(Y [(4,1),(4,2),(1,34),(2,31),(4,30),(1,28),(4,25),(2,26),(1,22),(1,8),(4,19),(2,18),(1,6)] 20406076608 369100182 F F&&((B 3963)).all (fun a=>((B 4091)).contains a)))&&((((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3835)).all (fun a=>((B 4091)).contains a))&&(((B 4091)).all (fun a=>a==4363141380||((B 3835)).contains a)&&((B 4091)).all (fun a=>a==2181570690||((B 3963)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((((B 4091)).all (fun a=>a==17452565520||((B 3067)).contains a)&&Y [(2,35),(20,21),(21,29),(20,27),(19,26),(18,25),(14,13),(13,12),(12,17),(1,32),(3,33),(0,31),(2,30),(1,11),(0,8),(3,9),(2,7),(1,6),(0,5)] 50164067246 16110121935 (B 4091) (B 4091))&&(Y [(27,29),(21,23),(15,17),(9,11),(3,5)] 664697319 255652815 (B 4091) (B 4091)&&Y [(30,24),(0,32),(24,2),(24,26),(22,31),(20,1),(1,25),(2,34),(2,4),(1,18),(0,28)] 22906404885 25081937943 (B 4031) (B 4079)))&&((Y [(22,28),(21,27),(19,25),(18,24)] 29444126427 28998219483 F F&&Y [(34,35),(28,29),(22,23),(16,17),(10,11)] 42540628416 25088062912 (B 4091) (B 4091))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2031)).all (fun a=>((B 2047)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((((B 2039)).all (fun a=>((B 4087)).contains a)&&((B 2045)).all (fun a=>((B 2047)).contains a))&&(((B 2046)).all (fun a=>((B 4094)).contains a)&&((B 3063)).all (fun a=>((B 4087)).contains a)))&&((((B 3069)).all (fun a=>((B 4093)).contains a)&&((B 3551)).all (fun a=>((B 4063)).contains a))&&(((B 3551)).all (fun a=>((B 4063)).contains a)&&((B 3551)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((((B 3567)).all (fun a=>((B 3583)).contains a)&&((B 3567)).all (fun a=>((B 3583)).contains a))&&(((B 3567)).all (fun a=>((B 3583)).contains a)&&((B 3567)).all (fun a=>((B 3583)).contains a)))&&((((B 3579)).all (fun a=>((B 4091)).contains a)&&((B 3579)).all (fun a=>((B 4091)).contains a))&&(((B 3579)).all (fun a=>((B 4091)).contains a)&&((B 3579)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((((B 3582)).all (fun a=>((B 3583)).contains a)&&((B 3582)).all (fun a=>((B 4094)).contains a))&&(((B 3582)).all (fun a=>((B 4094)).contains a)&&!g9 15987642219 E2))&&((((B 3831)).all (fun a=>((B 4087)).contains a)&&((B 3837)).all (fun a=>((B 4093)).contains a))&&(((B 3838)).all (fun a=>((B 4094)).contains a)&&((B 3959)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 3963)).all (fun a=>((B 4091)).contains a)&&((B 3963)).all (fun a=>((B 4091)).contains a))&&(((B 3963)).all (fun a=>((B 4091)).contains a)&&((B 3963)).all (fun a=>((B 4091)).contains a)))&&((((B 3966)).all (fun a=>((B 4094)).contains a)&&((B 3999)).all (fun a=>((B 4031)).contains a))&&(((B 4015)).all (fun a=>((B 4031)).contains a)&&((B 4023)).all (fun a=>((B 4031)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u8:((((B 4027)).all (fun a=>((B 4091)).contains a)&&(((B 4027)).all (fun a=>((B 4091)).contains a)&&((B 4027)).all (fun a=>((B 4091)).contains a)))&&(((B 4029)).all (fun a=>((B 4093)).contains a)&&(((B 4030)).all (fun a=>((B 4094)).contains a)&&!g9 15987642219 E3)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kG:c3.all (kB 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kH:g0.all (kC 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kI:kL.all (kD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kJ:kM.all (kE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kK:kN.all (kF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:gD.all (eB 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:gE.all (eC 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:gF.all (eD 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:gG.all (eE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:gH.all (eF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:gI.all (eG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:gJ.all (eH 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:gK.all (eI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:gL.all (eJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:gM.all (eK 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:gN.all (eL 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:gO.all (eM 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:gP.all (eN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:gQ.all (eO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:gR.all (eP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:gS.all (eQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:gT.all (eR 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:gU.all (eS 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:gV.all (eT 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fV:gW.all (eU 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:Qw.all (Ok 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:Qx.all (Ol 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:Qy.all (Om 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gk:T9=x6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fj:(x6.take 2).all (x4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fk:(x6.drop 2).all (x4 9)=true:=by decide +kernel
lemma Hv:x6.all (x4 9)=true:=n1 x6 (x4 9) 2 Fj Fk
lemma Qr:T9.all (x4 9)=true:=z9 Gk Hv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:Qz.all (On 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:Ra.all (Oo 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gl:U0=x7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fl:(x7.take 2).all (x5 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fm:(x7.drop 2).all (x5 9)=true:=by decide +kernel
lemma Hw:x7.all (x5 9)=true:=n1 x7 (x5 9) 2 Fl Fm
lemma Qu:U0.all (x5 9)=true:=z9 Gl Hw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:Ij.all (Gy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:Ik.all (Gz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:Il.all (Ha 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ez:N8=q6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:(q6.take 4).all (l5 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma El:(q6.drop 4).all (fun s=>!g9 6710887747 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dp:(z7.take 40).all (l5 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dq:(z7.drop 40).all (l5 8)=true:=by decide +kernel
lemma Eb:z7.all (l5 8)=true:=n1 z7 (l5 8) 40 Dp Dq
lemma Eq:(q6.drop 4).all (l5 9)=true:=C4 25081939415 6710887747 18371051668 0xffffffffffffffff 9150170671482912 6 (q6.drop 4) El Eb
lemma Fq:q6.all (l5 9)=true:=n1 q6 (l5 9) 4 Ep Eq
lemma Hu:N8.all (l5 9)=true:=z9 Ez Fq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fW:gX.all (eV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fX:gY.all (eW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fY:gZ.all (eX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:hB.all (eY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:hC.all (eZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:hE.all (fA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:hG.all (fB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:Ye.all (Vy 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:Yf.all (Vz 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:Yg.all (Wa 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:Yh.all (Wb 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:Yi.all (Wc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:Yj.all (Wd 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:Yk.all (We 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:Yl.all (Wf 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:Ym.all (Wg 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:Yn.all (Wh 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:Yo.all (Wi 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Yp.all (Wj 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Yq.all (Wk 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Yr.all (Wl 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Ys.all (Wm 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma He:Hx.all (Gm 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hf:Hy.all (Gn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hg:Hz.all (Go 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Yt.all (Wn 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Yu.all (Wo 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Yv.all (Wp 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hh:Ia.all (Gp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hi:Ib.all (Gq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hj:Ic.all (Gr 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Yw.all (Wq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:Id.all (Gs 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:Ie.all (Gt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:If.all (Gu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Yx.all (Wr 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:Yy.all (Ws 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:Yz.all (Wt 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Za.all (Wu 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Zb.all (Wv 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Zc.all (Ww 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:Zd.all (Wx 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Ze.all (Wy 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Zf.all (Wz 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Zg.all (Xa 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hn:Ig.all (Gv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:Ih.all (Gw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:Ii.all (Gx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ey:N7=q5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:(q5.take 1).all (fun s=>!g9 6716130624 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:(z6.take 17).all (l4 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Do:(z6.drop 17).all (l4 8)=true:=by decide +kernel
lemma Ea:z6.all (l4 8)=true:=n1 z6 (l4 8) 17 Dn Do
lemma En:(q5.take 1).all (l4 9)=true:=C4 25088062912 6716130624 18371932288 0xffffffffffffffffffffffff 2233928386592 6 (q5.take 1) Ek Ea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:(q5.drop 1).all (l4 9)=true:=by decide +kernel
lemma Fp:q5.all (l4 9)=true:=n1 q5 (l4 9) 1 En Eo
lemma Hq:N7.all (l4 9)=true:=z9 Ey Fp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:(let inpw:=Ju;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:(let inpw:=Jv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:(let inpw:=Jw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:(let inpw:=Jx;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:(let inpw:=Jy;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:(let inpw:=Jz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(let inpw:=Ka;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:(let inpw:=Kb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:(let inpw:=Kc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Kd;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Ke;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149861 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 13 0 (Nat.sub 149861 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Kf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Kg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Kh;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Ki;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566821 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 613566821 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Kj;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39268272421 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 13 0 (Nat.sub 39268272421 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Kk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Kl;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 596523235 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Km;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:(let inpw:=Kn;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630343973 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 630343973 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fe:(A3.take 15).all (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ff:(A3.drop 15).all (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Pl:A3.all (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws)=true:=n1 A3 (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 s.ls s.pz s.ws) 15 Fe Ff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Ko;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:(let inpw:=Kp;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Kq;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Kr;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Ks;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=Kt;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Ku;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:(let inpw:=Kv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:(let inpw:=Kw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:(let inpw:=Kx;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:(let inpw:=Ky;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 596523235 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:(let inpw:=Kz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:(let inpw:=La;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:(let inpw:=Lb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(let inpw:=Lc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(let inpw:=Ld;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(let inpw:=Le;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(let inpw:=Lf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 596523235 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(let inpw:=Lg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:(let inpw:=Lh;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(let inpw:=Li;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(let inpw:=Lj;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(let inpw:=Lk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:(let inpw:=Ll;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fg:(v3.take 4).all (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fh:((v3.drop 4).take 1).all (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fi:(v3.drop 5).all (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Qk:v3.all (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws)=true:=n1 v3 (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws) 4 Fg (Ev v3 (fun s=>!N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws) 4 1 Fh Fi)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:(let inpw:=Lm;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(let inpw:=Ln;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:(let inpw:=Lo;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 1430 F 3:=b3 jW a1 kG
lemma s1:H 369100182 (B 4094) 6:=b3 jX (G (a5 4094 (a4 s0)) a1) kH
lemma f3:H 20719861779 (B 4079) 6:=Z (M':=369100182) (A':=(B 4094)) [(25,26),(28,1),(26,34),(25,4),(4,2),(1,31),(2,30),(4,24),(4,7),(2,0),(1,10),(0,8)] (a2 (c2 p6)) s1
lemma kO:H 23991418902 (B 4079) 6:=Z (M':=369100182) (A':=(B 4094)) [(7,10),(10,34),(8,32),(7,31),(4,25),(2,26),(1,28)] (a3 (c2 p6)) s1
lemma B5:H 22900899861 (B 4094) 5:=b3 jY a1 kI
lemma kP:H 22900899861 (B 4079) 5:=Z (M':=22900899861) (A':=(B 4094)) [(28,0),(26,4),(24,2),(4,30),(2,34),(0,32)] (a2 (b7 p6)) B5
lemma y6:H 25081937943 (B 4079) 8:=b3 jZ (G f3 (G kO (G kP a1))) kJ
lemma kQ:H 57797509173 (B 4063) 8:=Z (M':=25081937943) (A':=(B 4079)) [(25,35),(25,31),(28,32),(26,34),(25,29),(24,30),(2,4),(1,5)] (a3 (b7 p6)) y6
lemma B6:H 1835015 F 3:=Z (M':=1430) (A':=F) [(1,20),(4,19),(2,18),(4,0),(2,7),(1,10),(0,8)] (a2 (b8 p6)) s0
lemma w1:H 1835463 (B 4094) 6:=b3 kA (G (a5 4094 (a4 B6)) a1) kK
lemma hH:H 39738146853 (B 4094) 6:=Z (M':=1835463) (A':=(B 4094)) [(18,19),(20,8),(19,35),(18,7),(8,32),(7,30),(6,23),(0,5),(0,1)] (a3 (b8 p6)) w1
lemma hI:H 7518027783 (B 4094) 6:=Z (M':=1835463) (A':=(B 4094)) [(6,7),(18,19),(8,32),(7,31),(6,30),(0,1)] (a2 (b9 p6)) w1
lemma k4:H 455 F 3:=b3 dA a1 fC
lemma hJ:H 7516192775 F 3:=Z (M':=455) (A':=F) [(6,7),(8,32),(7,31),(6,30),(0,1)] (a3 (b9 p6)) k4
lemma v7:H 7516193223 F 5:=b3 dB (G hJ a1) fD
lemma hO:H 40812150822 F 5:=Z (M':=7516193223) (A':=F) [(30,35),(6,8),(6,7),(8,23),(7,20),(6,19),(0,5)] (a2 (c2 p7)) v7
lemma Ap:H 1495 F 4:=b3 dC (G s0 a1) fE
lemma hQ:H 41875931175 F 4:=Z (M':=1495) (A':=F) [(1,0),(1,2),(4,35),(0,32),(2,31),(1,30),(4,10),(4,5),(2,7),(1,6),(0,8)] (a3 (c2 p7)) Ap
lemma hU:H 10223655 F 4:=Z (M':=1495) (A':=F) [(0,1),(4,2),(1,23),(0,20),(2,19),(4,18),(4,6),(4,5),(2,7),(1,10),(0,8)] (a2 (b7 p7)) Ap
lemma q7:H 41886154791 (B 4094) 8:=b3 dD (G hH (G hI (G (a5 4094 (a4 hO)) (G (a5 4094 (a4 hQ)) (G (a5 4094 (a4 hU)) a1))))) fF
lemma F4:H 41439725990 (B 2047) 8:=Z (M':=41886154791) (A':=(B 4094)) [(29,0),(0,30),(20,18),(0,26),(20,25),(0,11),(18,8),(11,1),(8,31),(0,19),(2,35),(1,23),(0,7)] (a3 (b7 p7)) q7
lemma y1:H 57996214326 (B 4087) 8:=Z (M':=41886154791) (A':=(B 4094)) [(31,32),(30,34),(0,22),(5,23),(0,18),(2,19),(1,20),(0,4)] (a2 (b8 p7)) q7
lemma hV:H 6442451334 F 3:=Z (M':=455) (A':=F) [(6,32),(2,7),(0,31)] (a3 (b8 p7)) k4
lemma hW:H 7516221895 (B 4027) 7:=b3 dE (G (a5 4027 (a4 hV)) a1) fG
lemma hX:H 7516221895 (B 3835) 7:=Z (M':=7516221895) (A':=(B 4027)) [(12,14),(12,13),(8,0),(7,2),(6,1),(2,30),(1,32),(0,31)] (a2 (b9 p7)) hW
lemma y2:H 1864135 (B 3835) 7:=b3 dF (G (a5 3835 (a4 k4)) a1) fH
lemma hY:H 7518056455 (B 3835) 7:=Z (M':=1864135) (A':=(B 3835)) [(6,7),(18,19),(12,13),(8,32),(7,31),(6,30),(0,1)] (a3 (b9 p7)) y2
lemma g4:H 29127 F 4:=b3 dG (G k4 a1) fI
lemma y3:H 58254 F 4:=Z (M':=29127) (A':=F) [(12,15),(6,9),(0,3)] (a2 (c2 l6)) g4
lemma m2:H 234939278 (B 4091) 6:=b3 dH (G (a5 4091 (a4 y3)) a1) fJ
lemma y4:H 7518056896 (B 4091) 6:=Z (M':=234939278) (A':=(B 4091)) [(9,8),(8,7),(7,32),(9,31),(8,30),(7,27),(9,26),(8,25),(7,20),(7,15),(7,14),(7,13),(9,19),(8,3),(7,2),(3,18),(2,12),(1,6)] (a3 (c2 l6)) m2
lemma Aq:H 7518056903 (B 3835) 9:=b3 dI (G hX (G hY (G y2 (G (b4 (a2 (b7 l6)) y4) a1)))) fK
lemma hZ:H 41439881638 (B 2043) 9:=Z (M':=7518056903) (A':=(B 3835)) [(2,35),(20,29),(19,26),(18,25),(14,13),(13,12),(12,17),(1,32),(0,31),(2,30),(1,11),(0,8),(2,7),(1,6),(0,5)] (a3 (b7 l6)) Aq
lemma iA:H 22900899861 (B 3999) 7:=b3 dJ a1 fL
lemma iB:H 23622321558 (B 3967) 6:=Z (M':=1835463) (A':=(B 4094)) [(18,6),(18,0),(6,34),(0,32),(18,31),(6,20),(6,10),(0,19),(2,7),(0,4)] (a2 (b8 l6)) w1
lemma iC:H 20401095891 (B 3967) 6:=Z (M':=1835463) (A':=(B 4094)) [(19,1),(1,34),(19,31),(7,30),(1,20),(1,10),(7,2),(1,8),(2,18),(2,4),(1,0),(0,6)] (a3 (b8 l6)) w1
lemma Ar:H 24696063447 (B 3967) 8:=b3 dK (G iB (G iC (G (a5 3967 (a4 v7)) a1))) fM
lemma m3:H 369100182 F 5:=b3 dL (G s0 a1) fN
lemma iD:H 22554083349 F 5:=Z (M':=369100182) (A':=F) [(26,28),(28,34),(26,32),(25,30),(8,10),(10,22),(8,20),(7,18),(2,4),(0,1)] (a2 (b9 l6)) m3
lemma iE:H 20406075411 F 5:=Z (M':=369100182) (A':=F) [(25,28),(25,26),(28,34),(26,31),(25,30),(4,2),(1,22),(2,19),(4,18),(4,7),(2,0),(1,10),(0,8)] (a3 (b9 l6)) m3
lemma m4:H 1835463 F 5:=b3 dM (G B6 a1) fO
lemma As:H 7518027783 F 5:=Z (M':=1835463) (A':=F) [(6,7),(18,19),(8,32),(7,31),(6,30),(0,1)] (a2 (c2 p8)) m4
lemma iF:H 23628087318 F 5:=Z (M':=1835463) (A':=F) [(7,6),(7,8),(6,1),(1,0),(0,2),(2,34),(8,32),(7,31),(6,22),(0,19),(2,18),(1,20),(0,4)] (a3 (c2 p8)) m4
lemma iG:H 5767190 F 3:=Z (M':=1430) (A':=F) [(10,22),(8,20),(7,19)] (a2 (b7 p8)) s0
lemma At:H 5505045 F 3:=Z (M':=1430) (A':=F) [(10,22),(8,20),(7,18),(0,1)] (a3 (b7 p8)) s0
lemma iH:H 4980755 F 3:=Z (M':=1430) (A':=F) [(4,2),(1,22),(2,19),(4,18),(4,7),(2,0),(1,10),(0,8)] (a2 (b8 p8)) s0
lemma F5:H 24702091287 F 7:=b3 dN (G iD (G iE (G As (G iF (G iG (G At (G iH (G B6 a1)))))))) fP
lemma Au:H 20719862995 F 7:=Z (M':=24702091287) (A':=F) [(18,28),(28,22),(22,4),(4,34),(22,25),(4,24),(4,10),(18,7),(10,20),(7,2),(2,32),(4,19),(2,6),(0,31)] (a3 (b8 p8)) F5
lemma Av:H 910 F 3:=Z (M':=455) (A':=F) [(6,9),(0,3)] (a2 (b9 p8)) k4
lemma v8:H 234881934 (B 4094) 5:=b3 dO (G (a5 4094 (a4 Av)) a1) fQ
lemma iI:H 352322901 (B 4031) 5:=Z (M':=234881934) (A':=(B 4094)) [(8,28),(24,2),(9,10),(8,27),(6,3),(3,7),(3,4),(2,25),(0,1)] (a3 (b9 p8)) v8
lemma iJ:H 22548579669 (B 4031) 5:=Z (M':=234881934) (A':=(B 4094)) [(26,8),(8,34),(26,32),(2,30),(8,27),(8,10),(8,9),(2,6),(6,3),(3,25),(3,4),(2,7),(0,1)] (a2 (c2 p9)) v8
lemma iK:H 22900899861 (B 4031) 5:=Z (M':=22900899861) (A':=(B 4094)) [(28,32),(4,30),(2,24)] (a3 (c2 p9)) B5
lemma iL:H 318768339 F 5:=Z (M':=1835463) (A':=F) [(20,28),(19,25),(18,24),(8,10),(2,4)] (a2 (b7 p9)) m4
lemma iM:H 385877463 F 6:=b3 dP (G iL (G m3 a1)) fR
lemma iN:H 25081939392 F 6:=Z (M':=385877463) (A':=F) [(0,2),(24,26),(6,8),(4,34),(2,32),(1,31),(0,30)] (a3 (b7 p9)) iM
lemma Aw:H 20401095891 F 5:=Z (M':=1835463) (A':=F) [(19,20),(20,34),(19,31),(18,30),(1,10),(2,7),(2,4),(1,8),(0,6)] (a2 (b8 p9)) m4
lemma iO:H 7516221447 F 4:=Z (M':=29127) (A':=F) [(6,7),(12,13),(8,32),(7,31),(6,30),(0,1)] (a3 (b8 p9)) g4
lemma iP:H 7516221888 F 4:=Z (M':=29127) (A':=F) [(6,8),(8,7),(12,14),(12,13),(8,0),(7,2),(6,1),(2,32),(1,31),(0,30)] (a2 (b9 p9)) g4
lemma Ax:H 7516221895 F 6:=b3 dQ (G v7 (G iO (G iP (G g4 a1)))) fS
lemma Ay:H 7633633735 F 6:=Z (M':=7516221895) (A':=F) [(14,26),(13,25),(12,24)] (a3 (b9 p9)) Ax
lemma iQ:H 7516193223 (B 3807) 7:=b3 dR (G (a5 3807 (a4 k4)) a1) fT
lemma Az:H 23991420310 F 7:=Z (M':=24702091287) (A':=F) [(19,31),(31,1),(1,28),(28,22),(22,34),(19,4),(22,26),(19,25),(19,10),(4,8),(10,20),(8,32),(1,2),(4,18),(2,30),(1,0),(0,7)] (a2 (c2 q0)) F5
lemma Ba:H 23622321558 F 5:=Z (M':=1835463) (A':=F) [(7,6),(7,8),(6,34),(8,32),(7,31),(6,1),(8,0),(7,2),(6,10),(0,19),(2,18),(1,20),(0,4)] (a3 (c2 q0)) m4
lemma Bb:H 23991418902 F 5:=Z (M':=369100182) (A':=F) [(7,10),(10,34),(8,32),(7,31),(4,25),(2,26),(1,28)] (a2 (b7 q0)) m3
lemma Bc:H 23991420288 F 5:=Z (M':=1835463) (A':=F) [(2,0),(2,1),(0,20),(2,18),(1,19),(20,34),(19,32),(18,31),(0,8),(8,6),(6,28),(2,26),(1,25),(0,10)] (a3 (b7 q0)) m4
lemma iR:H 22548579669 (B 3839) 5:=Z (M':=234881934) (A':=(B 4094)) [(25,7),(7,34),(1,32),(25,30),(7,27),(7,10),(1,3),(7,6),(6,9),(3,26),(3,4),(1,0),(0,8)] (a2 (b8 q0)) v8
lemma iS:H 20719861779 (B 3071) 6:=Z (M':=369100182) (A':=(B 4094)) [(2,8),(8,26),(2,1),(26,34),(7,25),(1,31),(8,30),(7,24),(2,0),(1,10),(0,28)] (a3 (b8 q0)) s1
lemma iT:H 23991418902 (B 3071) 6:=Z (M':=369100182) (A':=(B 4094)) [(4,10),(28,1),(4,25),(25,7),(10,34),(1,32),(7,31),(4,2),(2,26),(1,8)] (a2 (b9 q0)) s1
lemma iU:H 22900899861 (B 3071) 5:=Z (M':=22900899861) (A':=(B 4094)) [(4,34),(28,0),(4,24),(24,30),(4,2),(2,26),(0,32)] (a3 (b9 q0)) B5
lemma iV:H 25081937943 (B 3071) 8:=b3 dS (G iS (G iT (G iU a1))) fU
lemma iW:H 318768339 (B 3071) 6:=Z (M':=1835463) (A':=(B 4094)) [(1,28),(19,25),(7,24),(0,10),(7,18),(2,4),(1,20),(0,8)] (a2 (c2 q1)) w1
lemma iX:H 23991420288 (B 3071) 6:=Z (M':=1835463) (A':=(B 4094)) [(2,20),(8,1),(2,7),(1,19),(20,34),(19,32),(7,31),(8,6),(7,18),(6,28),(2,26),(1,25),(0,10)] (a3 (c2 q1)) w1
lemma iY:H 39738146853 F 5:=Z (M':=1835463) (A':=F) [(18,19),(20,8),(19,35),(18,7),(8,32),(7,30),(6,23),(0,5),(0,1)] (a2 (b7 q1)) m4
lemma iZ:H 39728447525 F 3:=Z (M':=1430) (A':=F) [(4,35),(1,32),(2,30),(4,10),(4,5),(2,7),(1,0),(0,8)] (a3 (b7 q1)) s0
lemma jA:H 41886154791 (B 4031) 7:=b3 dT (G (a5 4031 (a4 iY)) (G (a5 4031 (a4 As)) (G (a5 4031 (a4 iZ)) (G (a5 4031 (a4 B6)) a1)))) fV
lemma jB:H 24696063447 (B 3071) 7:=Z (M':=41886154791) (A':=(B 4031)) [(34,30),(31,32),(30,35),(10,0),(8,1),(7,2),(6,5),(5,4),(4,18),(2,19),(1,20),(0,23)] (a2 (b8 q1)) jA
lemma jC:H 352322901 (B 3071) 5:=Z (M':=234881934) (A':=(B 4094)) [(1,28),(25,24),(24,7),(7,3),(7,10),(1,27),(7,6),(6,9),(3,2),(3,4),(2,26),(1,0),(0,8)] (a3 (b8 q1)) v8
lemma Sz:U 25081939415 (B 3999) 9 []:=e4 Tk (G iA a1) Qo
lemma Ta:U 25081939415 (B 4015) 9 [67645734912]:=e4 Tl (G (b4 (a2 (b9 q1)) y6) a1) Qp
lemma Tb:U 25081939415 (B 3903) 9 [1056964608,67645734912]:=e4 Tm (G (b4 (a3 (b9 q1)) Ar) a1) Qq
lemma Tc:U 25081939415 (B 4031) 9 [2181570690,1056964608,67645734912]:=e4 Tn (G (a5 4031 (a4 Au)) (G iI (G iJ (G (a5 4031 (a4 v7)) (G iK (G (a5 4031 (a4 iN)) (G (a5 4031 (a4 Aw)) (G (a5 4031 (a4 Ay)) a1)))))))) Qr
lemma Td:U 25081939415 (B 4031) 9 [1056964608,67645734912]:=f5 2181570690 (a2 (c2 q2)) Tb Tc
lemma Te:U 25081939415 (B 4031) 9 [67645734912]:=f5 1056964608 (a3 (c2 q2)) Ta Td
lemma Tf:U 25081939415 (B 4031) 9 []:=f5 67645734912 (a2 (b7 q2)) Sz Te
lemma Tg:U 25081939415 (B 3807) 9 [1090785345]:=e4 To (G iQ a1) Qs
lemma Th:U 25081939415 (B 3823) 9 [67645734912,1090785345]:=e4 Tp (G (b4 (a3 (b7 q2)) y6) a1) Qt
lemma Ti:U 25081939415 (B 3839) 9 [1056964608,67645734912,1090785345]:=e4 Tq (G (a5 3839 (a4 Az)) (G (a5 3839 (a4 Ba)) (G (a5 3839 (a4 m3)) (G (a5 3839 (a4 v7)) (G (a5 3839 (a4 Bb)) (G (a5 3839 (a4 Bc)) (G iR a1))))))) Qu
lemma Ji:U 25081939415 (B 3839) 9 [67645734912,1090785345]:=f5 1056964608 (a2 (b8 q2)) Th Ti
lemma Jj:U 25081939415 (B 3839) 9 [1090785345]:=f5 67645734912 (a3 (b8 q2)) Tg Ji
lemma Jk:U 25081939415 (B 3951) 9 [4363141380,1090785345]:=e4 Og (G (b4 (a2 (b9 q2)) y6) a1) Hr
lemma Jl:U 25081939415 (B 3967) 9 [1056964608,4363141380,1090785345]:=e4 Oh (G Ar a1) Hs
lemma Jm:U 25081939415 (B 3967) 9 [4363141380,1090785345]:=f5 1056964608 (a3 (b9 q2)) Jk Jl
lemma Jn:U 25081939415 (B 3071) 9 [2181570690,4363141380,1090785345]:=e4 Oi (G iV (G iW (G iX (G jB (G jC a1))))) Ht
lemma Jo:U 25081939415 F 9 [17452565520,2181570690,4363141380,1090785345]:=e4 Oj (G Au (G Az (G Ay (G Ba (G m3 (G Bb (G Bc (G Aw (G v7 a1))))))))) Hu
lemma Jp:U 25081939415 F 9 [2181570690,4363141380,1090785345]:=f5 17452565520 (a2 (c2 q3)) Jn Jo
lemma Jq:U 25081939415 F 9 [4363141380,1090785345]:=f5 2181570690 (a3 (c2 q3)) Jm Jp
lemma Jr:U 25081939415 F 9 [1090785345]:=f5 4363141380 (a2 (b7 q3)) Jj Jq
lemma Js:U 25081939415 F 9 []:=f5 1090785345 (a3 (b7 q3)) Tf Jr
lemma g7:H 25081939415 F 9:=q8 Js
lemma Bd:H 23991510400 (B 3067) 7:=Z (M':=1864135) (A':=(B 3835)) [(2,0),(0,1),(1,20),(0,18),(2,19),(20,34),(19,32),(18,31),(1,14),(14,12),(12,28),(0,8),(8,6),(6,26),(2,25),(1,16),(0,10)] (a2 (b8 q3)) y2
lemma jD:H 5059795 (B 3067) 7:=Z (M':=1864135) (A':=(B 3835)) [(20,22),(14,16),(8,10),(2,4)] (a3 (b8 q3)) y2
lemma jE:H 21815623680 F 3:=Z (M':=455) (A':=F) [(7,1),(1,8),(1,6),(8,34),(7,32),(6,28),(2,26),(1,22),(0,20)] (a2 (b9 q3)) k4
lemma F6:H 22906490880 (B 3835) 6:=b3 dU (G (a5 3835 (a4 jE)) a1) fW
lemma jF:H 22906490880 (B 3067) 6:=Z (M':=22906490880) (A':=(B 3835)) [(28,32),(26,34),(24,30),(20,22),(14,16)] (a3 (b9 q3)) F6
lemma jG:H 22900899861 (B 3839) 5:=Z (M':=22900899861) (A':=(B 4094)) [(24,34),(4,26),(0,32)] (a2 (c2 q4)) B5
lemma jH:H 22900985877 (B 3835) 6:=b3 dV (G (b4 (a3 (c2 q4)) jG) a1) fX
lemma jI:H 22900985877 (B 3067) 6:=Z (M':=22900985877) (A':=(B 3835)) [(28,32),(26,34),(24,30),(14,16),(2,4)] (a2 (b7 q4)) jH
lemma Be:H 22554169365 (B 3835) 6:=b3 dW (G (a5 3835 (a4 At)) a1) fY
lemma jJ:H 357912597 (B 3067) 6:=Z (M':=22554169365) (A':=(B 3835)) [(28,26),(28,32),(26,34),(24,30),(20,22),(14,16),(2,4)] (a3 (b7 q4)) Be
lemma jK:H 22906490901 (B 3067) 8:=b3 dX (G jF (G jI (G jJ a1))) fZ
lemma F7:H 24696063447 (B 4093) 8:=Z (M':=41886154791) (A':=(B 4094)) [(34,30),(31,32),(30,35),(10,0),(8,1),(7,2),(6,5),(5,4),(4,18),(2,19),(1,20),(0,23)] (a2 (b8 q4)) q7
lemma F8:H 3670926 (B 4094) 5:=b3 dY (G (a5 4094 (a4 Av)) a1) gA
lemma jL:H 436209306 (B 4094) 5:=Z (M':=3670926) (A':=(B 4094)) [(20,21),(21,28),(20,27),(19,25),(8,10),(2,4)] (a3 (b8 q4)) F8
lemma B3:H 503318430 (B 4094) 7:=b3 dZ (G s1 (G v8 (G jL a1))) gB
lemma jM:H 28998108864 (B 4063) 7:=Z (M':=503318430) (A':=(B 4094)) [(4,3),(3,1),(3,2),(1,34),(4,33),(2,31),(3,30),(1,28),(4,27),(3,25),(2,26),(1,22),(1,8),(4,21),(3,19),(2,18),(1,6)] (a2 (b9 q4)) B3
lemma jN:H 49073356845 (B 4063) 7:=Z (M':=503318430) (A':=(B 4094)) [(4,1),(3,2),(1,28),(28,35),(2,25),(25,33),(2,26),(4,32),(3,30),(1,29),(2,24),(4,10),(4,5),(3,9),(2,7),(1,0),(0,8)] (a3 (b9 q4)) B3
lemma jO:H 20406076627 F 7:=Z (M':=24702091287) (A':=F) [(10,7),(18,34),(10,20),(7,2),(2,32),(4,19),(2,6),(0,31)] (a2 (c2 n3)) F5
lemma B4:H 503318430 F 6:=b3 eA (G m3 a1) gC
lemma jP:H 28998108864 F 6:=Z (M':=503318430) (A':=F) [(4,3),(3,1),(3,2),(1,34),(4,33),(2,31),(3,30),(1,28),(4,27),(3,25),(2,26),(1,22),(1,8),(4,21),(3,19),(2,18),(1,6)] (a3 (c2 n3)) B4
lemma jQ:H 1573254 F 3:=Z (M':=1430) (A':=F) [(10,20),(4,19),(2,7)] (a2 (b7 n3)) s0
lemma E5:H 3670926 F 4:=b3 Uv (G jQ a1) Xb
lemma A7:H 3933135 F 6:=b3 Uw (G m4 (G E5 a1)) Xc
lemma Zh:H 28991031003 F 6:=Z (M':=3933135) (A':=F) [(19,21),(19,20),(21,34),(20,33),(19,31),(18,30),(1,10),(2,7),(3,9),(2,4),(1,8),(0,6)] (a3 (b7 n3)) A7
lemma Zi:H 7079643 F 6:=Z (M':=3933135) (A':=F) [(20,22),(8,10),(2,4)] (a2 (b8 n3)) A7
lemma Zj:H 28998107163 F 6:=Z (M':=503318430) (A':=F) [(25,28),(25,26),(28,34),(27,33),(26,31),(25,30),(4,2),(1,22),(3,21),(2,19),(4,18),(4,7),(3,9),(2,0),(1,10),(0,8)] (a3 (b8 n3)) B4
lemma Zk:H 27924103194 F 4:=Z (M':=3670926) (A':=F) [(19,20),(19,1),(21,3),(20,34),(19,2),(3,33),(1,31),(2,22),(2,7),(3,9),(2,4),(1,8)] (a2 (b9 n3)) E5
lemma Zl:H 6817434 F 4:=Z (M':=3670926) (A':=F) [(20,22),(8,10),(2,4)] (a3 (b9 n3)) E5
lemma x8:H 28998108891 F 8:=b3 Ux (G jO (G jP (G Zh (G Zi (G Zj (G Zk (G Zl a1))))))) Xd
lemma A8:H 32723435550 F 8:=Z (M':=28998108891) (A':=F) [(0,32),(22,21),(21,18),(22,10),(21,9),(19,7),(18,28),(10,27),(9,26),(7,25),(6,20),(4,34),(3,33),(0,30),(1,31),(0,2)] (a2 (c2 n4)) x8
lemma Zm:H 452986587 F 6:=Z (M':=3933135) (A':=F) [(20,21),(21,28),(20,27),(19,25),(18,24),(8,10),(2,4)] (a3 (c2 n4)) A7
lemma Zn:H 251659215 (B 3583) 6:=b3 Uy (G (a5 3583 (a4 k4)) a1) Xe
lemma t6:H 520095711 (B 3583) 8:=b3 Uz (G (a5 3583 (a4 B4)) (G (a5 3583 (a4 Zm)) (G Zn a1))) Xf
lemma Zo:H 63366234171 (B 3583) 8:=Z (M':=520095711) (A':=(B 3583)) [(24,25),(24,27),(25,28),(24,26),(28,35),(27,34),(26,33),(25,31),(24,30),(0,1),(0,3),(1,23),(3,22),(0,21),(4,19),(2,18),(2,6),(4,7),(3,9),(2,5),(1,10),(0,8)] (a2 (b7 n4)) t6
lemma X3:H 29444015835 F 8:=Z (M':=28998108891) (A':=F) [(22,28),(21,27),(19,25),(18,24)] (a3 (b7 n4)) x8
lemma Zp:H 419430425 F 3:=Z (M':=455) (A':=F) [(6,7),(8,28),(7,27),(6,24),(2,4),(0,3),(0,1)] (a2 (b8 n4)) k4
lemma E6:H 31625052189 (B 3583) 7:=b3 Va (G (a5 3583 (a4 Zp)) a1) Xg
lemma X4:H 51254394927 (B 3583) 8:=Z (M':=520095711) (A':=(B 3583)) [(4,3),(3,1),(1,28),(28,35),(25,24),(24,26),(4,33),(3,32),(0,31),(2,30),(1,29),(4,10),(4,5),(3,9),(2,7),(1,6),(0,8)] (a3 (b8 n4)) t6
lemma X5:H 33806092224 (B 3583) 8:=Z (M':=520095711) (A':=(B 3583)) [(0,2),(24,26),(6,8),(4,34),(3,33),(2,32),(1,31),(0,30)] (a2 (b9 n4)) t6
lemma Zq:H 26850099225 (B 4087) 5:=Z (M':=234881934) (A':=(B 4094)) [(25,27),(25,26),(27,34),(26,33),(25,30),(1,3),(3,22),(1,21),(2,18),(2,7),(3,9),(2,4),(1,0),(0,8)] (a3 (b9 n4)) v8
lemma Zr:H 27924103194 (B 4087) 5:=Z (M':=3670926) (A':=(B 4094)) [(19,20),(19,1),(21,3),(20,34),(19,2),(3,33),(1,31),(2,22),(2,7),(3,9),(2,4),(1,8)] (a2 (c2 n5)) F8
lemma Zs:H 28998107163 (B 3575) 8:=b3 Vb (G (b4 (a3 (c2 n5)) Zq) (G (b4 (a2 (b7 n5)) Zr) a1)) Xh
lemma Zt:H 40359055360 (B 2043) 6:=Z (M':=22906490880) (A':=(B 3835)) [(26,35),(28,32),(28,29),(26,34),(24,30),(20,23),(20,22),(14,17),(14,16)] (a3 (b7 n5)) F6
lemma Zu:H 40349356069 (B 2043) 6:=Z (M':=22554169365) (A':=(B 3835)) [(2,35),(0,32),(4,30),(2,34),(0,29),(4,26),(2,24),(14,17),(14,12),(12,16),(4,20),(4,5),(2,18),(0,22)] (a2 (b8 n5)) Be
lemma Zv:H 23997186048 F 5:=Z (M':=1835463) (A':=F) [(2,18),(1,19),(0,8),(20,6),(19,7),(18,34),(8,32),(7,31),(6,28),(2,26),(1,25),(0,22)] (a3 (b8 n5)) m4
lemma Zw:H 22906404864 F 4:=Z (M':=29127) (A':=F) [(1,13),(7,2),(2,14),(2,6),(1,0),(0,12),(14,34),(13,32),(12,30),(8,28),(7,26),(6,24),(2,22),(1,20),(0,18)] (a2 (b9 n5)) g4
lemma x9:H 25087967232 F 6:=b3 Vc (G Zv (G Zw a1)) Xi
lemma X6:H 39738298405 F 6:=Z (M':=25087967232) (A':=F) [(19,35),(31,23),(19,25),(19,17),(17,14),(25,12),(12,5),(23,20),(5,2),(20,32),(19,0),(17,26),(17,18),(14,30),(12,24),(5,22),(2,34),(0,28)] (a3 (b9 n5)) x9
lemma Zx:H 630607909 (B 4091) 6:=Z (M':=234939278) (A':=(B 4091)) [(27,29),(24,25),(9,8),(9,7),(8,15),(15,23),(7,20),(7,13),(9,18),(8,17),(7,12),(3,5),(0,1)] (a2 (c2 n6)) m2
lemma Zy:H 40359055397 (B 2043) 8:=b3 Vd (G Zt (G Zu (G (a5 2043 (a4 X6)) (G (b4 (a3 (c2 n6)) Zx) a1)))) Xj
lemma E7:H 221564941 (B 4091) 6:=Z (M':=234939278) (A':=(B 4091)) [(24,25),(9,8),(8,7),(7,21),(7,13),(9,20),(8,18),(7,12),(0,1)] (a2 (b7 n6)) m2
lemma E8:H 1864135 F 6:=Z (M':=25087967232) (A':=F) [(14,13),(13,12),(14,8),(13,7),(7,6),(12,2),(13,1),(6,31),(12,25),(12,19),(14,30),(13,24),(12,18),(8,32),(7,26),(6,20),(2,34),(1,28),(0,22)] (a3 (b7 n6)) x9
lemma X7:H 3461133 F 4:=Z (M':=29127) (A':=F) [(6,12),(12,21),(12,13),(8,20),(7,18),(6,15),(0,3),(0,1)] (a2 (b8 n6)) g4
lemma t7:H 3994575 F 7:=b3 Ve (G A7 (G E8 (G X7 (G y3 a1)))) Xk
lemma Zz:H 48330362925 F 7:=Z (M':=3994575) (A':=F) [(18,21),(21,20),(20,19),(18,6),(21,9),(20,8),(19,35),(18,7),(6,12),(12,33),(12,13),(9,32),(8,30),(7,23),(6,17),(0,5),(0,1)] (a3 (b8 n6)) t7
lemma aA:H 23628177408 F 4:=Z (M':=29127) (A':=F) [(7,6),(7,8),(6,1),(1,0),(1,2),(0,13),(13,12),(13,14),(12,34),(8,32),(7,31),(6,22),(2,20),(1,19),(0,16)] (a2 (b9 n6)) g4
lemma aB:H 24702185472 (B 3835) 6:=b3 Vf (G (a5 3835 (a4 aA)) a1) Xl
lemma aC:H 49073541120 (B 3579) 6:=Z (M':=24702185472) (A':=(B 3835)) [(34,35),(32,31),(31,33),(22,29),(20,27),(19,26),(18,24),(16,17),(14,13),(13,15)] (a3 (b9 n6)) aB
lemma aD:H 47244820524 F 4:=Z (M':=29127) (A':=F) [(7,13),(6,12),(13,35),(12,33),(8,32),(7,17),(6,15),(1,5),(0,3)] (a2 (c2 n7)) g4
lemma X8:H 47994552364 (B 4091) 6:=b3 Vg (G (a5 4091 (a4 aD)) a1) Xm
lemma aE:H 22554170688 (B 3835) 5:=b3 Vh a1 Xn
lemma aF:H 44034330665 (B 3579) 5:=Z (M':=22554170688) (A':=(B 3835)) [(34,35),(32,33),(22,23),(20,21),(16,17),(14,15),(5,10),(3,8),(0,6)] (a3 (c2 n7)) aE
lemma aG:H 44722196521 (B 3579) 6:=b3 Vi (G aF a1) Xo
lemma aH:H 14176800781 (B 4091) 6:=Z (M':=234939278) (A':=(B 4091)) [(9,8),(9,7),(8,33),(8,25),(7,32),(7,13),(9,30),(8,24),(7,12),(0,1)] (a2 (b7 n7)) m2
lemma aI:H 47983017984 F 4:=Z (M':=29127) (A':=F) [(7,1),(6,0),(1,13),(0,12),(13,35),(12,33),(8,32),(7,29),(6,27),(2,26),(1,17),(0,15)] (a3 (b7 n7)) g4
lemma aJ:H 40358903808 F 4:=Z (M':=29127) (A':=F) [(1,13),(7,2),(2,14),(2,6),(1,0),(0,12),(14,35),(13,32),(12,30),(8,29),(7,26),(6,24),(2,23),(1,20),(0,18)] (a2 (b8 n7)) g4
lemma aK:H 49085337600 (B 4091) 6:=b3 Vj (G (a5 4091 (a4 aI)) (G (a5 4091 (a4 aJ)) a1)) Xp
lemma Im:U 49085337645 (B 2043) 9 []:=e4 Nt (G Zy a1) He
lemma In:U 49085337645 (B 3579) 9 [34905131040]:=e4 Nu (G (b4 (a3 (b8 n7)) E7) (G (a5 3579 (a4 Zz)) (G aC (G (b4 (a2 (b9 n7)) X8) (G aG a1))))) Hf
lemma Io:U 49085337645 (B 4091) 9 [8726282760,34905131040]:=e4 Nv (G aH (G (a5 4091 (a4 X6)) (G E7 (G X8 (G aK a1))))) Hg
lemma Ip:U 49085337645 (B 4091) 9 [34905131040]:=f5 8726282760 (a3 (b9 n7)) In Io
lemma Iq:U 49085337645 (B 4091) 9 []:=f5 34905131040 (a2 (c2 n8)) Im Ip
lemma E9:H 49085337645 (B 4091) 9:=q8 Iq
lemma aL:H 28998107163 (B 4087) 7:=Z (M':=503318430) (A':=(B 4094)) [(25,28),(25,26),(28,34),(27,33),(26,31),(25,30),(4,2),(1,22),(3,21),(2,19),(4,18),(4,7),(3,9),(2,0),(1,10),(0,8)] (a3 (c2 n8)) B3
lemma aM:H 28991141595 F 7:=Z (M':=3994575) (A':=F) [(19,21),(19,20),(21,34),(20,33),(19,31),(18,30),(13,16),(13,14),(1,10),(2,7),(3,9),(2,4),(1,8),(0,6)] (a2 (b7 n8)) t7
lemma aN:H 7190235 F 7:=Z (M':=3994575) (A':=F) [(20,22),(14,16),(8,10),(2,4)] (a3 (b7 n8)) t7
lemma X9:H 436314138 F 4:=Z (M':=29127) (A':=F) [(8,7),(7,14),(6,12),(14,28),(12,27),(8,25),(7,16),(6,15),(2,4),(0,3)] (a2 (b8 n8)) g4
lemma aO:H 369190294 F 5:=b3 Vk (G m3 a1) Xq
lemma A9:H 503441310 F 7:=b3 Vl (G B4 (G X9 (G aO (G y3 a1)))) Xr
lemma aP:H 28998219456 F 7:=Z (M':=503441310) (A':=F) [(3,1),(4,2),(2,34),(1,33),(3,31),(4,30),(2,28),(1,27),(4,25),(3,26),(2,22),(2,14),(1,21),(1,8),(4,19),(3,18),(2,12),(1,6)] (a3 (b8 n8)) A9
lemma aQ:H 28998217755 F 7:=Z (M':=503441310) (A':=F) [(25,28),(25,26),(28,34),(27,33),(26,31),(25,30),(1,3),(3,4),(4,22),(13,16),(4,14),(1,21),(3,19),(2,18),(4,12),(4,7),(3,9),(2,0),(1,10),(0,8)] (a2 (b9 n8)) A9
lemma aR:H 6922266 F 4:=Z (M':=29127) (A':=F) [(8,7),(7,14),(6,12),(14,22),(12,21),(8,19),(7,16),(6,15),(2,4),(0,3)] (a3 (b9 n8)) g4
lemma aS:H 27924211354 (B 4091) 6:=b3 Vm (G (a5 4091 (a4 aR)) a1) Xs
lemma aT:H 20401173715 F 6:=Z (M':=25087967232) (A':=F) [(25,16),(25,19),(25,13),(25,10),(16,7),(12,4),(19,1),(12,0),(16,24),(13,30),(12,18),(10,28),(7,34),(6,22),(4,26),(1,32),(0,20)] (a2 (c2 n9)) x9
lemma aU:H 26850201625 (B 4091) 6:=Z (M':=234939278) (A':=(B 4091)) [(26,27),(27,34),(26,33),(25,30),(9,7),(8,14),(14,22),(7,21),(7,13),(9,18),(8,16),(7,12),(2,4),(0,1)] (a3 (c2 n9)) m2
lemma Y0:H 11814089408 (B 4091) 6:=Z (M':=234939278) (A':=(B 4091)) [(9,7),(7,33),(8,31),(9,30),(7,27),(8,26),(9,25),(7,21),(7,14),(7,13),(9,3),(8,19),(7,2),(3,18),(2,12),(1,6)] (a2 (b7 n9)) m2
lemma Ir:U 28998219483 (B 4087) 9 []:=e4 Nw (G aL a1) Hh
lemma Is:U 28998219483 (B 4091) 9 [16515072]:=e4 Nx (G (a5 4091 (a4 aM)) (G (a5 4091 (a4 aN)) (G (a5 4091 (a4 aP)) (G (a5 4091 (a4 aQ)) (G aS (G (a5 4091 (a4 aT)) (G aU (G Y0 a1)))))))) Hi
lemma It:U 28998219483 F 9 [258048,16515072]:=e4 Ny (G x8 a1) Hj
lemma Iu:U 28998219483 F 9 [16515072]:=f5 258048 (a3 (b7 n9)) Is It
lemma Iv:U 28998219483 F 9 []:=f5 16515072 (a2 (b8 n9)) Ir Iu
lemma y0:H 28998219483 F 9:=q8 Iv
lemma aV:H 238608398 (B 4091) 6:=Z (M':=234939278) (A':=(B 4091)) [(9,21),(8,20),(7,19)] (a3 (b8 n9)) m2
lemma aW:H 255652800 (B 3963) 6:=b3 Vn a1 Xt
lemma aX:H 3727374 F 4:=Z (M':=29127) (A':=F) [(6,12),(12,21),(8,20),(7,19),(6,15),(0,3)] (a2 (b9 n9)) g4
lemma Iw:U 255652815 (B 3963) 9 []:=e4 Nz (G (b4 (a3 (b9 n9)) aV) (G (a5 3963 (a4 E8)) (G aW (G (b4 (a2 (c2 o2)) m2) a1)))) Hk
lemma Ix:U 255652815 (B 3835) 9 [2181570690]:=e4 Oa (G y2 a1) Hl
lemma Iy:U 255652815 (B 4091) 9 [4363141380,2181570690]:=e4 Ob (G E7 (G (a5 4091 (a4 t7)) (G m2 (G (a5 4091 (a4 E8)) (G (a5 4091 (a4 X7)) (G (a5 4091 (a4 g4)) (G (a5 4091 (a4 aX)) a1))))))) Hm
lemma Iz:U 255652815 (B 4091) 9 [2181570690]:=f5 4363141380 (a3 (c2 o2)) Ix Iy
lemma Ja:U 255652815 (B 4091) 9 []:=f5 2181570690 (a2 (b7 o2)) Iw Iz
lemma B0:H 255652815 (B 4091) 9:=q8 Ja
lemma aY:H 16110120975 F 7:=Z (M':=3994575) (A':=F) [(6,7),(18,19),(12,13),(9,33),(8,32),(7,31),(6,30),(0,1)] (a3 (b7 o2)) t7
lemma aZ:H 11811205824 F 4:=Z (M':=29127) (A':=F) [(6,12),(12,33),(12,14),(12,13),(8,31),(7,2),(6,1),(2,30),(1,15),(0,9)] (a2 (b8 o2)) g4
lemma bA:H 13958696973 F 4:=Z (M':=29127) (A':=F) [(6,12),(12,33),(12,13),(8,32),(7,30),(6,15),(0,3),(0,1)] (a3 (b8 o2)) g4
lemma Y1:H 16110121935 (B 4091) 9:=b3 Vo (G (a5 4091 (a4 aY)) (G (a5 4091 (a4 t7)) (G (a5 4091 (a4 Ax)) (G Y0 (G y4 (G (a5 4091 (a4 aZ)) (G (a5 4091 (a4 bA)) (G (a5 4091 (a4 y3)) a1)))))))) Xu
lemma Y2:H 50176122926 (B 4091) 9:=Z (M':=16110121935) (A':=(B 4091)) [(2,3),(2,1),(3,35),(0,20),(1,21),(3,19),(0,18),(2,32),(21,33),(20,31),(19,30),(18,29),(1,14),(14,13),(13,12),(12,27),(3,26),(0,25),(2,23),(1,17),(0,8),(3,9),(2,7),(1,6),(0,5)] (a2 (b9 o2)) Y1
lemma bB:H 453097179 F 7:=Z (M':=3994575) (A':=F) [(20,21),(21,28),(20,27),(19,25),(18,24),(14,16),(8,10),(2,4)] (a3 (b9 o2)) t7
lemma bC:H 419532825 F 4:=Z (M':=29127) (A':=F) [(8,7),(7,14),(6,12),(14,28),(12,27),(12,13),(8,24),(7,16),(6,15),(2,4),(0,3),(0,1)] (a2 (c2 k9)) g4
lemma bD:H 520222687 (B 3583) 9:=b3 Vp (G t6 (G (a5 3583 (a4 bB)) (G (a5 3583 (a4 A9)) (G (a5 3583 (a4 bC)) (G (a5 3583 (a4 y3)) (G (a5 3583 (a4 X9)) a1)))))) Xv
lemma bE:H 33806219200 (B 3583) 9:=Z (M':=520222687) (A':=(B 3583)) [(0,2),(24,26),(12,14),(6,8),(4,34),(3,33),(2,32),(1,31),(0,30)] (a3 (c2 k9)) bD
lemma bF:H 3407885 F 3:=Z (M':=455) (A':=F) [(6,8),(6,7),(8,21),(7,20),(6,18),(0,3),(0,1)] (a2 (b7 k9)) k4
lemma Y3:H 3408717 (B 4094) 5:=b3 Vq (G (a5 4094 (a4 bF)) a1) Xw
lemma Y4:H 11811160779 (B 4093) 5:=Z (M':=3408717) (A':=(B 4094)) [(21,33),(20,31),(18,30),(7,2),(3,9),(2,1),(1,8),(0,6)] (a3 (b7 k9)) Y3
lemma bG:H 27917289114 (B 4093) 5:=Z (M':=3670926) (A':=(B 4094)) [(19,21),(19,20),(21,34),(20,33),(19,31),(1,10),(2,7),(3,9),(2,4),(1,8)] (a2 (b8 k9)) F8
lemma Y5:H 28991031003 (B 3581) 7:=b3 Vr (G (b4 (a3 (b8 k9)) Y4) (G (b4 (a2 (b9 k9)) bG) a1)) Xx
lemma bH:H 32212256670 (B 3581) 7:=Z (M':=28991031003) (A':=(B 3581)) [(0,32),(6,8),(4,34),(3,33),(0,30),(1,31),(0,2)] (a3 (b9 k9)) Y5
lemma bI:H 15032386446 (B 4093) 5:=Z (M':=3408717) (A':=(B 4094)) [(6,8),(9,33),(8,32),(6,31),(9,3),(8,0),(6,2),(6,7),(3,21),(2,18),(0,20),(0,1)] (a2 (c2 o3)) Y3
lemma bJ:H 16106128335 (B 3581) 7:=b3 Vs (G (b4 (a3 (b8 k9)) Y4) (G (b4 (a3 (c2 o3)) bI) a1)) Xy
lemma bK:H 33285998559 (B 3581) 9:=b3 Vt (G bH (G Y5 (G bJ a1))) Xz
lemma bL:H 494141469 (B 4094) 7:=Z (M':=503318430) (A':=(B 4094)) [(24,25),(10,22),(9,21),(8,20),(7,18),(0,1)] (a2 (b7 o3)) B3
lemma bM:H 64340623419 (B 3583) 8:=Z (M':=520095711) (A':=(B 3583)) [(24,25),(24,28),(25,26),(24,0),(28,1),(27,3),(26,35),(25,4),(24,2),(1,34),(3,33),(0,31),(4,30),(2,29),(2,6),(4,7),(3,9),(2,5),(1,10),(0,8)] (a3 (b7 o3)) t6
lemma Y6:H 23997276160 F 6:=Z (M':=25087967232) (A':=F) [(28,31),(22,32),(19,26),(14,13),(16,30),(14,18),(13,24)] (a2 (b8 o3)) x9
lemma bN:H 20406076608 (B 3967) 6:=Z (M':=369100182) (A':=(B 4094)) [(7,1),(1,34),(7,31),(25,30),(7,2),(2,26),(8,22),(7,4),(1,28),(4,19),(2,18),(1,6)] (a3 (b8 o3)) s1
lemma B1:H 23991510400 F 6:=Z (M':=25087967232) (A':=F) [(28,31),(22,19),(22,14),(22,13),(19,10),(19,8),(14,7),(16,30),(14,18),(13,24),(10,32),(8,20),(7,26)] (a2 (b9 o3)) x9
lemma bO:H 25082033600 (B 3835) 7:=b3 Vu (G (a5 3835 (a4 B1)) a1) Ya
lemma bP:H 23997277568 (B 4091) 7:=b3 Vv (G (a5 4091 (a4 B1)) a1) Yb
lemma bQ:H 117440967 F 4:=Z (M':=29127) (A':=F) [(14,26),(13,25),(12,24)] (a3 (b9 o3)) g4
lemma bR:H 251659215 F 5:=b3 Vw (G bQ a1) Yc
lemma bS:H 22906406208 F 5:=Z (M':=251659215) (A':=F) [(1,25),(7,8),(8,34),(1,2),(25,32),(1,26),(8,6),(2,0),(1,24),(0,9),(9,30),(8,3),(7,28),(6,27),(3,22),(2,20),(1,18),(0,10)] (a2 (c2 o5)) bR
lemma bT:H 392000960 (B 4091) 6:=b3 Vx a1 Yd
lemma bU:H 24702186944 F 7:=Z (M':=503441310) (A':=F) [(3,1),(4,2),(2,34),(1,32),(3,31),(4,30),(2,28),(1,27),(4,25),(3,26),(2,22),(2,15),(2,14),(1,20),(1,9),(1,8),(4,19),(3,18),(2,12),(1,6)] (a3 (c2 o5)) A9
lemma bV:H 20406076608 F 5:=Z (M':=369100182) (A':=F) [(4,1),(4,2),(1,34),(2,31),(4,30),(1,28),(4,25),(2,26),(1,22),(1,8),(4,19),(2,18),(1,6)] (a2 (b7 o5)) m3
lemma Jb:U 25088062912 (B 3067) 9 []:=e4 Oc (G Bd a1) Hn
lemma Jc:U 25088062912 (B 3963) 9 [17452565520]:=e4 Od (G (b4 (a3 (b7 o5)) y4) (G (a5 3963 (a4 Y6)) (G (b4 (a2 (b8 o5)) bN) (G (a5 3963 (a4 B1)) a1)))) Ho
lemma Jd:U 25088062912 (B 3835) 9 [2181570690,17452565520]:=e4 Oe (G bO (G (b4 (a3 (b8 o5)) bP) (G (b4 (a2 (b7 l6)) y4) (G F6 a1)))) Hp
lemma Je:U 25088062912 (B 4091) 9 [4363141380,2181570690,17452565520]:=e4 Of (G y4 (G (a5 4091 (a4 Y6)) (G (a5 4091 (a4 B1)) (G (a5 4091 (a4 bS)) (G bT (G (a5 4091 (a4 bU)) (G (a5 4091 (a4 bV)) a1))))))) Hq
lemma Jf:U 25088062912 (B 4091) 9 [2181570690,17452565520]:=f5 4363141380 (a2 (b9 o5)) Jd Je
lemma Jg:U 25088062912 (B 4091) 9 [17452565520]:=f5 2181570690 (a3 (b9 o5)) Jc Jf
lemma Jh:U 25088062912 (B 4091) 9 []:=f5 17452565520 (a2 (c2 o7)) Jb Jg
lemma F0:H 25088062912 (B 4091) 9:=q8 Jh
lemma Y7:H 50164067246 (B 4091) 9:=Z (M':=16110121935) (A':=(B 4091)) [(2,35),(20,21),(21,29),(20,27),(19,26),(18,25),(14,13),(13,12),(12,17),(1,32),(3,33),(0,31),(2,30),(1,11),(0,8),(3,9),(2,7),(1,6),(0,5)] (a3 (c2 o7)) Y1
lemma bW:H 664697319 (B 4091) 9:=Z (M':=255652815) (A':=(B 4091)) [(27,29),(21,23),(15,17),(9,11),(3,5)] (a2 (b7 o7)) B0
lemma F1:H 22906404885 (B 4031) 8:=Z (M':=25081937943) (A':=(B 4079)) [(30,24),(0,32),(24,2),(24,26),(22,31),(20,1),(1,25),(2,34),(2,4),(1,18),(0,28)] (a3 (b7 o7)) y6
lemma bX:H 29444126427 F 9:=Z (M':=28998219483) (A':=F) [(22,28),(21,27),(19,25),(18,24)] (a2 (b8 o7)) y0
lemma bY:H 42540628416 (B 4091) 9:=Z (M':=25088062912) (A':=(B 4091)) [(34,35),(28,29),(22,23),(16,17),(10,11)] (a3 (b8 o7)) F0
lemma Rb:U 68719476735 (B 2015) 13 (B 2015):=c5 Lv (G (b4 (a2 (b9 o7)) kQ) a1) Oq
lemma Rc:U 68719476735 (B 2031) 13 (B 2031):=c5 Lw (G (b4 (a3 (b9 o7)) F4) a1) Os
lemma Rd:U 68719476735 (B 2039) 13 (B 2039):=c5 Lx (G (b4 (a2 (c2 o8)) y1) a1) Ot
lemma Re:U 68719476735 (B 2043) 13 (B 2043):=c5 Ly (G hZ a1) Ou
lemma Rf:U 68719476735 (B 2045) 13 (B 2045):=c5 Lz (G (b4 (a3 (c2 o8)) F4) a1) Ov
lemma Rg:U 68719476735 (B 2046) 13 (B 2046):=c5 Ma (G (b4 (a2 (b7 o8)) q7) a1) Ow
lemma Rh:U 68719476735 (B 2047) 13 (B 2047):=c5 Mb (G F4 a1) Ox
lemma Ri:U 68719476735 (B 3039) 13 (B 3039):=c5 Mc (G (a5 3039 (a4 g7)) a1) Oy
lemma Rj:U 68719476735 (B 3055) 13 (B 3055):=c5 Md (G (a5 3055 (a4 g7)) a1) Oz
lemma Rk:U 68719476735 (B 3063) 13 (B 3063):=c5 Me (G (b4 (a3 (b7 o8)) y1) a1) Pa
lemma Rl:U 68719476735 (B 3067) 13 (B 3067):=c5 Mf (G Bd (G jD (G jK a1))) Pb
lemma Rm:U 68719476735 (B 3069) 13 (B 3069):=c5 Mg (G (b4 (a2 (b8 o8)) F7) a1) Pc
lemma Rn:U 68719476735 (B 3070) 13 (B 3070):=c5 Mh (G (a5 3070 (a4 g7)) a1) Pd
lemma Ro:U 68719476735 (B 3071) 13 (B 3071):=c5 Mi (G (a5 3071 (a4 g7)) a1) Pe
lemma Rp:U 68719476735 (B 3551) 13 (B 3551):=c5 Mj (G (b4 (a3 (b8 o8)) jM) (G (b4 (a2 (b9 o8)) jN) (G (a5 3551 (a4 A8)) (G (b4 (a3 (b9 o8)) Zo) (G (a5 3551 (a4 X3)) a1))))) Pf
lemma Rq:U 68719476735 (B 3567) 13 (B 3567):=c5 Mk (G (b4 (a2 (c2 p0)) E6) (G (b4 (a3 (c2 p0)) t6) (G (b4 (a2 (b7 p0)) X4) (G (b4 (a3 (b7 p0)) X5) (G (a5 3567 (a4 A8)) (G (a5 3567 (a4 X3)) a1)))))) Pg
lemma Rr:U 68719476735 (B 3575) 13 (B 3575):=c5 Ml (G Zs a1) Ph
lemma Rs:U 68719476735 (B 3579) 13 (B 3579):=c5 Mm (G (b4 (a2 (b8 p0)) E9) (G (a5 3579 (a4 y0)) (G (b4 (a3 (b8 p0)) B0) (G (b4 (a2 (b9 p0)) Y2) (G (b4 (a3 (b9 p0)) bE) a1))))) Pi
lemma Rt:U 68719476735 (B 3581) 13 (B 3581):=c5 Mn (G bK a1) Pj
lemma Ru:U 68719476735 (B 3582) 13 (B 3582):=c5 Mo (G (b4 (a2 (c2 p3)) E6) (G (b4 (a3 (c2 p3)) q7) (G (a5 3582 (a4 A8)) (G (a5 3582 (a4 x8)) (G (b4 (a2 (b7 p3)) bL) a1))))) Pk
lemma Rv:U 68719476735 (B 3583) 13 (B 3583):=F9 (k:=10) Mp (G (a5 3583 (a4 A8)) (G (a5 3583 (a4 x8)) (G E6 (G X5 (G t6 (G X4 (G bM a1))))))) (a3 (b7 p3)) Pl
lemma Rw:U 68719476735 (B 3807) 13 (B 3807):=c5 Mq (G (a5 3807 (a4 g7)) a1) Pm
lemma Rx:U 68719476735 (B 3823) 13 (B 3823):=c5 Mr (G (a5 3823 (a4 g7)) a1) Pn
lemma Ry:U 68719476735 (B 3831) 13 (B 3831):=c5 Ms (G (b4 (a2 (b8 p3)) y1) a1) Po
lemma Rz:U 68719476735 (B 3835) 13 (B 3835):=c5 Mt (G Aq a1) Pp
lemma Sa:U 68719476735 (B 3837) 13 (B 3837):=c5 Mu (G (b4 (a3 (b8 p3)) F7) a1) Pq
lemma Sb:U 68719476735 (B 3838) 13 (B 3838):=c5 Mv (G (b4 (a2 (b9 p3)) q7) a1) Pr
lemma Sc:U 68719476735 (B 3839) 13 (B 3839):=c5 Mw (G (a5 3839 (a4 g7)) a1) Ps
lemma Sd:U 68719476735 (B 3935) 13 (B 3935):=c5 Mx (G (a5 3935 (a4 g7)) a1) Pt
lemma Se:U 68719476735 (B 3951) 13 (B 3951):=c5 My (G (a5 3951 (a4 g7)) a1) Pu
lemma Sf:U 68719476735 (B 3959) 13 (B 3959):=c5 Mz (G (b4 (a3 (b9 p3)) y1) a1) Pv
lemma Sg:U 68719476735 (B 3963) 13 (B 3963):=c5 Na (G (b4 (a2 (c2 p4)) Y2) (G (a5 3963 (a4 y0)) (G (b4 (a3 (c2 p4)) F0) (G (b4 (a2 (b7 p4)) Y7) (G (b4 (a3 (b7 p4)) bW) a1))))) Pw
lemma Sh:U 68719476735 (B 3965) 13 (B 3965):=c5 Nb (G (a5 3965 (a4 g7)) a1) Px
lemma Si:U 68719476735 (B 3966) 13 (B 3966):=c5 Nc (G (b4 (a2 (b8 p4)) q7) a1) Py
lemma Sj:U 68719476735 (B 3967) 13 (B 3967):=c5 Nd (G (a5 3967 (a4 g7)) a1) Pz
lemma Sk:U 68719476735 (B 3999) 13 (B 3999):=c5 Nf (G (b4 (a3 (b8 p4)) F1) a1) Qa
lemma Sl:U 68719476735 (B 4015) 13 (B 4015):=c5 Ng (G (b4 (a2 (b9 p4)) F1) a1) Qb
lemma Sm:U 68719476735 (B 4023) 13 (B 4023):=c5 Nh (G (b4 (a3 (b9 p4)) F1) a1) Qc
lemma Sn:U 68719476735 (B 4027) 13 (B 4027):=c5 Ni (G (b4 (c2 u8) E9) (G (a5 4027 (a4 y0)) (G (b4 (a2 (b7 u8)) B0) (G (b4 (a3 (b7 u8)) F0) (G (a5 4027 (a4 bX)) a1))))) Qd
lemma So:U 68719476735 (B 4029) 13 (B 4029):=c5 Nj (G (b4 (b8 u8) F7) a1) Qe
lemma Sp:U 68719476735 (B 4030) 13 (B 4030):=c5 Nk (G (b4 (a2 (b9 u8)) q7) a1) Qf
lemma Sq:U 68719476735 (B 4031) 13 (B 4031):=c5 Nl (G (a5 4031 (a4 g7)) a1) Qg
lemma Sr:U 68719476735 (B 4063) 13 (B 4063):=c5 Nm (G (a5 4063 (a4 g7)) a1) Qh
lemma Ss:U 68719476735 (B 4079) 13 (B 4079):=c5 Nn (G (a5 4079 (a4 g7)) a1) Qi
lemma Su:U 68719476735 (B 4087) 13 (B 4087):=c5 No (G y1 a1) Qj
lemma Sv:U 68719476735 (B 4091) 13 (B 4091):=F9 (k:=10) Np (G Y7 (G E9 (G bY (G (a5 4091 (a4 y0)) (G B0 a1))))) (a3 (b9 u8)) Qk
lemma Sw:U 68719476735 (B 4093) 13 (B 4093):=c5 Nq (G (a5 4093 (a4 g7)) a1) Ql
lemma Sx:U 68719476735 (B 4094) 13 (B 4094):=c5 Nr (G (a5 4094 (a4 g7)) a1) Qm
lemma Sy:U 68719476735 (B 4095) 13 (B 4095):=c5 Ns (G g7 a1) Qn
abbrev K6:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Eu:List E:=T 68719476735 15987642219 [] F
abbrev Ef:List (List E):=Eu.sublists.filter (fun l=>d6 68719476735 [] l&&V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dr:Ef.all (fun l=>K6.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cv:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem By {m:ℕ} (h:U 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬i6 (b5 68719476735) (d5 68719476735) 15987642219 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cv x (I7 F m x hx)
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
theorem Dx
  (every:∀ m ∈ K6,U 68719476735 (B m) 13 (B m)):z8 68719476735 13:=by
 apply a4
 apply q8
 have chk:X 68719476735 15987642219 52731834516 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Dj (C3 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Dr l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact By (every m hm) zs hz hp
lemma Dt:z8 68719476735 13:=Dx (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rb (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rc (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rd (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Re (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rf (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rg (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rh (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Ri (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rj (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rk (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rl (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rm (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rn (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Ro (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rp (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rq (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rr (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rs (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rt (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Ru (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rv (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rw (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rx (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Ry (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Rz (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sa (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sb (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sc (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sd (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Se (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sf (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sg (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sh (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Si (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sj (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sk (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sl (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sm (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sn (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) So (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sp (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sq (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sr (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Ss (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Su (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sv (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sw (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sx (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Sy a1)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,E0 g) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(15987642219:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e1 d3 (F3 d3) (d1 l8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Fb i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d1 l8 i=0
      . exact Or.inl hx0
      . by_cases hx1:d1 l8 i=d3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Dv N5 (Nat.le_of_not_lt h))
 have hfin:d1 (x3 C.gates l8) C.output=e2:=by
  rw [← Fa,d1,Ec,List.map_map]
  congr 1;unfold l8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J4 (Et C.gates hF C2.1 C2.2.1 12 l8 (F3 d3) N5 Op hinv C.output hfin) hs
 rw [← C2.2.2] at hb
 exact Dt hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Tr (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (15987642219:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125451__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def E1:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,6]⟩,⟨.or,[11,12]⟩,⟨.or,[1,7]⟩,⟨.or,[0,8]⟩,⟨.or,[9,14]⟩,⟨.or,[12,15]⟩,⟨.or,[2,7]⟩,⟨.or,[3,13]⟩,⟨.or,[17,18]⟩,⟨.and,[15,19]⟩,⟨.or,[16,21]⟩,⟨.not,[20]⟩,⟨.and,[17,22]⟩,⟨.or,[23,24]⟩],25⟩
theorem Tj:PEqualNP.MetaComplexity.FanInTwo E1:=by
 intro g hg
 simp only [E1,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125451__k14_aux
open PEqualNP.Outside.V_meta_125451__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125451__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15987642219 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15987642219 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨E1, Tj, ?_, ?_, ?_⟩, fun C hb hrb hr => Tr C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
