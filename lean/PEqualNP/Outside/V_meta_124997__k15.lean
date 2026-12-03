import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER).
-/
namespace PEqualNP.Outside.V_meta_124997__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f7:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f7 k (nu - 1) (insert z av))
def h7:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>h7 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,h7 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,h7 u (un - 1) (insert z av0) av)
def Z8 (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def k6 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Z8 bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f2:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (k6 bop uop false s z s'/\f2 nu zs s') \/
   (0 < nu/\k6 bop uop true s z s'/\f2 (nu - 1) zs s')
variable {bop uop goal}
theorem u5 {k nu1 nu2:ℕ} {av:Finset α} (h:f7 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f7 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem F5 {k n nu1 nu2:ℕ} {av:Finset α} (h:f7 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f7 bop uop goal n nu2 av:=by
 have h1:f7 bop uop goal k nu2 av:=u5 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem w7 {k nu:ℕ} {av1 av2:Finset α} (h:f7 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem K9 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:h7 bop uop u un av0 av1) (hsub:av2 ⊆ av1):h7 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem W9 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:h7 bop uop u un av0 av) (hb:f7 bop uop goal m mn av) :
  f7 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using u5 (w7 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem V6 {u un:ℕ} {av0 av:Finset α} (h:h7 bop uop u un av0 av) :
 h7 bop uop (u+1) un av0 av:=Or.inl h
theorem V8 {u un:ℕ} {av0 av:Finset α} (h:h7 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  h7 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem V9 {u un:ℕ} {av0 av:Finset α} (h:h7 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  h7 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem V4 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:h7 bop uop u un av0 s) (hs:k6 bop uop isU s z s') :
  h7 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using K9 (V8 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using K9 (V9 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem V5 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f2 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  f2 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem W6 {k nu:ℕ} {av:Finset α} (h:f7 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,f2 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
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
       Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
  . obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,V5 htr (by omega)⟩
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
       Or.inr ⟨hpos,⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
theorem U9 {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
  f7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,w7 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,w7 hb hsub⟩)
theorem l3 {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
  s.card ≤ zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,_⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=ih htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a,b}:Finset α) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    simp only [List.length_cons];omega
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=ih htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Ms (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,_,rfl,rfl⟩,htl⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem Mt (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:f2 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩ | ⟨hpos,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . exact absurd hpos (Nat.not_lt_zero 0)
theorem L4 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a,b}:Finset α) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih htl hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def B1 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Z8 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i0:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (B1 bop uop false ls s z s'/\i0 nu z zs s') \/
   (0 < nu/\B1 bop uop true ls s z s'/\i0 (nu - 1) z zs s')
variable {bop uop goal}
theorem j1 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i0 bop uop goal nu ls zs s) :
  f2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem My {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:i0 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  i0 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l3 (j1 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l3 (j1 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Ny {isU1 isU2:Bool} {s0 s1 f3:Finset ℕ} {z1 z2:ℕ}
  (h1:k6 bop uop isU1 s0 z1 s1) (h2:k6 bop uop isU2 s1 z2 f3)
  (hnot:¬ B1 bop uop isU2 z1 s1 z2 f3) :
  (∃ s' ⊆ s0,k6 bop uop isU1 s' z1 f3) \/
  (z2 < z1/\∃ sm,k6 bop uop isU2 s0 z2 sm/\k6 bop uop isU1 sm z1 f3):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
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
def x7:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\x7 xs ys)
 | _,_=>False
lemma Mx (pfx:List ℕ) {xs ys:List ℕ} (h:x7 xs ys) :
  x7 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Oi:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ x7 ys xs:=by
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
def l7 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (k6 bop uop false s0 z sm/\l7 bop uop un zs sm s) \/
   (0 < un/\k6 bop uop true s0 z sm/\l7 bop uop (un - 1) zs sm s)
lemma Ni {u1 u2:ℕ} {p q:List ℕ} {s0 s1 f3:Finset ℕ}
  (h1:l7 bop uop u1 p s0 s1) (h2:l7 bop uop u2 q s1 f3) :
  l7 bop uop (u1+u2) (p++q) s0 f3:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Nz {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 f3:Finset ℕ} {z:ℕ}
  (h1:l7 bop uop un p s0 s1) (h2:k6 bop uop isU s1 z f3) :
  l7 bop uop (un+isU.toNat) (p++[z]) s0 f3:=by
 apply Ni h1
 cases isU with
 | false=>exact ⟨f3,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨f3,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Mm {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:l7 bop uop u1 p s0 s1) (h2:f2 bop uop goal u2 q s1) :
  f2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Mu {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:l7 bop uop un p s0 s) :
  h7 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 f3:Finset ℕ),
   h7 bop uop u un0 av0 s1->l7 bop uop un1 p s1 f3 ->
   h7 bop uop (u+p.length) (un0+un1) av0 f3:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 f3 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 f3 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=V4 hr hst
     have res:=ih (u+1) un0 un1 sm f3 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=V4 hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm f3 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Mo:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  l7 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\l7 bop uop u_prev L s_cur s_prev/\k6 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr
  simp only [List.nil_append] at hr
  rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨hpos,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr
  rcases hr with ⟨sm,⟨hsu,htr_u⟩ | ⟨hpos,hsu,htr_u⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,hu_eq,htr_p,hst1⟩:=ihp un z1 sm s htr_u
    exact ⟨isU1,u_prev,s_prev,hu_eq,⟨sm,Or.inl ⟨hsu,htr_p⟩⟩,hst1⟩
  . obtain ⟨isU1,u_prev,s_prev,hu_eq,htr_p,hst1⟩:=ihp (un - 1) z1 sm s htr_u
    exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,hsu,by simpa using htr_p⟩⟩,hst1⟩
lemma Ng {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f2 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,f2 bop uop goal nu_tot ys s')->¬ x7 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   l7 bop uop un_pfx pfx s0 s ->
   f2 bop uop goal nu_sfx sfx s ->
   i0 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    k6 bop uop isU2 s z2 s_next ->
    f2 bop uop goal nu_tl sfx s_next ->
    B1 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    i0 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:B1 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨isU1,u_prev,s_prev,hu_eq,hr_prev,hst1⟩ :=
      Mo prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Ny hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:h7 bop uop prev_rev.reverse.length u_prev av0 s' :=
        K9 (Mu hs0 hr_prev) hs'sub
       have htr_short:f2 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f7 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using U9 htr_short
       have hb_all:f7 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        u5 (W9 hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=W6 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_tail:f2 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:f2 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨hst_b,by simpa using htr_tl⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_b,by simpa using htr_tl⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨hst_a,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_a,by simpa using h1⟩⟩
       have htr_ys:f2 bop uop goal nu_tot ys s0 :=
        V5 (Mm hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:x7 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Mx prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':l7 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Nz hreach hst2
   have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' hlen hreach' htr_tl
   rw [hlast'] at htl_por
   exact ⟨hpor2,htl_por⟩
  rcases htr with ⟨s_next,⟨hst2,htr_tl⟩ | ⟨hpos,hst2,htr_tl⟩⟩
  . obtain ⟨hp2,htlp⟩:=mk_step false nu_sfx s_next (by simp) hst2 htr_tl
    exact ⟨s_next,Or.inl ⟨hp2,htlp⟩⟩
  . obtain ⟨hp2,htlp⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) hst2 htr_tl
    exact ⟨s_next,Or.inr ⟨hpos,hp2,htlp⟩⟩
theorem Ob {k nu:ℕ} {av0:Finset ℕ} (h:f7 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,i0 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=W6 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f2 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f2 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f2 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Oi t (fun xs=>∃ s ⊆ av0,f2 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ng hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Pw {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Qe {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem A4 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Pw L f c h1 h2
theorem g7 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Qe L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Py {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem F0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Y8 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e9 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e3 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma n6 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma F8 (x l:ℕ):b5 x l=(x/64^l) % 64:=by
 unfold b5
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma l5 (x:ℕ):b5 x 0=x % 64:=by rw [F8];simp
lemma l4 (x l:ℕ):b5 x (l+1)=b5 (x/64) l:=by
 rw [F8,F8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r5 (x y l:ℕ):b5 (x&&&y) l=b5 x l&&&b5 y l:=by
 unfold b5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma B3 (x y l:ℕ):b5 (x|||y) l=b5 x l|||b5 y l:=by
 unfold b5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma V3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b5 x l+b5 y l < 64) ->
  x+y < 64^L/\∀ l < L,b5 (x+y) l=b5 x l+b5 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [l5] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b5 (x/64) l+b5 (y/64) l < 64:=fun l hl=>by
   simpa [l4] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [l5,l5,l5,hmod]
    | succ l=>rw [l4,l4,l4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma j0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b5 y l ≤ b5 x l) ->
  x - y < 64^L/\∀ l < L,b5 (x - y) l=b5 x l - b5 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [l5] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b5 (y/64) l ≤ b5 (x/64) l:=fun l hl=>by
   simpa [l4] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b5 b l ≤ b5 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [l5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [l4] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [l5,l5,l5,hmod]
  | succ l=>rw [l4,l4,l4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def g4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g4 K rest
lemma q9:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32 ≤ b5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f9]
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
  unfold f9
  have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [l5];exact h0
    | succ l=>rw [l4];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [l5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [l4] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma F1 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  g4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b5 (g4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [g4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold g4
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [l5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [l4]
     have hdiv:((32+K - p.2)+64*g4 K rest)/64=g4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma A6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma N3 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma M7 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Op {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Nr {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Oa {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Oq {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ot {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma u6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def c9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f5 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Y6 (M a b:ℕ):c9 M a b=c9 M b a:=by
 simp [c9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma l6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma m3 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma B2 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma r6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma W0 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f5 M' av (a&&&M')) (hb:f5 M' av (b&&&M'))
  (hz:z ∈ c9 M a b) :
  f5 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c9 M' a' b'):=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [l6] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,l6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [m3] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,r6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,r6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma W1 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f5 M' av (a&&&M')) (hz:z ∈ d5 M a) :
  f5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d5 M' a'):=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [B2 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d2 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma n2 (M' w:ℕ):d2 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d2;simp
theorem U8 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f2 (c9 M) (d5 M) target nu zs s ->
   (∀ w ∈ s,f5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d2 M' w=true)).card ≤ zs.length /\
    f7 (c9 M') (d5 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d2 M' target=false:=by
   cases h:d2 M' target
   . rfl
   . rcases (n2 M' target).mp h with h0 | h1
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
  intro nu s av htr hinv
  rcases htr with ⟨s',⟨⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
            ⟨hpos,⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,f5 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d2 M' w=true)).card ≤
      (rest.filter (fun w=>d2 M' w=true)).card +
      (if d2 M' a=true then 1 else 0)+(if d2 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d2 M' w=true))
      (rest.filter (fun w=>d2 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d2 M' w=true)).card ≤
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
     rw [n2] at hfa hfb ⊢
     simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [l6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [m3]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d2 M' a=true\/d2 M' b=true\/d2 M' z=true
    . have hz_in:f5 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (n2 M' a).mp hfa with h0 | h1
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h0];left;simp
           . rw [m3,h0,Nat.zero_or];exact hb_inv
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [m3,h1,Nat.or_comm,r6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n2 M' b).mp hfb with h0 | h1
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h0];left;simp
           . rw [m3,h0,Nat.or_zero];exact ha_inv
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [m3,h1,r6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n2 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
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
      rcases W0 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,f5 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,f5 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d2 M' z=d2 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,n2,n2,B2 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d2 M' w=true)).card ≤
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
    . have hz_in:f5 M' av (z&&&M'):=by
       rcases (n2 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,u5 hb' (by omega)⟩
    . rcases W1 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,u5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,f5 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨hpos,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def q7:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*q7 l
theorem M4 (l:List Bool) (i:ℕ):(q7 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [q7]
 | cons b l ih =>
  cases i with
  | zero=>simp only [q7,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [q7];cases b
   . simp
   . simp;omega
def m8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=q7 (pairs.map fun pq=>w.testBit pq.1)
def m7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=q7 (pairs.map fun pq=>w.testBit pq.2)
lemma X2 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma m2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [m8,M4,X2]
lemma m1 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [m7,M4,X2]
lemma Ql (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a&&&b)=m8 pairs a&&&m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m2,m2,m2]
 split_ifs <;> simp
lemma Rh (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a|||b)=m8 pairs a|||m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m2,m2,m2]
 split_ifs <;> simp
lemma Qj (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a&&&b)=m7 pairs a&&&m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m1,m1,m1]
 split_ifs <;> simp
lemma Qy (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a|||b)=m7 pairs a|||m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m1,m1,m1]
 split_ifs <;> simp
lemma Qm {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  m8 pairs (M^^^a)=(2^pairs.length - 1)^^^m8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m2,m2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Qk {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  m7 pairs (M^^^a)=(2^pairs.length - 1)^^^m7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m1,m1]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def B4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def M8 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def n4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>M8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!M8 (p,q)).map fun q=>(p,q))
lemma L7 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ n4 M target cells<->pq ∈ B4 M target cells:=by
 simp only [n4,B4,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:M8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma M2 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ n4 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [L7] at hpq
 simp only [B4,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure H where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure e4 where
 ls:ℕ
 pz:ℕ
 ws:List H
 deriving DecidableEq
section FastEval
def a6 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def w5 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem g2 (n:ℕ) (f:ℕ->Bool):a6 n f=f n:=by cases n <;> rfl
theorem Aa {α:Type} (n:ℕ) (f:ℕ->α):w5 n f=f n:=by cases n <;> rfl
def e2 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem i3 (x y:Bool):e2 x y=(x||y):=by cases x <;> rfl
def f6 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Nat.beq ls 0)
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  (Nat.ble s ls)
def m6 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Nat.beq ls 0)
   true (Nat.beq a ls))
  (Nat.ble s ls)
theorem u9 (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):f6 ls a b s=true:=by
 unfold f6;simp only [e5]
 rcases h with rfl | h | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> cases Nat.beq b 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . subst h;cases Nat.ble s ls <;> cases Nat.beq a ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
theorem Qc (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):m6 ls a s=true:=by
 unfold m6;simp only [e5]
 rcases h with rfl | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
lemma h5 {x y:ℕ} (h:x≠y):Nat.beq x y=false:=by
 cases hx:Nat.beq x y
 . rfl
 . exact absurd (Nat.beq_eq.mp hx) h
lemma q6 {x y:ℕ} (h:y < x):Nat.ble x y=false:=by
 cases hx:Nat.ble x y
 . rfl
 . exact absurd (Nat.le_of_ble_eq_true hx) (Nat.not_le_of_gt h)
lemma M3 {x y:ℕ} (h:Nat.ble x y=false):y < x:=by
 cases Nat.lt_or_ge y x with
 | inl hlt=>exact hlt
 | inr hle=>exfalso;have:=Nat.ble_eq_true_of_le hle;simp [this] at h
lemma r9 {ls a b s:ℕ} (h:ls=0\/a=ls):f6 ls a b s=true:=by
 rcases h with rfl | h
 . exact u9 0 a b s (Or.inl rfl)
 . exact u9 ls a b s (Or.inr (Or.inl h.symm))
lemma Oz {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hale:a ≤ ls) (hb:b≠ls) :
  f6 ls a b (Nat.land a b)=false:=by
 unfold f6;simp only [e5]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (e9 a b ▸ Nat.and_le_left) hale)
 rw [hle,h5 ha,h5 hb,h5 hls];rfl
lemma Y1 {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  f6 ls a b (Nat.lor a b)=!(Nat.ble (Nat.lor a b) ls):=by
 unfold f6;simp only [e5]
 rw [h5 ha,h5 hb,h5 hls];cases Nat.ble (Nat.lor a b) ls <;> rfl
lemma Ph {ls a b:ℕ} (halt:ls < a):f6 ls a b (Nat.lor a b)=true :=
 u9 ls a b (Nat.lor a b) (Or.inr (Or.inr (Or.inr (Nat.lt_of_lt_of_le halt (e3 a b ▸ Nat.left_le_or)))))
lemma Oe {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) (hble:b ≤ ls) :
  f6 ls a b (Nat.land a b)=false:=by
 unfold f6;simp only [e5]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (e9 a b ▸ Nat.and_le_right) hble)
 rw [hle,h5 ha,h5 hb,h5 hls];rfl
lemma W8 {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  f6 ls a b (Nat.land a b)=!(Nat.ble (Nat.land a b) ls):=by
 unfold f6;simp only [e5]
 rw [h5 ha,h5 hb,h5 hls];cases Nat.ble (Nat.land a b) ls <;> rfl
lemma q0 (a b:Bool):(if a=true then true else b)=(a||b):=by cases a <;> rfl
lemma u8 (a b c:Bool):(if a=true then true else if b=true then true else c)=(a||b||c):=by
 cases a <;> cases b <;> rfl
lemma G0 {ls:ℕ} {a b:H} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls)
  (h0:f6 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:f6 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:f6 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false)
  (hk1:f6 ls a.tt b.tt (Nat.lor a.tt b.tt)=false->k1=false) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) r true (Bool.rec (motive:=fun _=>Bool) f1 false (Nat.ble (Nat.lor a.tt b.tt) ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true f0)
   (Nat.beq b.tt ls)=(k0||k1||r):=by
 simp only [e5]
 by_cases hbl:b.tt=ls
 . rw [Nat.beq_eq.mpr hbl,h0 (u9 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm)))),
     h1 (u9 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))]
   simp only [↓reduceIte];exact u8 k0 k1 r
 . rw [h5 hbl,hk0 (Oz hls ha hale hbl)]
   simp only [Bool.false_eq_true,↓reduceIte,Bool.false_or]
   cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
   . rw [h1 (by rw [Y1 hls ha hbl,hble];rfl)];simp only [Bool.false_eq_true,↓reduceIte];exact q0 k1 r
   . rw [hk1 (by rw [Y1 hls ha hbl,hble];rfl)];simp
lemma F9 {ls:ℕ} {a b:H} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (halt:ls < a.tt)
  (h0:f6 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:f6 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:f6 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false) :
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) f0 false (Nat.ble (Nat.land a.tt b.tt) ls))
    (Bool.rec (motive:=fun _=>Bool) false f0 (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=(k0||k1||r):=by
 have hane:a.tt≠ls:=by omega
 simp only [e5];rw [h1 (Ph halt)]
 have hc:(if Nat.ble b.tt ls=true then if Nat.beq b.tt ls=true then f0 else false
   else if Nat.ble (Nat.land a.tt b.tt) ls=true then false else f0)=k0:=by
  cases hbleb:Nat.ble b.tt ls
  . have hbne:b.tt≠ls:=by have:=M3 hbleb;omega
    simp only [Bool.false_eq_true,↓reduceIte]
    cases hbleab:Nat.ble (Nat.land a.tt b.tt) ls
    . simp only [Bool.false_eq_true,↓reduceIte];exact h0 (by rw [W8 hls hane hbne,hbleab];rfl)
    . simp only [↓reduceIte];exact (hk0 (by rw [W8 hls hane hbne,hbleab];rfl)).symm
  . simp only [↓reduceIte]
    by_cases hbl:b.tt=ls
    . rw [Nat.beq_eq.mpr hbl];simp only [↓reduceIte];exact h0 (u9 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))
    . rw [h5 hbl];simp only [Bool.false_eq_true,↓reduceIte];exact (hk0 (Oe hls hane hbl (Nat.le_of_ble_eq_true hbleb))).symm
 rw [hc];exact u8 k0 k1 r
lemma F3 {ls:ℕ} {a:H} {gG gL gF k r:Bool}
  (hG:ls < a.tt->gG=k) (hF:a.tt=ls->gF=k) (hL:a.tt≠ls->a.tt ≤ ls->gL=k) :
  Bool.rec (motive:=fun _=>Bool) r true
   (Bool.rec (motive:=fun _=>Bool) gG
    (Bool.rec (motive:=fun _=>Bool) gL gF (Nat.beq a.tt ls))
    (Nat.ble a.tt ls))=(k||r):=by
 simp only [e5]
 have hi:(if Nat.ble a.tt ls=true then if Nat.beq a.tt ls=true then gF else gL else gG)=k:=by
  cases hble:Nat.ble a.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte];exact hG (M3 hble)
  . simp only [↓reduceIte]
    by_cases he:a.tt=ls
    . rw [Nat.beq_eq.mpr he];simp only [↓reduceIte];exact hF he
    . rw [h5 he];simp only [Bool.false_eq_true,↓reduceIte];exact hL he (Nat.le_of_ble_eq_true hble)
 rw [hi];exact q0 k r
def c8 (d:Bool) (w:H):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b3 (d:Bool) (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c8 d w) ih) ws
theorem t0 (d:Bool):b3 d []=0:=rfl
theorem h9 (d:Bool) (w:H) (ws:List H):b3 d (w::ws)=(c8 d w)|||b3 d ws:=rfl
theorem u7 (d:Bool) (l1 l2:List H):b3 d (l1++l2)=b3 d l1|||b3 d l2:=by
 induction l1 with
 | nil=>simp [t0]
 | cons x xs ih=>simp [h9,ih,Nat.or_assoc]
theorem p8 (d:Bool) (ws:List H) (r:ℕ) :
  (b3 d ws).testBit r=ws.any (fun w=>(c8 d w).testBit r):=by
 induction ws with
 | nil=>simp [t0]
 | cons w ws ih=>simp [h9,ih]
theorem X4 (d:Bool) (l:List H):b3 d l.reverse=b3 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih =>
  rw [List.reverse_cons,u7,ih,h9,h9,t0,Nat.or_zero,Nat.or_comm]
def e1 (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def v2 (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem o1 (ws:List H):e1 ws=b3 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (e1 ws)=w.s0|||b3 false ws;rw [ih,e3]
theorem G2 (ws:List H):v2 ws=b3 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (v2 ws)=w.s1|||b3 true ws;rw [ih,e3]
def w8 (m60:ℕ) (ws:List H):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   w5 (Nat.land w.hi w.s1) (fun wA =>
   w5 (v2 tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (a6 (Nat.lor r0 w.s0) (fun r1 =>
      a6 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e2
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def o4 (m60:ℕ) (ws:List H):Bool :=
 Bool.rec (motive:=fun _=>Bool) (w8 m60 ws 0 0) true (Nat.beq (e1 ws) m60)
def O1 (z:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Ri (z:ℕ) (ws:List H):O1 z ws=(ws.map H.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (O1 z xs) true (Nat.beq z x.tt)=_
  rw [e5,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g1 (cell z:ℕ) (ws:List H):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (O1 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem X3 {cell z:ℕ} {ws:List H} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map H.tt) :
  g1 cell z ws=true:=by
 unfold g1;simp only [e5,Ri]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map H.tt).contains z=false:=by
  cases h:(ws.map H.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def i1 (xs acc:List H) (k:List H->Bool):Bool :=
 List.rec (motive:=fun _=>List H->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem v0 (xs:List H):∀ acc k,i1 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change i1 xs (x::acc) k=_;rw [ih];simp
def m5 (target:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Y2 (target:ℕ) (ws:List H):m5 target ws=(ws.map H.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [m5];rfl
  | cons _ _=>simp [m5]
def n5 (nb:Bool) (target ngoal:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e2 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e2 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def q4 (nb:Bool) (cell target ngoal:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e2 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (a6 (Nat.land a.tt b.tt) fun ab =>
     a6 (Nat.lor a.tt b.tt) fun aob =>
      e2 (Nat.beq a.tt target)
      (e2 (Nat.beq b.tt target)
      (e2 (Nat.beq ab target)
      (e2 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (e2 (Nat.beq ab ngoal)
        (e2 (Nat.beq aob ngoal)
         (a6 (Nat.xor cell a.tt) fun na =>
         a6 (Nat.xor cell b.tt) fun nbw =>
          e2 (Nat.beq (Nat.land na b.tt) target)
          (e2 (Nat.beq (Nat.lor na b.tt) target)
          (e2 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (a6 (Nat.land a.tt b.tt) fun ab =>
      a6 (Nat.lor a.tt b.tt) fun aob =>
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
def v3 (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem Rg (ws:List H):v3 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v3 _+1=_+1;rw [ih]
def x9 (d:Bool):List H->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=x9 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,f3::_=>Nat.lor (c8 d w2) f3::rest
  | _,[]=>[0]
def Gp (m60:ℕ) (next:ℕ->ℕ->List H->Bool)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a6 (Nat.xor zlo zhi) fun zs1 =>
 a6 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (i1 mid post fun m=>i1 pre m fun r =>
     next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (e1 post)) zs0) m60)
def i9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a6 (Nat.lor x y) fun zc =>
 a6 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Gp m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a6 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def y3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a6 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (a6 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a6 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def C4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a6 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a6 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def I8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem pre:List H) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool)
      (C4 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (y3 cell m60 guard ls pz next ws a pre rest [] preCut)
       (t8 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (t8 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Gn (m60 guard:ℕ) (next:ℕ->ℕ->List H->Bool)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a6 (Nat.xor zlo zhi) fun zs1 =>
 a6 (Nat.lor (Nat.lor pmCut (v2 post)) zs1) fun baseZ =>
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (a6 (Nat.land zlo zs1) fun zs0 =>
     i1 mid post fun m=>i1 pre m fun r =>
      Bool.rec (motive:=fun _=>Bool) false (next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
       (o4 m60 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r)))
    (Nat.beq baseZ m60))
  (e2
   (a6 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (a6 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i1 mid post fun m=>i1 pre m fun r=>next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor zs0 a.s0)) m60))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
   (a6 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (a6 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i1 mid post fun m=>i1 pre m fun r=>next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor zs0 b.s0)) m60))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard)))
def i7 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a6 (Nat.lor x y) fun zc =>
 a6 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Gn m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t6 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a6 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def y1 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a6 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a6 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def C2 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a6 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a6 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def S8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem pre:List H) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (C2 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (y1 cell m60 guard ls pz next ws a pre rest [] preCut)
       (t6 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (t6 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Gm (m60 guard:ℕ) (next:ℕ->ℕ->List H->Bool)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a6 (Nat.xor zlo zhi) fun zs1 =>
 a6 (Nat.lor (Nat.lor pmCut (v2 post)) zs1) fun baseZ =>
  let mk:=fun (k:H->List H->Bool) =>
   a6 (Nat.land zlo zs1) fun zs0 =>
    i1 mid post fun m=>i1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e2
   (a6 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pza (nw::a::r)) (o4 m60 (nw::a::r)))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e2
   (a6 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pzb (nw::b::r)) (o4 m60 (nw::b::r)))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (a6 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (a6 (Nat.land zlo zs1) fun zs0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (i1 mid post fun m=>i1 pre m fun r=>next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor zs0 (Nat.lor a.s0 b.s0))) m60))
     (Nat.beq (Nat.land pzab guard) guard))))
def i6 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a6 (Nat.lor x y) fun zc =>
 a6 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Gm m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t5 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a6 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def y0 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a6 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a6 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def C1 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a6 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a6 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def S7 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem pre:List H) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (C1 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (y0 cell m60 guard ls pz next ws a pre rest [] preCut)
       (t5 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (t5 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Go (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a6 (Nat.xor zlo zhi) fun zs1 =>
 a6 (Nat.lor (Nat.lor pmCut (v2 post)) zs1) fun baseZ =>
  let mk:=fun (k:H->List H->Bool) =>
   a6 (Nat.land zlo zs1) fun zs0 =>
    i1 mid post fun m=>i1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e2
   (a6 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e2
   (a6 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzb (nw::b::r))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (a6 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r))
      (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (o4 m60 (nw::a::b::r)))
      (Nat.beq (Nat.succ (Nat.succ sz)) maxNext))
     (Nat.beq (Nat.land pzab guard) guard))))
def i8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a6 (Nat.lor x y) fun zc =>
 a6 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Go m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (a6 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def y2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a6 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
     true
     (a6 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def C3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a6 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a6 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a6 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def S9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem pre:List H) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (C3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (y2 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
       (t7 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (t7 cell m60 guard maxNext sz pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Y4 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a6 (Nat.xor zlo zhi) fun zs1 =>
 a6 (Nat.land zlo zs1) fun zs0 =>
 a6 (Nat.lor (Nat.lor pmCut (e1 post)) zs0) fun baseZ =>
  let mk:=fun (k:H->List H->Bool) =>
   i1 mid post fun m=>i1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e2
   (Bool.rec (motive:=fun _=>Bool) false
    (a6 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e2
   (Bool.rec (motive:=fun _=>Bool) false
    (a6 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (a6 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Y5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) (tt:ℕ):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a6 (Nat.lor x y) fun zc =>
 a6 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Y4 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def x0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool):Bool :=
 a6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Y5 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (f6 ls a.tt b.tt tt)
def F6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (pre:List H) (rem mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (x0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (x0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def M5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem pre:List H) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (F6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def g8 (pre mid post:List H):List H:=pre.reverse++(mid.reverse++post)
lemma Y0 (pre mid post:List H) :
  b3 false (g8 pre mid post)=Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post):=by
 unfold g8
 rw [u7,u7,X4,X4,← o1,← o1,← o1,e3,e3,Nat.or_assoc]
lemma W2 (nw a:H) (pre mid post:List H) :
  b3 false (nw::a::g8 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor nw.s0 a.s0):=by
 rw [h9,h9,Y0]
 change (nw.s0|||(a.s0|||((e1 pre|||e1 mid)|||e1 post))) =
  (((e1 pre|||e1 mid)|||e1 post)|||(nw.s0|||a.s0))
 rw [← Nat.or_assoc,Nat.or_comm]
lemma V7 (nw a b:H) (pre mid post:List H) :
  b3 false (nw::a::b::g8 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor nw.s0 (Nat.lor a.s0 b.s0)):=by
 rw [h9,h9,h9,Y0]
 change (nw.s0|||(a.s0|||(b.s0|||((e1 pre|||e1 mid)|||e1 post)))) =
  (((e1 pre|||e1 mid)|||e1 post)|||(nw.s0|||(a.s0|||b.s0)))
 rw [← Nat.or_assoc,← Nat.or_assoc,Nat.or_comm];simp only [Nat.or_assoc]
def o5 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List H):List e4 :=
 if chkT then (if Nat.beq (b3 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if o4 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def g9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H)
  (a b:H) (sa sb pmCut:ℕ) (r post:List H) (isOr:Bool):List e4 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !f6 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g1 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:H:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b3 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then o5 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then o5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then o5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then o5 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def f4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H) (a:H) (sa:ℕ) (pre:List H) :
  List H->List H->ℕ->List e4
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c8 d b
  let r:=g8 pre mid post
  g9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  g9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  f4 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H):List H->List H->ℕ->List e4
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c8 d a
  f4 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g0 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma o6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma n1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H)
  (a b:H) (sa sb pmCut:ℕ) (r post:List H) (isOr:Bool)
  (hpf:f6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=false)
  (f:e4->Bool) :
  (g9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr).any f=false:=by
 unfold g9;simp only [hpf,Bool.not_false,↓reduceIte,List.any_nil]
lemma Oc (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H)
  (a b:H) (sa sb pmCut:ℕ) (r post:List H) (isOr:Bool) (hgt:maxNext+1 < sz) :
  g9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr=[]:=by
 unfold g9
 have h0:Nat.ble (Nat.sub sz 1) maxNext=false:=q6 (show maxNext < sz - 1 by omega)
 have h1:Nat.ble sz maxNext=false:=q6 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=q6 (show maxNext < sz+1 by omega)
 cases isOr <;> simp only [h0,h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil] <;>
 . split
   . rfl
   . split
     . rfl
     . split <;> rfl
lemma Nk (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H)
  (a:H) (sa:ℕ) (pre:List H) (hgt:maxNext+1 < sz) :
  ∀ rem mid pmCut,f4 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih=>intro mid pmCut;simp [f4,Oc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
lemma Nl (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H)
  (hgt:maxNext+1 < sz) :
  ∀ rem pre preCut,g0 cell m60 guard d maxNext sz ls pz ws rem pre preCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih=>intro pre preCut;simp [g0,Nk _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem x5 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool)
  (hp:f6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i9 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i9 Gp g9 g8
 simp only [g2,e5,v0,o1,o5,Bool.false_and,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext+1 - 1 ≤ maxNext by omega)
 have hble1:Nat.ble (Nat.succ maxNext) maxNext=false:=q6 (show maxNext < maxNext+1 by omega)
 have hble2:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext=false:=q6 (show maxNext < maxNext+2 by omega)
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,Bool.true_and,Bool.false_and,List.append_nil]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b3 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b3 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Z5 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,t8 cell m60 guard pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=x5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (r9 hf)
  have h1:=x5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (r9 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (t8 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a6 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c8,List.any_append,e5,g2,ih,h0,h1]
  exact u8 _ _ _
theorem Qx (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,y3 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (a6 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a6 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact G0 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using x5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Qt (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,C4 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C4 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a6 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a6 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact F9 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using x5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Z9 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H) :
  ∀ rem pre preCut,I8 cell m60 guard ls pz next ws rem pre preCut =
   (g0 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold I8
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true (t8 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s0)) true (t8 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e5,Z5 cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q0 _ _
 . rw [h5 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (C4 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y3 cell m60 guard ls pz next ws a pre rest [] preCut) (t8 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (C4 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y3 cell m60 guard ls pz next ws a pre rest [] preCut) (t8 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact F3
     (fun h=>Qt cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Z5 cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>Qx cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem x3 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool)
  (hp:f6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i7 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g9 cell m60 guard true maxNext maxNext ls pz ws a b a.s1 b.s1 pmCut (g8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i7 Gn g9
 have hble0:Nat.ble (Nat.sub maxNext 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext - 1 ≤ maxNext by omega)
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=q6 (show maxNext < maxNext+1 by omega)
 have hbeq0:Nat.beq maxNext maxNext=true:=Nat.beq_eq.mpr rfl
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g2,e5,v0,i3,G2,o5,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,Bool.true_and,Bool.false_and,List.append_nil]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g8 pre mid post:=rfl
       simp only [hr,W2]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g8 pre mid post:=rfl
       simp only [hr,W2]
theorem Z3 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,t6 cell m60 guard pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=x3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (r9 hf)
  have h1:=x3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (r9 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (t6 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a6 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c8,List.any_append,e5,g2,ih,h0,h1]
  exact u8 _ _ _
theorem Qv (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,y1 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y1 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y1 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a6 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a6 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact G0 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using x3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Qr (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,C2 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a6 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a6 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact F9 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using x3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Rl (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H) :
  ∀ rem pre preCut,S8 cell m60 guard ls pz next ws rem pre preCut =
   (g0 cell m60 guard true maxNext maxNext ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold S8
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (t6 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (t6 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e5,Z3 cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q0 _ _
 . rw [h5 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (C2 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y1 cell m60 guard ls pz next ws a pre rest [] preCut) (t6 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (C2 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y1 cell m60 guard ls pz next ws a pre rest [] preCut) (t6 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact F3
     (fun h=>Qr cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Z3 cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>Qv cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem x2 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool)
  (sz:ℕ) (hsz:Nat.succ sz=maxNext)
  (hp:f6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i6 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g9 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i6 Gm g9
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=h5 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=true:=Nat.beq_eq.mpr hsz
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g2,e5,v0,i3,G2,o5,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g8 pre mid post:=rfl
       simp only [hr,V7]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g8 pre mid post:=rfl
       simp only [hr,V7]
theorem Z2 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,t5 cell m60 guard pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=x2 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz (r9 hf)
  have h1:=x2 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz (r9 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (t5 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a6 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c8,List.any_append,e5,g2,ih,h0,h1]
  exact u8 _ _ _
theorem Qu (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,y0 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y0 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y0 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a6 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a6 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact G0 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x2 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using x2 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Qq (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,C1 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C1 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a6 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a6 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact F9 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x2 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using x2 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Rk (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H) (sz:ℕ) (hsz:Nat.succ sz=maxNext) :
  ∀ rem pre preCut,S7 cell m60 guard ls pz next ws rem pre preCut =
   (g0 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold S7
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (t5 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (t5 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e5,Z2 cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q0 _ _
 . rw [h5 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (C1 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y0 cell m60 guard ls pz next ws a pre rest [] preCut) (t5 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (C1 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y0 cell m60 guard ls pz next ws a pre rest [] preCut) (t5 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact F3
     (fun h=>Qq cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h rest [] preCut)
     (fun h=>Z2 cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inr h) rest [] preCut)
     (fun h1 h2=>Qu cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h1 h2 rest [] preCut)
theorem x4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool)
  (hlt:sz+2 ≤ maxNext)
  (hp:f6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g9 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i8 Go g9 g8
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=h5 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=false:=h5 (show sz+1≠maxNext by omega)
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g2,e5,v0,i3,G2,o5,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and,Bool.false_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [o6]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [o6]
theorem Z4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hlt:sz+2 ≤ maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,t7 cell m60 guard maxNext sz pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt (r9 hf)
  have h1:=x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt (r9 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (t7 cell m60 guard maxNext sz pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (a6 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c8,List.any_append,e5,g2,ih,h0,h1]
  exact u8 _ _ _
theorem Qw (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,y2 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y2 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y2 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a6 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
    (a6 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact G0 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Qs (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,C3 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C3 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a6 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a6 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a6 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c8,List.any_append,g2,ih]
  exact F9 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using x4 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Rm (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H) (hlt:sz+2 ≤ maxNext) :
  ∀ rem pre preCut,S9 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
   (g0 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold S9
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (t7 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (t7 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)=_
    rw [ih,e5,Z4 cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q0 _ _
 . rw [h5 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (C3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y2 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (t7 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (C3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (y2 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (t7 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact F3
     (fun h=>Qs cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h rest [] preCut)
     (fun h=>Z4 cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inr h) rest [] preCut)
     (fun h1 h2=>Qw cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h1 h2 rest [] preCut)
theorem Pb (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a b:H) (pmCut:ℕ) (pre mid post:List H) (isOr:Bool) :
  x0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g9 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold x0 Y5 Y4 g9 g8
 simp only [g2,e5,v0,i3,o5,o1,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases f6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases f6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          o6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem On (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (pre:List H) :
  ∀ rem mid pmCut,
   F6 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (f4 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F6 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (x0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true)) true
   (x0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  simp only [f4,c8,List.any_append,e5,ih,Pb]
  exact u8 _ _ _
theorem Oo (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) :
  ∀ rem pre preCut,
   M5 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g0 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool) (M5 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (F6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  simp only [g0,c8,List.any_append,e5,ih,On]
  exact q0 _ _
theorem Pg (d:Bool):∀ ws:List H,
  x9 d ws=match ws with | []=>[] | _::tl=>b3 d tl::x9 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold x9
   simp only [ih];rfl
def Mh (m60:ℕ) (next0:ℕ->ℕ->List H->Bool)
  (a:H) (preCut0:ℕ) (pre post:List H) (tt pz0:ℕ):Bool :=
 a6 (Nat.land a.hi a.s1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (a6 (Nat.xor m60 a.lo) fun zlo =>
    a6 (Nat.xor m60 a.hi) fun zhi =>
     i1 pre post fun r=>next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
   (Nat.beq (Nat.lor (Nat.lor preCut0 (e1 post)) zs0) m60)
def K6 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (preCut0:ℕ) (pre post:List H) (tt:ℕ):Bool :=
 a6 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Mh m60 next0 a preCut0 pre post tt pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def U3 (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem pre:List H) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (a6 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (K6 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (m6 ls a.tt tt)))
  rem pre preCut0
def Mg (m60 guard:ℕ) (next0:ℕ->ℕ->List H->Bool)
  (a:H) (preCut0:ℕ) (pre post:List H) (tt pz0:ℕ):Bool :=
 a6 (Nat.land a.hi a.s1) fun zs0 =>
 a6 (Nat.lor (Nat.lor preCut0 (e1 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:H->List H->Bool) =>
   a6 (Nat.xor m60 a.lo) fun zlo =>
   a6 (Nat.xor m60 a.hi) fun zhi =>
    i1 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next0 tt pz0 (nw::r))
    (Nat.beq baseZ0 m60))
   (a6 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next0 tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ0 a.s0) m60))
     (Nat.beq (Nat.land pza guard) guard))
def K5 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (preCut0:ℕ) (pre post:List H) (tt:ℕ):Bool :=
 a6 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Mg m60 guard next0 a preCut0 pre post tt pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def K4 (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem pre:List H) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List H->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (a6 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (K5 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (m6 ls a.tt tt)))
  rem pre preCut0
def o7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List H) (a:H) (preCut0:ℕ) (r post:List H):List e4 :=
 let tt:=Nat.xor cell a.tt
 if !m6 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g1 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:H:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b3 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def l9 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List H):List H->List H->ℕ->List e4
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  o7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  l9 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma Ns (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List H)
  (a:H) (preCut0:ℕ) (r post:List H) (hgt:maxNext < sz) :
  o7 cell m60 guard maxNext sz ls pz ws a preCut0 r post=[]:=by
 unfold o7
 have h1:Nat.ble sz maxNext=false:=q6 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=q6 (show maxNext < sz+1 by omega)
 simp only [h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil]
 split
 . rfl
 . split
   . rfl
   . split <;> rfl
lemma Os (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List H) (hgt:maxNext < sz) :
  ∀ rem pre preCut0,l9 cell m60 guard maxNext sz ls pz ws rem pre preCut0=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih=>intro pre preCut0;simp [l9,Ns _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem Sp (cell m60 guard maxNext ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H) :
  ∀ rem pre preCut0,U3 cell m60 guard ls pz next0 ws rem pre preCut0 =
   (l9 cell m60 guard maxNext maxNext ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=q6 (show maxNext < maxNext+1 by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (U3 cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (a6 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (K6 cell m60 guard pz next0 ws a preCut0 pre post tt) (m6 ls a.tt tt))=_
  rw [e5,ih]
  have hone:(a6 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (K6 cell m60 guard pz next0 ws a preCut0 pre post tt) (m6 ls a.tt tt)) =
   (o7 cell m60 guard maxNext maxNext ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold K6 Mh o7
   simp only [g2,e5,v0,o1,hble1,hble2,Bool.true_and,Bool.false_and]
   cases m6 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g1 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (b3 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
  rw [hone];simp only [l9,List.any_append];exact q0 _ _
theorem Ab (cell m60 guard maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H) (hlt:sz < maxNext) :
  ∀ rem pre preCut0,K4 cell m60 guard ls pz next0 ws rem pre preCut0 =
   (l9 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (K4 cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (a6 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (K5 cell m60 guard pz next0 ws a preCut0 pre post tt) (m6 ls a.tt tt))=_
  rw [e5,ih]
  have hone:(a6 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (K5 cell m60 guard pz next0 ws a preCut0 pre post tt) (m6 ls a.tt tt)) =
   (o7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold K5 Mg o7
   simp only [g2,e5,v0,i3,o1,hble1,hble2,Bool.true_and]
   cases m6 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g1 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
         congr 1
         . cases Nat.beq (Nat.lor (Nat.lor preCut0 (b3 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
         . cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
           cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (b3 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
  rw [hone];simp only [l9,List.any_append];exact q0 _ _
def M6 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List H->Bool) (ls pz:ℕ) (ws:List H):Bool :=
 a6 (v3 ws) fun sz =>
  a6 (Nat.succ nk) fun maxNext =>
   e2 (m5 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (M5 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (I8 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (e1 ws) m60))
def N2 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List H->Bool) (ls pz:ℕ) (ws:List H):Bool :=
 a6 (v3 ws) fun sz =>
  a6 (Nat.succ nk) fun maxNext =>
   e2 (m5 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
        (e2 (S9 cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
           (K4 cell m60 guard ls pz next0 ws ws [] 0))
        (Nat.ble sz maxNext))
       (e2 (S7 cell m60 guard ls pz next1 ws ws [] 0)
          (K4 cell m60 guard ls pz next0 ws ws [] 0))
       (Nat.beq (Nat.succ sz) maxNext))
      (e2 (S8 cell m60 guard ls pz next1 ws ws [] 0)
         (U3 cell m60 guard ls pz next0 ws ws [] 0))
      (Nat.beq sz maxNext))
     (Bool.rec (motive:=fun _=>Bool) false
      (I8 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq (e1 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def m4 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List H->Bool)×(ℕ->ℕ->List H->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List H->Bool)×(ℕ->ℕ->List H->Bool))
  (fun _ _ ws=>m5 target ws,fun _ _ ws=>m5 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List H->Bool)×(ℕ->ℕ->List H->Bool))
    (fun _ _ ws=>n5 false target ngoal ws,fun _ _ ws=>n5 true target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List H->Bool)×(ℕ->ℕ->List H->Bool))
      (fun _ _ ws=>q4 false cell target ngoal ws,fun _ _ ws=>q4 true cell target ngoal ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List H->Bool)×(ℕ->ℕ->List H->Bool))
        (fun ih0 ih1 =>
         (M6 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0,
          N2 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0 ih1))
        ih)
      k1)
    k)
def f8 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List H):Bool :=
 if nb then (m4 cell target ngoal m60 guard k).2 ls pz ws
 else (m4 cell target ngoal m60 guard k).1 ls pz ws
theorem W3 (cell target ngoal m60 guard k:ℕ) :
  m4 cell target ngoal m60 guard (k+3) =
   (M6 cell target m60 guard (k+2)
    (m4 cell target ngoal m60 guard (k+2)).1,
    N2 cell target m60 guard (k+2)
    (m4 cell target ngoal m60 guard (k+2)).1
    (m4 cell target ngoal m60 guard (k+2)).2):=rfl
def k8 (cell m60 guard nk:ℕ) (p:Bool×e4):List (Bool×e4) :=
 let sz:=v3 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b3 false p.2.ws) m60 then
   (g0 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g0 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (l9 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Y9 (cell target ngoal m60 guard k2:ℕ) (p:Bool×e4) :
  f8 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws =
   (m5 target p.2.ws||(k8 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f8 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)):=by
 cases hnb:p.1
 . unfold f8 k8
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,W3]
   unfold M6
   simp only [g2,i3,e5,o1,Oo]
   congr 1
   cases hc:Nat.beq (b3 false p.2.ws) m60
   . simp
   . simp only [↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (v3 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp
     . simp only [↓reduceIte];rw [Nat.beq_eq.mp hsz]
       exact Z9 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
        (m4 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
 . unfold f8 k8
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,W3]
   unfold N2
   simp only [g2,i3,e5,o1]
   congr 1
   generalize v3 p.2.ws=sz
   generalize Nat.succ (Nat.succ (Nat.succ k2))=maxNext
   cases hszT:Nat.beq sz (Nat.succ maxNext)
   . simp only [Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def]
     have hneT:sz≠Nat.succ maxNext:=by intro he;rw [Nat.beq_eq.mpr he] at hszT;simp at hszT
     cases hszEq:Nat.beq sz maxNext
     . simp only [Bool.false_eq_true,↓reduceIte]
       have hneEq:sz≠maxNext:=by intro he;rw [Nat.beq_eq.mpr he] at hszEq;simp at hszEq
       cases hsz1:Nat.beq (Nat.succ sz) maxNext
       . simp only [Bool.false_eq_true,↓reduceIte]
         have hne1:Nat.succ sz≠maxNext:=by intro he;rw [Nat.beq_eq.mpr he] at hsz1;simp at hsz1
         cases hble:Nat.ble sz maxNext
         . simp only [Bool.false_eq_true,↓reduceIte]
           have hgt:maxNext+1 < sz:=by have:=M3 hble;omega
           rw [Nl _ _ _ _ _ _ _ _ _ hgt,Os _ _ _ _ _ _ _ _ (by omega)];rfl
         . simp only [↓reduceIte]
           have hle:sz ≤ maxNext:=Nat.le_of_ble_eq_true hble
           rw [Rm cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega),
             Ab cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
       . simp only [↓reduceIte]
         have h1:Nat.succ sz=maxNext:=Nat.beq_eq.mp hsz1
         rw [Rk cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws sz h1,
           Ab cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
     . simp only [↓reduceIte]
       rw [Nat.beq_eq.mp hszEq]
       rw [Rl cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws,
         Sp cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws]
   . simp only [↓reduceIte]
     cases hc:Nat.beq (b3 false p.2.ws) m60
     . simp
     . simp only [↓reduceIte,List.any_map,Function.comp_def]
       rw [Nat.beq_eq.mp hszT]
       exact Z9 cell m60 guard maxNext p.2.ls p.2.pz
        (m4 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
theorem Ps (cell target ngoal m60 guard k2:ℕ) (p:Bool×e4) :
  f8 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (m5 target p.2.ws||(k8 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f8 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 rw [Y9];exact id
theorem Om (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e4) :
  (m5 target st0.ws||(k8 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>f8 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   f8 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have:=Y9 cell target ngoal m60 guard k (nb,st0)
 dsimp only at this;rw [this];exact id
theorem L1 (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e4))
  (hgoal:ps.all (fun p=>!m5 target p.2.ws)=true)
  (hkids:(ps.flatMap (k8 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!f8 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!f8 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:m5 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:f8 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Ps cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (k8 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem E9 (cell target ngoal m60 guard k2:ℕ) (rs:List e4)
  (hgoal:rs.all (fun s=>!m5 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>k8 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!f8 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!f8 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=L1 cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d1 (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def o8 (m60 guard binit k:ℕ) (l:List H):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d1 l)) guard) guard &&
 Nat.beq (b3 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then o4 m60 l else true)
end FastEval
section Soundness
def B6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b5 x l ≤ 1/\(b5 x l=1->P l)
structure c7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=m8 pairs w.tt
 hhi:w.hi=m7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:B6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:B6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma p7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:c7 M pairs lanes w) :
  B6 w.c lanes.length (fun l=>d2 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ u6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,B3]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=N3 ha1 hb1
 refine ⟨h1,fun he=>(n2 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma r3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m2,m1]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma F2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m2,m1]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma A9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m2,m1]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Qo {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:H}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c7 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [l6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ql]
 . rw [ha.hhi,hb.hhi,Qj]
 . refine ⟨u6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [B3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=N3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l6]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨A6 ha.hb.1,fun l hl=>?_⟩
   rw [r5]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=M7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Rj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:H}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c7 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [m3,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Rh]
 . rw [ha.hhi,hb.hhi,Qy]
 . refine ⟨A6 ha.ha.1,fun l hl=>?_⟩
   rw [r5]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=M7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m3,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [B3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=N3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m3]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,r6 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,r6 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Qp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:H}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c7 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c7 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Qm (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Qk (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m2,m1]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [B2 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [B2 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Na {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:H}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b5 (a.c&&&b.c) l ≤ b5 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,r5,B3]
 . exact Nr h1 h2 h3 h4
 . exact Oa h1 h2 h3 h4
lemma Qg (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qn (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma x1 (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Pz (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma w6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List H} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f2 (c9 M) (d5 M) target nu zs (ws.map H.tt).toFinset) :
  b3 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ms (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Qg M pairs[r].1 pairs[r].2) (Qn M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [A9 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [A9 (hwf w hw)] at hwr;simp [hr] at hwr
lemma L5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List H} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f2 (c9 M) (d5 M) target 0 zs (ws.map H.tt).toFinset) :
  b3 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Mt (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (x1 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [r3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [r3 (hwf w hw)] at hwr;simp [hr] at hwr
lemma A8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List H} (hnd:(ws.map H.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f2 (c9 M) (d5 M) target nu zs (ws.map H.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b3 false ws=2^pairs.length - 1:=by
 have hcard_le:=l3 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [p8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=L4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (x1 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [r3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [r3 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Mn {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f2 (c9 M) (d5 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s htr hc
  rcases htr with ⟨s',⟨⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
    have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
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
      obtain ⟨w,hw,hd⟩:=L4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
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
      obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih nu (insert z rest) htl ht_eq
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
                rcases Pz M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
    have hs':s=insert a rest:=by rw [hs];ext x;simp
    have ha_nr:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have hsc:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem ha_nr]
    have ht_eq:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    have hzeq:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=L4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (x1 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma G1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List H) (hwf:∀ w ∈ rest,c7 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map H.tt).toFinset) (hS:S ⊆ (rest.map H.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b3 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e3,e3]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,p8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [A9 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [A9 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c8 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c8 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [A9 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Mv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List H),(ws.map H.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map H.tt).toFinset->S ⊆ (ws.map H.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   w8 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e3];apply Nat.eq_of_testBit_eq;intro r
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
  have hnd':w.tt ∉ rest.map H.tt/\(rest.map H.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (w5 (Nat.land w.hi w.s1) (fun wA=>w5 (v2 rest) (fun suf =>
   fun r0 sA=>Bool.rec (a6 (Nat.lor r0 w.s0) (fun r1=>a6 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e2
     (Bool.rec false (w8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (w8 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (w8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (w8 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [Aa,g2,e5,G2]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map H.tt).toFinset->A.erase w.tt ⊆ (rest.map H.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e3,Nat.testBit_lor,r3 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e3,Nat.testBit_lor,e9,F2 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e3,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e3,Nat.testBit_lor,r3 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e3,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e3,Nat.testBit_lor,e9,F2 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [e3,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e3,Nat.testBit_lor,r3 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e3,Nat.testBit_lor,e9,F2 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=G1 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [e3,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e3,Nat.testBit_lor,r3 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e3,Nat.testBit_lor,e9,F2 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=G1 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,i3,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map H.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=G1 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map H.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=G1 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma L3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List H} (hnd:(ws.map H.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f2 (c9 M) (d5 M) target nu zs (ws.map H.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  o4 (2^pairs.length - 1) ws=true:=by
 unfold o4;rw [e5,o1]
 by_cases h0:Nat.beq (b3 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=A8 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Mn hp zs nu (ws.map H.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Mv ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma L6 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup)
  (h:f2 (c9 M) (d5 M) target nb.toNat zs (ws.map H.tt).toFinset) (hle:zs.length ≤ 1) :
  n5 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=F0 hnd h
  simp [n5,i3,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
            ⟨hpos,⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩⟩
  . change insert z rest={target} at htl
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
    subst hzg
    have hs':(ws.map H.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [n5,i3,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [n5,i3,Bool.or_eq_true,Nat.beq_eq,e9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [n5,i3,Bool.or_eq_true,Nat.beq_eq,e3];right;rw [h1,h2,Nat.or_comm,← he]
  . cases nb with
    | false=>simp at hpos
    | true =>
     change insert z rest={target} at htl
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have hr0:rest=∅:=by
      have hc:=congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
     subst hr0
     have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
     subst hzg
     have hs':(ws.map H.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=F0 hnd hs'
     simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [n5,i3,hx,hae]
lemma W4 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:f2 (c9 M) (d5 M) target nb.toNat zs (ws.map H.tt).toFinset) (hle:zs.length ≤ 2) :
  q4 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=L6 hnd h h1
   cases ws with
   | nil=>simp [n5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [q4,n5] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [n5,i3,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [q4,g2,i3,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [n5] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 f3,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      k6 (c9 M) (d5 M) isU1 (ws.map H.tt).toFinset z1 s1 /\
      k6 (c9 M) (d5 M) isU2 s1 z2 f3/\f3={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨f3,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨f3,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,f3,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,f3,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,f3,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,f3,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,f3,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
     cases isU1
     . rcases hok1 with ⟨a,_,_,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases hok1 with ⟨a,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,hws_ne with
    | [x],_,_ =>
     have hxfs:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases hok1 with ⟨a,b,hab,rfl,_⟩
      have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
      have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
      simp only [Finset.mem_singleton] at ha hb;exact hab (ha.trans hb.symm)
     | true =>
      rcases hok1 with ⟨a,rfl,hz1⟩
      have hxa:x.tt=a:=(Finset.mem_singleton.mp (hxfs ▸ Finset.mem_union_left _ (by simp))).symm
      have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
      have hr1_sub:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
       simpa [hxa] using this
      cases isU2 with
      | false =>
       exfalso;rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
       have hsub2:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
       have hu:u=z1\/u=a:=by simpa using hsub2 (by simp)
       have hv:v=z1\/v=a:=by simpa using hsub2 (by simp)
       have huv_pair:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
       simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
       rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases hz2.1 with h | h
         . exact ht0 (h.trans (hz1_eq ▸ hza.1))
         . exact ht1 (h.trans (hz1_eq ▸ hza.2))
       . rcases hz2.1 with h | h
         . exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
         . exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
      | true =>
       cases nb <;> simp at hnu12
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
      have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
       have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
       rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact hz1.1
       . rcases hz1.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
       have hz1_uv:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
        simpa using this
       have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases hz1_uv with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
          exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
          exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,hpair⟩:=hother
       simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
       have htz:target=z1&&&w\/target=z1|||w:=by
        rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [q4,g2,i3,Bool.or_eq_true,Nat.beq_eq,e9,e3]
       rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
       . right;right;left;rw [h,(habsorb x.tt y.tt).1]
       . left;rw [h,(habsorb x.tt y.tt).2.1]
       . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
       . right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
       . left;rw [h,(habsorb x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(habsorb x.tt y.tt).2.2.2]
       . right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
      | true =>
       cases nb with
       | false=>simp at hnu12
       | true =>
        rcases hok2 with ⟨u,rfl,hz2⟩
        have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have hz2_eq:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
         rw [← hu_eq] at h1
         have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
        simp only [q4,g2,i3,Bool.or_eq_true,Nat.beq_eq,e9,e3,n6]
        rcases hz1_op with he | he
        . right;right;right;right;left;exact he.symm.trans hz2_eq
        . right;right;right;right;right;left;exact he.symm.trans hz2_eq
     | true =>
      cases nb with
      | false=>simp at hnu12
      | true =>
       cases isU2 with
       | true=>simp at hnu12
       | false =>
        rcases hok1 with ⟨a,rfl,hz1⟩
        rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
        have ha_xy:a=x.tt\/a=y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
        have hz1_uv:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
         simpa using this
        have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases hz1_uv with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
           exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
           exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,hpair⟩:=hother
        simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [q4,g2,i3,Bool.or_eq_true,Nat.beq_eq,e9,e3,n6]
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
    | [x,y,w],_,_ =>
     have hnd3:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp hnd
      have h2:=List.nodup_cons.mp h1.2
      exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have h3fs:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have hcard3:(A1 ∪ rest1).card=3:=by
      rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
        Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases hok1 with ⟨a,rfl,_⟩
      have hrcard:rest1.card ≤ 1:=by
       cases isU2
       . rcases hok2 with ⟨u,v,huv,rfl,_⟩
         have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
         rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
       . rcases hok2 with ⟨u,rfl,_⟩
         have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
      cases isU2 with
      | true =>
       exfalso;rcases hok2 with ⟨u,rfl,_⟩
       have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem hzr1] at hc1
       have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1
       have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
       have hrcard:rest1.card=1:=by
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
       simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [q4,g2,i3,Bool.or_eq_true,Nat.beq_eq,e9,e3]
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
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def e0 (ws:List H) (l:ℕ):ℕ:=(ws.map fun w=>b5 w.c l).sum
lemma Nh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List H} (hnd:(ws.map H.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e0 ws l ≤ ((ws.map H.tt).toFinset.filter (fun t=>d2 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e0]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(p7 hwf_w).2 l hl
  simp only [e0,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map H.tt).toFinset.filter (fun t=>d2 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d2 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold e0 at iht;omega
  . have hc0:b5 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def k7 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List H):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b5 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   h7 (c9 M_l) (d5 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f5 M_l av (w.tt&&&M_l)) /\
   b5 pz l+lb_l+e0 ws l=32+u+k
lemma Nt {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List H}
  (h:k7 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  k7 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma B0 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f7 (c9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:k7 avM_fn lanes k nu pz ws)
  (htr:f2 (c9 M) (d5 M) target nu zs (ws.map H.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f9 lanes.length=f9 lanes.length:=by
 rw [q9 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map H.tt).toFinset,f5 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=U8 hsub_l ht0_l ht1_l zs nu (ws.map H.tt).toFinset av htr hav_fs
 have hb_all:=W9 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (F5 hb_all (by omega) hun)
 have hfc:=Nh hnd hwf hl
 omega
lemma Nc {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List H} {a b:H} :
  ∀ (l1 acc:List H) (accCut:ℕ) (post:List H) (c:e4),
   (c ∈ g9 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (b3 d l1)) (g8 pre (l1.reverse++acc) post) post false \/
    c ∈ g9 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (b3 d l1)) (g8 pre (l1.reverse++acc) post) post true) ->
   c ∈ f4 cell m60 guard d maxNext sz ls pz ws a (c8 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,f4,List.mem_append,List.reverse_nil,t0,e3,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,f4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h9,e3,Nat.or_assoc] using hc
lemma Nd {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List H} {a b:H} :
  ∀ (l0 acc:List H) (accCut:ℕ) (l1 post:List H) (c:e4),
   (c ∈ g9 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (b3 d l0)) (b3 d l1)) (g8 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ g9 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (b3 d l0)) (b3 d l1)) (g8 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g0 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g0,List.mem_append,List.reverse_nil,t0,e3,Nat.or_zero] at hc ⊢
  left;exact Nc l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h9,e3,Nat.or_assoc] using hc
lemma Oj {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List H} {a:H} :
  ∀ (l0 acc:List H) (accCut:ℕ) (post:List H) (c:e4),
   c ∈ o7 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b3 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ l9 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,l9,List.mem_append,List.reverse_nil,t0,e3,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,l9,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h9,c8,e3,Nat.or_assoc] using hc
lemma X5 {l1 l2:List H} (hp:l1.Perm l2) (l:ℕ):e0 l1 l=e0 l2 l :=
 (hp.map _).sum_eq
lemma Mr {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List H} {a b nw:H} (isOr:Bool)
  (hwf_a:c7 M pairs lanes a) (hwf_b:c7 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ c9 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:k7 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b5 pz l)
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
  k7 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b5 pz0 l ≤ 62 /\
   b5 pz0 l+b5 nw.c l=b5 pz l+b5 (a.c&&&b.c) l):=by
 have hac_bl:=p7 hwf_a
 have hbc_bl:=p7 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=A6 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact u6 (u6 hwf_a.ha.1 hwf_b.ha.1) (A6 hwf_a.hb.1)
  . exact u6 (A6 hwf_a.ha.1) (u6 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,b5 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,r5,B3]
  . exact Oq h1 h2 h3 h4
  . exact Ot h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,b5 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [r5]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (M7 h1 h2).1
 have hadd:=V3 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=j0 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Na hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,b5 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ b5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b5 ((pz+(a.c&&&b.c)) - nw.c) l+b5 nw.c l=b5 pz l+b5 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:b5 (a.c&&&b.c) l ≤ b5 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    h7 (c9 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f5 M_l av' (w.tt&&&M_l)) /\
    b5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e0 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e0 ws l=b5 a.c l+b5 b.c l+e0 r l:=by
   rw [X5 hperm l];simp only [e0,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e0 (nw::r) l=b5 nw.c l+e0 r l:=by
   simp only [e0,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:b5 a.c l=0/\b5 b.c l=0
  . rcases W0 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,V6 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:b5 (a.c&&&b.c) l=0:=by rw [r5,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,V8 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:b5 (a.c&&&b.c) l=0:=by rw [r5,hboth0.1,hboth0.2];rfl
        omega
  . have hone:b5 a.c l=1\/b5 b.c l=1:=by omega
    have hz_in:f5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (n2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h0];left;simp
         . rw [m3,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [m3,h1,Nat.or_comm,r6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (n2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h0];left;simp
         . rw [m3,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [m3,h1,r6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Op hca1 hcb1).2 hone
      rw [r5] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=j0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e0 (nw::b::r) l=b5 b.c l+e0 (nw::r) l:=by
    simp only [e0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=j0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e0 (nw::a::r) l=b5 a.c l+e0 (nw::r) l:=by
    simp only [e0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=j0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=j0 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e0 (nw::a::b::r) l=b5 a.c l+b5 b.c l+e0 (nw::r) l:=by
    simp only [e0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Mw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List H} {a nw:H}
  (hwf_a:c7 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d5 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:k7 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b5 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  k7 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b5 pz0 l ≤ 62/\b5 pz0 l=b5 pz l - b5 a.c l):=by
 have hac_bl:=p7 hwf_a
 have hsub0:=j0 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    h7 (c9 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f5 M_l av' (w.tt&&&M_l)) /\
    b5 (pz - a.c) l+lb_l+e0 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e0 ws l=b5 a.c l+e0 r l:=by
   rw [X5 hperm l];simp only [e0,List.map_cons,List.sum_cons]
  have hsum_nwr:e0 (nw::r) l=b5 a.c l+e0 r l:=by
   simp only [e0,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:b5 a.c l=0
  . rcases W1 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,V6 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,V9 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':b5 a.c l=1:=by omega
    have hz_in:f5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,B2 (hL_sub _ hmem)]
     rcases (n2 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,hr_av,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    . exact hz_in
    . rw [hwa];exact hav_ws a ha_in
    . exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=j0 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e0 (nw::a::r) l=b5 a.c l+e0 (nw::r) l:=by
    simp only [e0,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Pi {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f7 (c9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:k7 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:i0 (c9 M) (d5 M) target nb.toNat ls zs (ws.map H.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map H.tt≠[target]) :
  ∃ (c:e4) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b3 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g0 M (2^pairs.length - 1) (f9 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g0 M (2^pairs.length - 1) (f9 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ l9 M (2^pairs.length - 1) (f9 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
    k7 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    i0 (c9 M) (d5 M) target nb'.toNat c.ls zs' (c.ws.map H.tt).toFinset:=by
 have htr:=j1 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=F0 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f9 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ b5 pz l :=
   (q9 lanes.length pz hinv.1).mp (B0 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:f2 (c9 M) (d5 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List H),
    (cws.map H.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
    (cws.map H.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ o5 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold o5;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=L3 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=A8 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=j1 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=l3 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map H.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map H.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg H.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:H} {l0 l1 post:List H},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map H.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ c9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      i0 (c9 M) (d5 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List H,(cws.map H.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
       (cws.map H.tt).toFinset=insert z rest->b3 d cws=m60) ->
      ∃ c ∈ g0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
        k7 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        i0 (c9 M) (d5 M) target nu_out c.ls zs' (c.ws.map H.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=j1 htl_por_out
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map H.tt).Nodup:=(hperm.map H.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map H.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map H.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map H.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:c7 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c7 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g1 M z ws=true :=
      X3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:f6 ls a.tt b.tt z=true:=u9 ls a.tt b.tt z hpor_ab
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
     let nw:H:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Qo hwf_a hwf_b
      . subst hz_eq;exact Rj hwf_a hwf_b
     have henne:∀ v,v ∈ r.map H.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map H.tt).toFinset=insert a.tt (insert b.tt (r.map H.tt).toFinset):=by
       ext x;simp [(hperm.map H.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map H.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Mr (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Nt hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map H.tt).Nodup/\(∀ w ∈ cws,c7 M pairs lanes w) /\
       (cws.map H.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map H.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map H.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map H.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map H.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map H.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map H.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map H.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map H.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map H.tt).toFinset=insert z rest:=by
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
         rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':k7 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=B0 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [q9 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(q9 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:b5 cpz l ≤ b5 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=p7 hwf_a;have hbc_bl:=p7 hwf_b
       have h31:∀ j < lanes.length,31 ≤ b5 pz0 j:=by
        intro j hj
        have hq:b5 pz0 j+b5 nw.c j=b5 pz j+b5 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(p7 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(j0 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(j0 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=j0 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=j0 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b3 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (b3 d post)=b3 d r:=by
      simp [r,u7,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ g9 M m60 gd d (k+3) ws.length ls pz ws a b (c8 d a) (c8 d b)
       (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) r post isOr:=by
      unfold g9
      have hpor':f6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e9,e3,← hz_eq] using hpor_b
      have hfr':g1 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e9,e3,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (b3 d post)) (if d then zs1 else zs0) =
        c8 d nw|||b3 d r:=by
       rw [hbase_cut,e3,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:H)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc,e9,e3,n6]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (b3 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c8 d nw|||b3 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e9,e3,n6] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c8 d nw|||b3 d r) m60=true:=by simpa [Nat.beq_eq,h9] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||b3 d r) (c8 d b)) m60=true:=by
         rw [Nat.beq_eq,e3,← hcut,h9,h9]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (b3 d r).testBit i <;> cases (c8 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||b3 d r) (c8 d a)) m60=true:=by
         rw [Nat.beq_eq,e3,← hcut,h9,h9]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (b3 d r).testBit i <;> cases (c8 d a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have hmem_out:⟨z,cpz,cws⟩ ∈ g0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Nd l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g8 (l0.reverse++[]) l1.reverse post=r:=by simp [g8,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por_out⟩
    have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr hlt))
    by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
    . have hcut_ws:b3 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact L5 hp hwf htr
         | true=>simp at hnb0
       . exact A8 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:i0 (c9 M) (d5 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact My htl_por hclen
      have hcut_child:∀ (cws:List H),(cws.map H.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
        (cws.map H.tt).toFinset=insert z rest->b3 false cws=m60:=fun cws _ hwfc hfc =>
       L5 hp hwfc (hfc ▸ j1 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Y8 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Y6 M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
    . have hnb1:nb=true:=by
       cases nb with
       | false=>simp at hmono
       | true=>rfl
      subst hnb1
      have hne_len:Nat.beq ws.length (k+4)=false:=by
       cases hb:Nat.beq ws.length (k+4)
       . rfl
       . exfalso;exact hmono (by simp [hb])
      obtain ⟨l0,l1,post,hws | hws⟩:=Y8 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>w6 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Y6 M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>w6 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:i0 (c9 M) (d5 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=j1 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=l3 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map H.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g1 M z ws=true :=
      X3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:m6 ls a.tt z=true:=Qc ls a.tt z (by
      rcases hpor_c with h0 | hm | hlt
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr hlt))
     obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
     let r:=l0++post
     have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
     have hnd_ar:((a::r).map H.tt).Nodup:=(hperm.map H.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map H.tt:=(List.nodup_cons.mp hnd_ar).1
     have hr_nd:(r.map H.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:c7 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:H:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      subst hzeq
      exact Qp (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v ∈ r.map H.tt<->v ∈ rest/\v≠a.tt:=by
      intro v
      have hbase:(ws.map H.tt).toFinset=insert a.tt (r.map H.tt).toFinset:=by
       ext x;simp [(hperm.map H.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map H.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
     have hli:=Mw (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z ∉ r.map H.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map H.tt).Nodup:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w ∈ cws,c7 M pairs lanes w:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
     have hfc:(cws.map H.tt).toFinset=insert z rest:=by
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
      rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
     have hcpz_gd:cpz&&&gd=gd:=B0 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [q9 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(q9 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=p7 hwf_a
        have hsa:=j0 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b3 false cws=m60:=L5 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b3 false l0)) (b3 false post)=b3 false r:=by
      simp [r,u7]
     have hun:⟨z,cpz,cws⟩ ∈ o7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b3 false l0)) r post:=by
      unfold o7
      have hpor':m6 ls a.tt (Nat.xor M a.tt)=true:=by simpa [n6,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g1 M (Nat.xor M a.tt) ws=true:=by simpa [n6,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        a.b,a.a,a.c⟩:H)=nw:=by
       simp [nw,hzeq,e9,n6]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b3 false l0)) (b3 false post)) (Nat.land a.hi a.s1) =
        c8 false nw|||b3 false r:=by
       rw [hbase_cut,e3,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (c8 false nw|||b3 false r) m60=true:=by simpa [Nat.beq_eq,h9] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 false nw|||b3 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e3,← hcut0,h9,h9]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((c8 false nw).testBit i||(b3 false r).testBit i||(c8 false a).testBit i) =
             ((c8 false nw).testBit i||((c8 false a).testBit i||(b3 false r).testBit i))
         cases (c8 false nw).testBit i <;> cases (b3 false r).testBit i <;> cases (c8 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ l9 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ l9 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Oj l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem W7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f7 (c9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List H),
   (ws.map H.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
   k7 avM_fn lanes k nb.toNat pz ws ->
   i0 (c9 M) (d5 M) target nb.toNat ls zs (ws.map H.tt).toFinset ->
   zs.length ≤ k ->
   f8 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=F0 hnd hpor
  cases nb <;> simp [f8,m4,Y2,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold f8 m4;simp only [Bool.false_eq_true,↓reduceIte];exact L6 hnd (j1 hpor) hle
   . unfold f8 m4;simp only [↓reduceIte];exact L6 hnd (j1 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold f8 m4;simp only [Bool.false_eq_true,↓reduceIte];exact W4 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j1 hpor) hle
    . unfold f8 m4;simp only [↓reduceIte];exact W4 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j1 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Om M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k nb ⟨ls,pz,ws⟩
    rw [Bool.or_eq_true]
    by_cases hg:ws.map H.tt=[target]
    . left;simp [Y2,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Pi hp hL_ok hnd hwf hinv hpor hle hg
      unfold k8
      simp only [Rg]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (b3 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def q1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*q1 tt rest
def q2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*q2 tt rest
lemma Nm (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  B6 (q1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [q1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q1
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [l4]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q1 tt rest)/64 =
       q1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Nn (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  B6 (q2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [q2],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q2
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q2 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [l4]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q2 tt rest)/64 =
       q2 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma B5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List H} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d1 ws < 64^lanes.length /\
  ∀ l < lanes.length,b5 (d1 ws) l=e0 ws l/\e0 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d1,e0,F8],by simp [e0]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=p7 hwf_w
  have hadd:=V3 lanes.length w.c (d1 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change b5 (w.c+d1 rest) l=b5 w.c l+e0 rest l /\
   b5 w.c l+e0 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e8:ℕ:=36
def a7:ℕ:=68719476735
def e7:ℕ:=2470617980
lemma Qa:a7=2^e8 - 1:=by decide +kernel
lemma r8 (r:ℕ):a7.testBit r=decide (r < e8):=by
 rw [Qa,Nat.testBit_two_pow_sub_one]
def Z0:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def So (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def q5:List (List Bool):=Z0.map So
def V:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def z5 (M:ℕ):Finset ℕ:=(V.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a2 (M k:ℕ):Prop:=¬ f7 (c9 M) (d5 M) (e7&&&M) k 1 (z5 M)
def x8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:H):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (m8 pairs w.tt)&&Nat.beq w.hi (m7 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (q1 w.tt lanes)&&Nat.beq w.b (q2 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def z6 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=m8 pairs w
 let hi:=m7 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=q1 w lanes
 let b:=q2 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def n3:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then n3 xs acc else n3 xs (x::acc)
lemma F7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (h:x8 M pairs lanes w=true):c7 M pairs lanes w:=by
 unfold x8 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e9,e3,n6] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Nm w.tt lanes
 . rw [hb];exact Nn w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d7 (H:List (List Bool)) (i:ℕ):ℕ:=q7 (H.map fun w=>w.getD i false)
theorem Ou (H:List (List Bool)) (i r:ℕ) :
  (H.map fun w=>w.getD i false).getD r false=(H.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases H[r]? <;> simp
theorem n9 (H:List (List Bool)) (i r:ℕ) :
  (d7 H i).testBit r=(H.getD r []).getD i false:=by
 rw [d7,M4,Ou]
theorem N1 {H:List (List Bool)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem N0 {H:List (List Bool)} {r:ℕ} (h:H.length ≤ r):H.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ow {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Ov {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem X8 (H:List (List Bool)) (g:Gate) (r:ℕ) :
  (H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < H.length
 . simp [h]
 . simp [h]
theorem N5 {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d7 (H.map (fun w=>step w g)) i=d7 H i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n9,n9,X8]
 by_cases h:r < H.length
 . simp only [h,↓reduceIte];rw [Ow (by rw [hl _ (N1 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [N0 (Nat.le_of_not_lt h)]
theorem Pk {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) {i:ℕ}
  (hi:L ≤ i):d7 H i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n9,Nat.zero_testBit]
 by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (N1 h)];exact hi)
 . rw [N0 (Nat.le_of_not_lt h)];rfl
theorem Qf {H:List (List Bool)} (hN:H.length=e8) (i r:ℕ) (hr:e8 ≤ r) :
  (d7 H i).testBit r=false:=by
 rw [n9,N0 (by omega)];rfl
lemma Y7 {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x&&&a7=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,r8]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Z1 {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x|||a7=a7:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,r8]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def N6 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem q3 {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=e8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i false)) /\
   (e8 ≤ r->z.testBit r=false)) :
  d7 (H.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n9,X8]
 by_cases h:r < H.length
 . simp only [h,↓reduceIte]
   have:=Ov (w:=H.getD r []) (g:=g)
   rw [hl _ (N1 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Z7:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def o3 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Z7 g.op).length
lemma Mp (C:Circuit):o3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold o3 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Pm {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=e8) (av:Finset ℕ) (hinv:∀ i,f5 a7 av (d7 H i))
  (g:Gate) (hg:N6 g) :
  ∃ z,(f5 a7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c9 a7 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d5 a7 a)) /\
   d7 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Qf hN
 have hmk:∀ r,e8 ≤ r->a7.testBit r=false:=fun r hr=>by rw [r8];simp;omega
 have hmk':∀ r,r < e8->a7.testBit r=true:=fun r hr=>by rw [r8];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d7 H i,Or.inl (hinv i),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [n9,GateOp.eval],hi i r⟩
  . refine ⟨d7 H i,Or.inl (hinv i),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [n9,GateOp.eval],hi i r⟩
  . refine ⟨a7^^^d7 H i,?_,q3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a7^^^d7 H i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a7^^^d7 H i=a7
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d7 H i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,n9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d7 H i&&&d7 H j,?_,q3 hl hN _ _ ?_⟩
    . by_cases hz0:d7 H i&&&d7 H j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d7 H i&&&d7 H j=a7
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Y7 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Y7 (hi i)];exact hinv i
            . by_cases he:d7 H i=d7 H j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [n9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d7 H i|||d7 H j,?_,q3 hl hN _ _ ?_⟩
    . by_cases hz0:d7 H i|||d7 H j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d7 H i|||d7 H j=a7
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Z1 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Z1 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d7 H i=d7 H j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [n9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a7^^^d7 H i,?_,q3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a7^^^d7 H i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a7^^^d7 H i=a7
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d7 H i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,n9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def B8 (gs:List Gate) (H:List (List Bool)):List (List Bool) :=
 gs.foldl (fun H g=>H.map (fun w=>step w g)) H
theorem Pt (gs:List Gate) :
  ∀ H,B8 gs H=H.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro H;simp [B8]
 | cons g gs ih=>intro H;show B8 gs (H.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Pu (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,N6 g)
  (ht0:tgt≠0) (ht1:tgt≠a7) :
  ∀ (L:ℕ) (H:List (List Bool)) (av:Finset ℕ),(∀ w ∈ H,w.length=L)->H.length=e8 ->
   (∀ i,f5 a7 av (d7 H i))->∀ o,d7 (B8 gs H) o=tgt ->
   f7 (c9 a7) (d5 a7) tgt gs.length (o3 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Pm hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(H.map (fun w=>step w g)).length=e8:=by simp [hN]
  have hnc_le:o3 gs ≤ o3 (g::gs):=by
   unfold o3;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f5 a7 av (d7 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [N5 hl g hi];exact hinv i
    exact Or.inl (u5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f5 a7 (insert z av) (d7 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [N5 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     u5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f5 a7 (insert z av) (d7 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [N5 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:o3 (g::gs)=o3 gs+1:=by
     unfold o3;rw [List.filter_cons,if_pos (by simp [Z7,hnot])];simp
    have hsub:o3 (g::gs) - 1=o3 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Rn:q5.length=e8:=by decide +kernel
lemma Z6:∀ w ∈ q5,w.length=12:=by decide +kernel
lemma X0:e7≠0/\e7≠a7/\e7&&&a7=e7:=by decide +kernel
lemma Qi:(List.range 12).all (fun i =>
 let x:=d7 q5 i
 Nat.beq x 0||Nat.beq x a7||(V.map (fun u=>Nat.land u a7)).contains x)=true:=by decide +kernel
def r7 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Nx (i j w k:Nat) :
  (r7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [r7]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [r7,if_pos h] using h
   . simp only [r7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [r7,if_pos h] using h.symm
   . simp only [r7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold r7
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def g5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>r7 i j (g5 xs w)
def M1:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (M1 xs)
theorem A7 (xs:List (Nat×Nat)) (w k:Nat) :
  (g5 xs w).testBit k=w.testBit (M1 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Nx i j _ k).trans (ih _)
theorem Nv (xs:List (Nat×Nat)):Function.Injective (g5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(M1 xs).surjective k
 simpa only [A7] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Nu (xs:List (Nat×Nat)) (a b:Nat) :
  g5 xs (a&&&b)=g5 xs a&&&g5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [A7,Nat.testBit_land]
theorem Od (xs:List (Nat×Nat)) (a b:Nat) :
  g5 xs (a|||b)=g5 xs a|||g5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [A7,Nat.testBit_lor]
theorem Nw (xs:List (Nat×Nat)) (a b:Nat) :
  g5 xs (a^^^b)=g5 xs a^^^g5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [A7,Nat.testBit_xor]
theorem No (xs:List (Nat×Nat)):g5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [A7]
theorem V1 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f7 (c9 m) (d5 m) g k nu s ->
  f7 (c9 (g5 xs m)) (d5 (g5 xs m))
   (g5 xs g) k nu (s.image (g5 xs)):=by
 let f:=g5 xs
 have fi:Function.Injective f:=Nv xs
 have z0:f 0=0:=No xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h
  exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hpos,a,ha,z,hz,next⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Nu xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Od xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Nw xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def X (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f7 (c9 M) (d5 M) (e7&&&M) k 1 (g3 M A)
def t1:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::t1 xs (am/2) else t1 xs (am/2)
def B (am:ℕ):List ℕ:=t1 V am
theorem Nq {M k:ℕ} (h:a2 M k):X M V k:=h
theorem W5 {M k:ℕ} (h:X M V k):a2 M k:=h
theorem Px {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g3 M A ⊆ g3 M A':=by
 intro x hx
 simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem V2 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':X M A' k):X M A k :=
 fun hb=>h' (w7 hb (Px h))
theorem Nf {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':X M A' k):X M A k :=
 V2 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem F4 (L:List ℕ):∀ (am a:ℕ),a ∈ t1 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [t1] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [t1] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Mq (am:ℕ) {M k:ℕ} (h:a2 M k):X M (B am) k :=
 V2 (fun a ha=>F4 V am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g3 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i0 (c9 M) (d5 M) (e7&&&M) 1 0 zs S
theorem K7 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  X M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Ob hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Ol (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def C0 (M:ℕ) (req:List ℕ) (l:List H):Bool :=
 req.all (fun r=>(l.map H.tt).contains (Nat.land r M))
def g6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List H :=
 let pairs:=n4 M target (List.range e8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (n3 raw []).map (z6 pairs lanes)
def p9 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List H)
  (A:List ℕ):Bool :=
 let pairs:=n4 M target (List.range e8)
 Nat.beq (Nat.land M a7) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f9 lanes.length) &&
 Nat.beq binit (g4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map H.tt).Nodup &&
 inpw.all (x8 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map H.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a1 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=n4 M target (List.range e8)
 Nat.beq (Nat.land M a7) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f9 lanes.length) &&
 Nat.beq binit (g4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Og (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List H)
  (A:List ℕ) :
  p9 M target ngoal m60 guard binit K lanes inpw A =
   (a1 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map H.tt).Nodup &&
   inpw.all (x8 M (n4 M target (List.range e8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map H.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem X7:∀ (xs acc:List ℕ) (y:ℕ),y ∈ n3 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [n3]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [n3,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [n3,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Oh:∀ (xs acc:List ℕ),acc.Nodup->(n3 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [n3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [n3,if_pos hc];exact ih acc h
  . rw [n3,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Sn (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(z6 pairs lanes w).tt=w:=rfl
theorem Pq (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (z6 pairs lanes)).map H.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Sn]
theorem Y3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (g6 M target lanes A).map H.tt =
   n3 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Pq _ _ _
theorem Pl {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  x8 M pairs lanes (z6 pairs lanes y)=true:=by
 unfold x8 z6
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem X9 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:H}
  (hw:w ∈ g6 M target lanes A) :
  ∃ x ∈ A,w=z6 (n4 M target (List.range e8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [g6,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(X7 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem M0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target ngoal m60 guard binit K lanes=true) :
  p9 M target ngoal m60 guard binit K lanes (g6 M target lanes A) A=true:=by
 rw [Og,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Y3];exact Oh _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=X9 hw
   exact Pl (by rw [e9,e9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((g6 M target lanes A).map H.tt).contains (Nat.land x M))=true
   rw [Y3]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (X7 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=X9 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Py ha hl
theorem Np {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Ml {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:X M A K) :
  Y M A K req:=by
 intro zs S hle hS _ hpor
 exact h (w7 (F5 (U9 (j1 hpor)) hle (le_refl 1)) hS)
theorem X6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List H}
  {A req:List ℕ}
  (hchk:p9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>C0 M req l&&o8 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i0 (c9 M) (d5 M) target 1 0 zs (l.map H.tt).toFinset) :
  Y M A K req:=by
 unfold p9 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n4 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=M2 M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f7 (c9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e7&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp
  have hc:=hL_chk p hp
  exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map H.tt).Nodup:=by
  have hsubl:(l.map H.tt).Sublist (inpw.map H.tt):=List.Sublist.map H.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw =>
  F7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map H.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i0 (c9 M) (d5 M) target 1 0 zs (l.map H.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j1 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l3 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F1 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=B5 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (g4 K lanes) (d1 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k7 (fun M'=>g3 M' A) lanes K 1 (binit - d1 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - d1 l)&&&guard=guard:=by
  rw [hguard]
  exact B0 (avM_fn:=fun M'=>g3 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=w6 hpairs hwf_l htr'
    rw [hl,t0] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e8
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,r8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e8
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
         rw [Nat.testBit_land,r8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,L7,B4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:o8 m60 guard binit K l=true:=by
  unfold o8
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact w6 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact A8 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact L3 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:C0 M req l=true:=by
  simp only [C0,List.all_eq_true,e9,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>C0 M req l&&o8 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Mz {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List H}
  {A:List ℕ}
  (hchk:p9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hSingle:o8 m60 guard binit K inpw=true ->
   !f8 M target ngoal m60 guard K true 0 (Nat.sub binit (d1 inpw)) inpw=true) :
  Y M A K A:=by
 unfold p9 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n4 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=M2 M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f7 (c9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e7&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp
  have hc:=hL_chk p hp
  exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_eq:l=inpw:=by
  apply List.filter_eq_self.mpr
  intro w hw
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw)
  have hru:=hreq u hu_in
  rw [hu_eq] at hru
  exact decide_eq_true hru
 have hwf_l:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>F7 (hwf_inpw w hw)
 have hl_fs:(inpw.map H.tt).toFinset=S:=by
  rw [← hl_eq]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i0 (c9 M) (d5 M) target 1 0 zs (inpw.map H.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j1 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=l3 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=F1 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=B5 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (g4 K lanes) (d1 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k7 (fun M'=>g3 M' A) lanes K 1 (binit - d1 inpw) inpw:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - d1 inpw)&&&guard=guard:=by
  rw [hguard]
  exact B0 (avM_fn:=fun M'=>g3 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=w6 hpairs hwf_l htr'
    rw [hl,t0] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e8
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,r8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e8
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
         rw [Nat.testBit_land,r8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,L7,B4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:o8 m60 guard binit K inpw=true:=by
  unfold o8
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact w6 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact A8 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact L3 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=W7 (avM_fn:=fun M'=>g3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d1 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !f8 M target ngoal m60 guard K true 0 (binit - d1 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem E8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d1 (g6 M target lanes A)),g6 M target lanes A⟩]:List e4).all
   (fun s=>!f8 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Mz (M0 hchk) hL (fun _=>by simpa using hRoot)
theorem Nb {K m:ℕ}
  (hprop:V.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (h:Y a7 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ i0 (c9 a7) (d5 a7) e7 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp hprop x (F4 V m x hx)
  simpa [Bool.and_eq_true,e9,and_assoc] using hp
 have ht:e7&&&a7=e7:=X0.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a9 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':X M A' k):X M A k:=Nf h h'
theorem a4 (am:ℕ) {M k:ℕ} (h:a2 M k):X M (B am) k:=Mq am h
theorem Z {M k:ℕ} (h:a2 M k):X M V k:=h
theorem a8 {M k:ℕ} (h:X M V k):a2 M k:=h
theorem b9 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=Ol w hA h1 h2
theorem b8 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Np hsub h
theorem v4 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:X M A K):Y M A K req:=Ml req h
theorem i4 {M K:ℕ} {A:List ℕ} (h:Y M A K []):X M A K:=K7 h
theorem e6 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem d0 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=e6 (e6 (e6 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=d0 (e6 (e6 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=d0 (e6 h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=d0 h
def G4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma U7 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ G4 M A<->x ∈ g3 M A:=by
 simp only [G4,g3,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (g5 xs M) M' &&
 Nat.beq (g5 xs (Nat.land e7 M)) (Nat.land e7 M') &&
 (G4 M A).all (fun x=>(G4 M' A').contains (g5 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:X M' A' k):X M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e9,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=V1 xs M (e7&&&M) k 1 (g3 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply w7 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact U7.mp (h12 x (U7.mpr hx))
lemma L8:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(t1 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold t1
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (F4 xs (m/2) x hmem),L8 xs (m/2) hnd.2⟩
  . exact L8 xs (m/2) hnd.2
def d4 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a7) M_sub &&
 !Nat.beq (Nat.land e7 M_sub) 0 &&
 !Nat.beq (Nat.land e7 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d2 M_sub u)).length+K_sub)
theorem d8 {M_sub K_sub K m:ℕ}
  (hprop:V.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (hnd:V.Nodup)
  (hKill:d4 M_sub K_sub K (B m)=true)
  (hL:X M_sub (B m) K_sub) :
  Y a7 (B m) K (B m):=by
 unfold d4 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e7&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e7&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e7&&&a7=e7:=X0.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp hprop x (F4 V m x hx)
  simpa [Bool.and_eq_true,e9,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=j1 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,f5 M_sub (g3 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=U8 hM_sub ht0 ht1 zs 1 (B m).toFinset (g3 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=L8 V m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d2 M_sub w=true)) =
   ((B m).filter (fun w=>d2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d2 M_sub w=true)).card =
   ((B m).filter (fun w=>d2 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (F5 hbm hmc_le_k (le_refl 1))
def w9 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List H->List ℕ->ℕ->ℕ->ℕ->List H->List e4
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e4) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e4) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (o4 m60 l) (Nat.beq len K))
       (Nat.beq (e1 l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e4) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e4)
       (Bool.rec (motive:=fun _=>List e4) []
        (w9 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e4) []
       (w5 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e4) []
         (w5 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e4) []
           (w9 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def l8 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List H):List e4 :=
 w9 m60 guard K req M inpw (x9 true inpw) 0 binit 0 []
lemma Pj (l1 l2:List H):d1 (l1++l2)=d1 l1+d1 l2:=by
 induction l1 with
 | nil=>simp [d1]
 | cons w ws ih=>change w.c+d1 (ws++l2)=(w.c+d1 ws)+d1 l2;omega
lemma Pv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m2,m1]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma K8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List H} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b3 d ws).testBit r=false:=by
 rw [p8]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Pv (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma V0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List H} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (h:b3 false ws=2^pairs.length - 1) :
  b3 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,p8,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [p8,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [K8 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma U5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List H} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,c7 M pairs lanes w) (hwfw:∀ w ∈ ws,c7 M pairs lanes w)
  (hfull:b3 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b3 true l1) (b3 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((b3 true l1)|||(b3 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,u7,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [p8,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b3 true ws).testBit r=true:=by
      rw [p8,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [K8 hwf1 r hge,K8 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Nj {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List H} (hwf_p:∀ w ∈ p,c7 M pairs lanes w) (hwf_q:∀ w ∈ q,c7 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(g4 K lanes - d1 (p++q))&&&f9 lanes.length=f9 lanes.length) :
  (g4 K lanes - d1 p)&&&f9 lanes.length=f9 lanes.length:=by
 have hbi:=F1 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,c7 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=B5 hwf_pq (by omega)
 have hsc_p:=B5 hwf_p (by simp at hlen;omega)
 have hsub_pq:=j0 lanes.length (g4 K lanes) (d1 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=j0 lanes.length (g4 K lanes) (d1 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [q9 lanes.length _ hsub_pq.1] at hg
 rw [q9 lanes.length _ hsub_p.1]
 intro idx hidx
 have h1:=hg idx hidx
 rw [hsub_pq.2 idx hidx,(hsc_pq.2 idx hidx).1] at h1
 rw [hsub_p.2 idx hidx,(hsc_p.2 idx hidx).1]
 have hle_sl:e0 p idx ≤ e0 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
  induction p with
  | nil=>simp [e0]
  | cons w ws ih=>simp only [List.cons_append,e0];exact Nat.add_le_add_left ih _
 omega
lemma U6 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List H),
   l2.Sublist ws ->
   ((acc.reverse++ws).map H.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c7 M pairs lanes w) ->
   C0 M req (acc.reverse++l2)=true ->
   o8 (2^pairs.length - 1) (f9 lanes.length) (g4 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g4 K lanes - d1 (acc.reverse++l2),acc.reverse++l2⟩:e4) ∈
    w9 (2^pairs.length - 1) (f9 lanes.length) K req M ws (x9 true ws)
     acc.length (g4 K lanes - d1 acc.reverse) (b3 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold o8 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e9] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b3 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact V0 hwf hnc
  unfold w9
  have hcond1:(!acc.isEmpty&&Nat.beq (b3 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (o4 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (e1 acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   rw [o1]
   cases h1:acc.length.beq (K+1)
   . simp only [e5,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e5,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [e5,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,g4 K lanes - d1 acc.reverse,acc.reverse⟩:e4) ∈
   Bool.rec (motive:=fun _=>List e4) [] [⟨0,g4 K lanes - d1 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (o4 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (e1 acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:c7 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,c7 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold o8 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e9] at hok_u
  have hcut_full:b3 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact V0 hwf_l hnc
  rw [Pg true (w::ws)]
  unfold w9
  simp only [List.mem_append]
  cases hsub with
  | cons _ hsub' =>
   left
   have hnot_req:req.any (fun r=>Nat.beq (Nat.land r M) w.tt)=false:=by
    cases hr_any:req.any (fun r=>Nat.beq (Nat.land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,hr_in,hr_eq⟩:=List.any_eq_true.mp hr_any
      have hreq_all:=List.all_eq_true.mp hreq r hr_in
      rw [List.contains_iff_mem] at hreq_all
      have hwt_eq:Nat.land r M=w.tt:=Nat.beq_eq.mp hr_eq
      rw [hwt_eq] at hreq_all
      rw [List.map_append,List.nodup_append] at hnd
      obtain ⟨hnd1,hnd2,hdisj⟩:=hnd
      rw [List.map_cons,List.nodup_cons] at hnd2
      rw [List.map_append,List.mem_append] at hreq_all
      rcases hreq_all with h_in_acc | h_in_l2
      . exact hdisj w.tt h_in_acc w.tt (List.mem_cons_self) rfl
      . exact hnd2.1 ((List.Sublist.map H.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (b3 true acc.reverse) (b3 true ws)=2^pairs.length - 1 :=
    U5 hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,e5,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map H.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map H.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c7 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | hw2
    . exact hwf_acc x ha
    . exact hwf_ws x hw2
   exact ih acc l2 hsub' hnd' hwf' hreq hok
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have hlen_succ:Nat.ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr
    have hl:=hok_u.1.1.1.2
    simp only [List.length_append,List.length_reverse,List.length_cons] at hl
    omega
   have happ:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have hsum_w:d1 (w::acc).reverse=d1 acc.reverse+w.c:=by
    rw [List.reverse_cons,Pj];change d1 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (g4 K lanes - d1 acc.reverse) w.c =
     g4 K lanes - d1 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,c7 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',c7 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(g4 K lanes - d1 (w::acc).reverse)&&&f9 lanes.length =
     f9 lanes.length:=by
    apply Nj hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b3 true acc.reverse) w.s1=b3 true (w::acc).reverse:=by
    rw [List.reverse_cons,u7]
    change (b3 true acc.reverse)|||w.s1=(b3 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b3 true (w::acc).reverse) (b3 true ws)=2^pairs.length - 1:=by
    apply U5 hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,e5,↓reduceIte,Aa,hpz_eq,e9,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map H.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,c7 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Of {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List H}
  {A req:List ℕ}
  (hchk:p9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:(l8 m60 guard binit K req M inpw).all
   (fun s=>!f8 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=hchk
 unfold p9 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n4 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=M2 M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f7 (c9 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e7&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>F7 (hwf_inpw w hw)
 apply X6 hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d1 l,l⟩:e4) ∈ l8 m60 guard binit K req M inpw:=by
  unfold l8
  rw [hm60,hguard,hbinit]
  have h1:=U6 hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d1,b3] using h1
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map H.tt).Nodup:=hnd_inpw.sublist (hl_sub.map H.tt)
 have htr':=j1 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l3 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F1 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=B5 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (g4 K lanes) (d1 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k7 (fun M'=>g3 M' A) lanes K 1 (binit - d1 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w (hl_sub.subset hw))
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have h1:=W7 (avM_fn:=fun M'=>g3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d1 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d1 l,l⟩ hmem_gen
 change !f8 M target ngoal m60 guard K true 0 (binit - d1 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem b6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:(l8 m60 guard binit K req M (g6 M target lanes A)).all
   (fun s=>!f8 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 Of (M0 hchk) hL hRoots
theorem c6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:(l8 m60 guard binit K [] M (g6 M target lanes A)).all
   (fun s=>!f8 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  X M A K :=
 K7 (b6 hchk hL hRoots)
theorem h8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a2 p.1 (p.2 - 1))
  (hRoots:(l8 m60 guard binit K [] M (g6 M target lanes V)).all
   (fun s=>!f8 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a2 M K :=
 W5 (c6 hchk (fun p hp=>Nq (hL p hp)) hRoots)
abbrev t4 (cell target ngoal m60 guard k:ℕ) (s:e4):Bool :=
 !f8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev B7 (cell target ngoal m60 guard k:ℕ) (q:Bool×e4):Bool :=
 !f8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (l8 M60 GD BI K req M (g6 M T L A)).all (t4 M T NG M60 GD K)
theorem Pc {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a1 a7 e7 ngoal m60 0 0 K []=true)
  (hprop:V.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (hcov:(l8 m60 0 0 K [] a7 (g6 a7 e7 [] V)).all
   (fun s=>masks.any (fun m=>s.ws.map H.tt==B m))=true)
  (every:∀ m ∈ masks,Y a7 (B m) K (B m)) :
  a2 a7 K:=by
 have hchkA:=M0 (A:=V) hchk
 have hchk0:=hchkA
 unfold p9 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=n4 a7 e7 (List.range e8)
 have hwf_all:∀ w ∈ g6 a7 e7 [] V,c7 a7 pairs [] w :=
  fun w hw=>F7 (hwf_inpw w hw)
 apply W5
 apply K7
 apply X6 hchk0 a3
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (g6 a7 e7 [] V):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d1 l,l⟩:e4) ∈
   l8 m60 0 0 K [] a7 (g6 a7 e7 [] V):=by
  unfold l8
  have h1:=U6 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (g6 a7 e7 [] V) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,f9,g4] using hok_l)
  rw [hm60]
  simpa [d1,b3,f9,g4] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d1 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Nb hprop (every m hm) zs hz hp
abbrev ac:=[(460175040,11)]
abbrev ad:=[(7190208,9),(15179328,9)]
abbrev ae:=B 3071
abbrev af:=B 2047
abbrev ag:=B 4031
abbrev ah:=B 4091
abbrev ai:=B 4094
abbrev aj:=B 4087
abbrev ak:=B 4093
abbrev al:=B 3967
abbrev an:=B 3583
abbrev ao:=B 4079
abbrev ap:=B 3839
abbrev aq:=B 2039
abbrev ar:=B 4063
abbrev au:=B 3063
abbrev aw:=B 4023
abbrev ax:=B 2015
abbrev ay:=B 3835
abbrev az:=B 2043
abbrev aF:=B 3965
abbrev aN:=B 3963
abbrev bc:=B 3807
abbrev bd:=B 2045
abbrev be:=B 4015
abbrev bf:=B 3959
abbrev bg:=B 3055
abbrev bh:=B 4027
abbrev bi:=B 2046
abbrev bj:=B 3579
abbrev bk:=B 3070
abbrev bl:=B 3067
abbrev bn:=B 3838
abbrev bo:=B 4030
abbrev bp:=B 4029
abbrev bq:=B 3966
abbrev br:=B 3575
abbrev bs:=B 3069
abbrev bt:=B 3837
abbrev bu:=B 3823
abbrev bv:=B 3831
abbrev bw:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bx:=0x7ffffffffffffffffffffffff
abbrev bz:=67645734912
abbrev bL:=16515072
abbrev bR:=1056964608
abbrev ca:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cb:=17452565520
abbrev cc:=34905131040
abbrev cd:=2181570690
abbrev ce:=0xffffffffffffffffffffffff
abbrev cf:=0xffffffffffffffff
abbrev cg:=1090785345
abbrev ch:=0x7fffffffffffffff
abbrev ci:=855850227
abbrev cj:=258048
abbrev ck:=57996438966
abbrev cl:=4363141380
abbrev cm:=0x20820820820820820820820820820820820820820820820820
abbrev cn:=63366479611
abbrev co:=8726282760
abbrev cp:=1005567680
abbrev cq:=0x7ffffffffffffffffffffff
abbrev cr:=869219520
abbrev cs:=922975735
abbrev ct:=0x7ffffffff
abbrev cu:=0x820820820820
abbrev cv:=55844621442
abbrev cw:=29451204288
abbrev cx:=822287424
abbrev cy:=0xfffffffffffffff
abbrev cz:=2151817524
abbrev da:=54774414579
abbrev db:=460175040
abbrev dc:=0x20820820820
abbrev dd:=1023663997
abbrev de:=61214628995
abbrev df:=0xffffffffffffff
abbrev dg:=53700403200
abbrev dh:=0xfffffffffffffffffffffffff
abbrev di:=0x20820820820820820820820820820820820
abbrev dj:=0x820820820
abbrev dk:=2151850616
abbrev dl:=53700403250
abbrev dm:=0x820820820820820820
abbrev dn:=318906480
abbrev dp:=289670208
abbrev dq:=0xfffffffff
abbrev dr:=0x20820820820820820
abbrev ds:=536943747
abbrev dt:=13045760
abbrev du:=0x2901cc3466584d20407de3511cb65d4d70457e31cd24f20e
abbrev dv:=971480640
abbrev dw:=852172800
abbrev dx:=0x820820820820820
abbrev dy:=889412981
abbrev dz:=839065600
abbrev ea:=0x20820820820820820820820820
abbrev eb:=2470617980
abbrev ec:=28991141595
abbrev ed:=27924211328
abbrev ee:=13581555
abbrev ef:=0x501ca65c7d63444e200c7921518d70cf85508e814
abbrev eg:=682433664
abbrev eh:=323134016
abbrev ei:=66248858755
abbrev ej:=0x501ca65c4d63447e200c1510cf08e
abbrev ek:=14380470
abbrev el:=956538489
abbrev em:=838860850
abbrev en:=419432000
abbrev eo:=13048896
abbrev ep:=587348160
abbrev er:=546118784
abbrev es:=323100736
abbrev et:=0xfffff
abbrev eu:=52622597251
abbrev ev:=26980717696
abbrev ew:=19332072576
abbrev ex:=939757056
abbrev ey:=835129344
abbrev ez:=0x20820820820820
abbrev fa:=2470486592
abbrev fb:=0x4975136057407046816426c330b44640a3873483c97a381f
abbrev fc:=922975680
abbrev fd:=822284337
abbrev fe:=19634061312
abbrev ff:=0x31048a61c1960047a25cb4c7549508
abbrev fg:=2151817328
abbrev fh:=988524160
abbrev fj:=889412928
abbrev fk:=852176000
abbrev fl:=637536678
abbrev fm:=184594432
abbrev fo:=0x5e34e259f56149e52065c1ca4453444013c3300382
abbrev fp:=0x35939d3da31b41845c0850c200310035f3e332042145e3a23533174144553923d634740b4483893c630a
abbrev fq:=0x29011c2cc4461585d27408de1cd05924f0db20e09a
abbrev fr:=7190235
abbrev fs:=889195893
abbrev ft:=738286593
abbrev fu:=654313959
abbrev fv:=587345955
abbrev fw:=443129856
abbrev fx:=426086400
abbrev fy:=285377404
abbrev fz:=62292471482
abbrev ga:=53700198450
abbrev gb:=52626398272
abbrev gc:=40802347430
abbrev gf:=12782592
abbrev gg:=0x820820820820820820820820
abbrev gh:=0x20820820
abbrev gi:=0x1d004a35c7d66444e22cc1464588d27405de15174b04d64724f0c90db85520e08809a814
abbrev gj:=0x1030a61c1964847a204c3466581d24c07de15114b1571cd4c70530cf0c90d508e088094
abbrev gk:=855846963
abbrev gl:=721599168
abbrev gm:=688036416
abbrev gn:=520222656
abbrev gp:=0x20820820820820820820820
abbrev gq:=203889
abbrev gr:=13312050
abbrev gu:=0x820820
abbrev gv:=0x3ffff
abbrev gw:=939753472
abbrev gx:=835132480
abbrev gy:=822287473
abbrev gz:=805503024
abbrev ia:=57996435510
abbrev ib:=53435633713
abbrev ic:=41876093415
abbrev ie:=340788480
abbrev ig:=306782208
abbrev ii:=302063634
abbrev ij:=29451204315
abbrev ik:=25081939415
abbrev il:=19332145152
abbrev im:=0x30a3dc3564443a22581d22c021e3511cb55d4d74c55230d905309f0d56a1094
abbrev io:=15179328
abbrev ip:=0x39068a21c51608482260674b38d20769951308181f38f68921b515083821
abbrev iq:=0x31048a19c6160047a26064985cb5dd3cd5472596d30c185f6c955b50851a
abbrev ir:=0x31000a61c1964847a24860123d10cb6dd2575458630470535490d5088094
abbrev it:=0x2902cc4467585d21408de2513cb6dd5570c586324d3c76d95530c185f20e
abbrev iu:=0x2901161cc3466580524c07de3511cb65d4d70457e31cd05324f0d520e094
abbrev iv:=0x4014214334630744838940a3cb3ce44f4d25d45d565875a75b7de8e08e1
abbrev iw:=956538432
abbrev ix:=852172850
abbrev iy:=654473703
abbrev iz:=654473664
abbrev ja:=637689894
abbrev jb:=620910949
abbrev jc:=620908544
abbrev jd:=587348195
abbrev je:=469878528
abbrev jf:=419534425
abbrev jg:=216320
abbrev jh:=203840
abbrev ji:=0xffffffff
abbrev jj:=57982283190
abbrev jk:=54525955250
abbrev jl:=54525952050
abbrev jm:=29451093723
abbrev jn:=28998219456
abbrev jo:=23991420288
abbrev jp:=23628088726
abbrev jq:=23622321536
abbrev jr:=14913024
abbrev js:=0x3d124b6dd5570c5863
abbrev jt:=204850
abbrev ju:=7190208
abbrev jv:=4457553
abbrev jw:=0x259e59a5965965924a28a28a28a269a69a69a69a68a38e38e4
abbrev jx:=681909248
abbrev jy:=620908581
abbrev jz:=604068995
abbrev ka:=587345920
abbrev kb:=460173339
abbrev kc:=453097152
abbrev kd:=419534400
abbrev ke:=318906740
abbrev kf:=289571392
abbrev kg:=50344128
abbrev kh:=12779568
abbrev kk:=0x5cb5c54c74c131061c7a248a184016006480508502549543
abbrev kl:=0x3dc41b45831d39a35954a5895c648b5084c70c41408628de
abbrev km:=0x31060a49c1960047a248649874b5dd6474d96c955b68851a
abbrev kn:=9247875
abbrev ko:=53687296050
abbrev kp:=4333680
abbrev kq:=40802347392
abbrev kr:=33286125535
abbrev ks:=27924209690
abbrev kt:=27924209664
abbrev ku:=27924104858
abbrev kv:=24696063447
abbrev kw:=23622321558
abbrev kx:=21810382080
abbrev ky:=0x2d019c1d624422274c6526c069e3573c53a354151f0a1
abbrev kz:=0x20820
abbrev la:=237177
abbrev lc:=212211
abbrev ld:=839068850
abbrev lf:=838864050
abbrev lg:=620910912
abbrev lh:=596523200
abbrev li:=570564642
abbrev lj:=436314112
abbrev lk:=251720640
abbrev ll:=13312000
abbrev lm:=12848192
abbrev ln:=0x6dd0c55573cb25186340a38861900149330718d79f
abbrev lp:=0x4d65544453003444013c23831ca24865c6da7e2860
abbrev lq:=0x45c31b3d841d39a3592ca1895d64951440038e27a1
abbrev lr:=0x2901cc3466584d20407de2513cb6dd5570c586320e
abbrev lu:=0x2901cc3466584d20407de21138b69d51708582324f
abbrev lv:=0x11c0db09805d01a15938c3512061cb5124d781e7e3
abbrev lw:=0x401423463074483c940a38b4d25d465875a7de8e0
abbrev lx:=7633633728
abbrev ly:=7633633287
abbrev lz:=6817408
abbrev ma:=5059776
abbrev mb:=0x259659e79e79e38e49249218628a28a38e38e3
abbrev md:=0x20820820820820820820820820820820820820
abbrev me:=54526156800
abbrev mf:=54525955200
abbrev mg:=53435433009
abbrev mh:=46170901227
abbrev mi:=36507361314
abbrev mj:=32212379550
abbrev ml:=28998108891
abbrev mm:=28353496730
abbrev mo:=23628087318
abbrev mq:=22900901205
abbrev mr:=155686
abbrev ms:=14114165
abbrev mt:=13847860
abbrev mu:=13315250
abbrev mv:=0x8e38e38e3861
abbrev mw:=0x7fffffffffffffffffffffffffffffffffff
abbrev mx:=0x3d124b6dd5570c58633cd2476d95530c185f
abbrev my:=9701733
abbrev mz:=939527680
abbrev nc:=839065650
abbrev nd:=834931776
abbrev nf:=822086769
abbrev ng:=822083633
abbrev nh:=818085888
abbrev ni:=6923904
abbrev nj:=688033792
abbrev nl:=671161345
abbrev nm:=6125015
abbrev nn:=604068992
abbrev np:=604068865
abbrev nq:=425985600
abbrev nr:=402751512
abbrev ns:=335545620
abbrev nt:=318906688
abbrev nv:=285377144
abbrev nx:=285344116
abbrev ny:=285213777
abbrev nz:=0x249249659669a69a69a69a69a68a38e4862
abbrev oa:=0x229a3861862
abbrev ob:=149796
abbrev oc:=1040445374
abbrev od:=0x259a69a69a69a38e38e49218618618a2
abbrev oe:=0x20820820820820820820820820820820
abbrev og:=5858710
abbrev oh:=12848241
abbrev oi:=0x8a69a69a69a69a59659628a28a28e3
abbrev oj:=0x820820820820820820820820820820
abbrev ol:=0x5536d90c18cb8477c988a7868083cd
abbrev oo:=0x40a14275a8e04482ce5d43c9306347
abbrev oq:=0x2902cc4467585d21408de1cd24f20e
abbrev os:=956534841
abbrev ot:=922750455
abbrev ou:=834928689
abbrev ov:=704645802
abbrev ow:=637692288
abbrev ox:=503441280
abbrev oy:=494260224
abbrev oz:=443129882
abbrev o0:=443025024
abbrev o2:=436315776
abbrev o9:=385971671
abbrev pa:=352322880
abbrev pb:=151032384
abbrev pc:=145600
abbrev pd:=79059
abbrev pe:=58888252800
abbrev pf:=55616474304
abbrev pg:=54774411315
abbrev ph:=54539267250
abbrev pi:=54539264050
abbrev pj:=53700406450
abbrev pk:=51552387072
abbrev pl:=46892321515
abbrev pm:=41886317031
abbrev pn:=39728601445
abbrev po:=38168168640
abbrev pp:=37581109475
abbrev pt:=37581109440
abbrev pu:=37580966115
abbrev pv:=30064887552
abbrev pw:=28991031003
abbrev px:=28360418944
abbrev py:=28353496704
abbrev qa:=27269633625
abbrev qb:=25772491904
abbrev qc:=23997187456
abbrev qd:=15032443776
abbrev qe:=15032442894
abbrev qf:=11998593728
abbrev qg:=11814089408
abbrev qh:=11811160779
abbrev qi:=0x259249249249249249218618a2
abbrev qj:=6391296
abbrev qk:=6389784
abbrev ql:=4325440
abbrev qm:=2449473584
abbrev qn:=2151817264
abbrev qo:=2151719424
abbrev qp:=2147623268
abbrev qq:=178923
abbrev qr:=162279
abbrev qs:=15445690
abbrev qt:=13847808
abbrev qu:=13372608
abbrev qv:=10117158
abbrev qw:=0x9a69a69a69a4924924861862
abbrev qx:=0x8e38e38e38e3861861861861
abbrev qy:=0x259659a69a69a68e18618a2
abbrev qz:=0x259659658e39249249248a2
abbrev ra:=990101184
abbrev rb:=971247168
abbrev rc:=956305017
abbrev rd:=939757112
abbrev re:=906194304
abbrev rf:=906190902
abbrev rg:=886263040
abbrev rh:=852176050
abbrev ri:=839068800
abbrev rj:=805506048
abbrev rk:=721423083
abbrev rl:=698784320
abbrev rm:=682167424
abbrev rn:=647651366
abbrev ro:=637692326
abbrev rp:=630610277
abbrev rq:=604068864
abbrev rr:=587204835
abbrev rt:=536875011
abbrev ru:=503439390
abbrev rv:=460064448
abbrev rx:=443131520
abbrev ry:=436209306
abbrev rz:=426088000
abbrev sc:=419532825
abbrev sd:=419432025
abbrev se:=369190272
abbrev sf:=323825664
abbrev sg:=323002944
abbrev sh:=318808896
abbrev si:=306356736
abbrev sj:=306323504
abbrev sk:=302129200
abbrev sl:=285344064
abbrev sn:=201413760
abbrev so:=137172096
abbrev sp:=119304199
abbrev sq:=117469632
abbrev sr:=0x8e58e39249249248618a0
abbrev ss:=0x820820820820820820820
abbrev su:=6657600
abbrev sv:=6656000
abbrev sw:=4793472
abbrev sx:=158118
abbrev sy:=145635
abbrev s2:=0xffffffffffffffffffff
lemma d6:V.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true:=by decide +kernel
lemma d9:V.Nodup:=by decide +kernel
abbrev Mi:List (ℕ×ℕ):=[]
abbrev Mj:List (ℕ×ℕ):=[]
abbrev Mk:=[(lg,7),(cx,7),(jg,5),(jc,5),(872628224,5),(jh,5)]
abbrev Kz:List (ℕ×ℕ):=[]
abbrev La:=[(dw,7)]
abbrev Lb:List (ℕ×ℕ):=[]
abbrev Lc:=[(fw,7),(ni,7),(jr,7),(ex,7),(fk,8),(lz,5),(mz,5),(gw,5)]
abbrev Ld:List (ℕ×ℕ):=[]
abbrev Le:List (ℕ×ℕ):=[]
abbrev Lf:=[(ju,9),(nq,7),(fw,7),(en,5),(lj,5),(ig,5),(dp,5)]
abbrev Lg:List (ℕ×ℕ):=[]
abbrev Lh:=[(io,9),(nq,7),(ex,7),(gw,5),(dp,5),(fx,6),(ey,6),(cx,6)]
abbrev Li:=[(lm,5),(dt,5)]
abbrev Ev:=[(gx,9)]
abbrev Ew:=[(dw,7),(fk,8),(ig,5),(4981952,5),(ll,5),(5058560,5),(dz,5),(dt,5),(dp,5),(ey,6),(eo,6),(cx,6)]
abbrev Db:=[(ob,5),(91520,5),(158080,5),(jg,5),(sx,7)]
abbrev Es:=[(io,9),(fh,10),(cr,10),(fw,7),(lz,5),(sv,5),(dt,5),(rv,9)]
abbrev Ag:=[(gr,7),(dw,7),(ii,5),(jt,5),(ig,5),(dz,5),(kh,5),(gz,5)]
abbrev Lm:List (ℕ×ℕ):=[]
abbrev Ap:=[(en,5),(lj,5),(o2,6),(kd,6)]
abbrev Gk:=[(lk,9),(se,7),(en,5),(pa,5),(o2,6),(je,6),(kc,8)]
abbrev Gl:=[(lk,9),(se,7),(en,5),(pa,5),(o2,6),(je,6)]
abbrev Ff:=[(fh,10),(db,10),(dv,10),(cr,10),(nq,7),(fw,7),(mz,5),(lj,5),(gw,5),(fx,6),(ra,10)]
abbrev Fg:=[(io,9),(fh,10),(db,10),(cr,10),(nq,7),(fw,7),(jr,7),(ex,7),(dw,7),(lz,5),(14909440,5),(sv,5),(mz,5),(lj,5),(gw,5),(dt,5)]
abbrev Lj:=[(gm,7),(ep,7),(pb,5),(fm,5),(45760,5),(170560,5),(kg,5),(ka,5)]
abbrev Lk:=[(jc,5),(jh,5),(lg,6),(cx,6)]
abbrev Cd:=[(kg,5)]
abbrev Ce:=[(ep,7),(sq,7),(jc,5)]
abbrev Ey:=[(iz,9)]
abbrev Fm:=[(ep,7),(fj,8),(kg,5),(pc,5),(79040,5),(jh,5),(pa,5)]
abbrev Am:List (ℕ×ℕ):=[]
abbrev An:=[(2405,4)]
abbrev Fn:=[(ep,7),(fj,8),(kg,5),(ka,5),(pc,5),(79040,5),(jh,5),(352408896,5)]
abbrev Ll:=[(fs,9),(jy,7),(gq,7),(jc,5),(jh,5)]
abbrev Dz:List (ℕ×ℕ):=[]
abbrev Ea:=[(ep,7),(fv,7),(12483,5)]
abbrev Fd:=[(jd,9)]
abbrev Fr:=[(lc,9)]
abbrev Ga:=[(gk,9)]
abbrev Gb:=[(ep,7),(cx,7),(ii,5),(jt,5),(dz,5),(gq,6),(pd,6),(ka,5),(kg,5),(gz,5)]
abbrev Ah:=[(fs,9)]
abbrev Cz:=[(4527168,5),(sv,5)]
abbrev Fa:=[(ni,8)]
abbrev Bc:List (ℕ×ℕ):=[]
abbrev Fb:=[(kt,7),(ni,7),(27924103168,5),(lz,5),(il,4),(qj,4)]
abbrev Ai:=[(ju,9)]
abbrev Aj:=[(nf,6),(fd,6),(gq,6),(cx,6)]
abbrev Eu:=[(gk,9)]
abbrev Fk:=[(ii,5),(jt,5),(77843,5),(dz,5),(gz,5),(gq,6),(cx,7)]
abbrev Fw:=[(gy,8),(ii,5),(1235,5),(jt,5),(gz,5),(ny,5),(gq,6),(em,5)]
abbrev Ak:List (ℕ×ℕ):=[]
abbrev Al:=[(nc,6)]
abbrev Fx:=[(gy,8),(ii,5),(1235,5),(jt,5),(77843,5),(gz,5),(ny,5),(gq,6),(cx,6),(ld,7)]
abbrev Ep:=[(gy,8),(gq,6),(ld,7),(ii,5),(jt,5),(gz,5),(77843,5),(ny,5)]
abbrev Eq:=[(gy,8),(jd,8),(rr,6),(gq,6),(fd,6),(fv,6),(cx,6),(nc,6),(ld,7),(lf,5),(ri,5),(208050,5)]
abbrev Ao:=[(qr,8),(fu,8),(iz,8),(ro,8),(jd,8),(jb,8),(117469639,8),(654471207,8),(fl,6),(ow,6),(sy,6),(rr,6),(29127,6),(lg,6),(jy,6),(117469191,6)]
abbrev Aq:=[(fs,9),(lc,9),(fc,10),(dy,10),(ci,10),(o9,10),(iy,10),(nf,7),(gq,7),(gk,8),(fj,8),(fu,8),(qr,8),(ng,5),(620757029,5),(jc,5),(ka,5),(2405,5),(2275,5),(pc,5),(153957,6)]
abbrev Ar:=[(ja,7)]
abbrev As:=[(oz,9),(fx,7),(7188507,8),(fm,5),(153391104,5),(sc,6)]
abbrev At:List (ℕ×ℕ):=[]
abbrev Au:=[(ng,4)]
abbrev Av:=[(13634868,6),(5768598,5)]
abbrev Aw:=[(ix,9),(fk,8),(mu,8),(ld,7),(851971250,7)]
abbrev Ax:=[(pi,10),(rh,10)]
abbrev Ay:=[(45771,6),(108186,6),(104025,6)]
abbrev En:List (ℕ×ℕ):=[]
abbrev Az:=[(fd,6),(mg,5),(52613550129,4)]
abbrev Dm:List (ℕ×ℕ):=[]
abbrev Ba:=[(jl,6),(lf,5),(mf,4)]
abbrev Bb:List (ℕ×ℕ):=[]
abbrev Ez:=[(mu,8)]
abbrev Fo:=[(lc,9)]
abbrev Fy:=[(gr,7)]
abbrev Gc:=[(oh,6),(13578291,7),(gf,5),(sw,5)]
abbrev Gd:=[(sy,6),(oh,6),(gq,6),(mu,7),(13578291,7),(pc,4)]
abbrev Bd:=[(kc,9),(184595147,9),(jf,9),(28360312448,9),(452986587,9),(443131546,10),(28353603226,10),(kb,10),(29444124699,10),(11998638795,11),(qa,11),(ju,8),(112347,8),(ks,8),(pw,8),(jn,9),(ml,9),(167813130,5),(167813760,5),(nr,5),(419430425,5),(en,5),(qf,7),(qg,7),(26850100825,7)]
abbrev Be:=[(fs,9),(rc,9)]
abbrev Bf:=[(1006882560,9),(jf,9)]
abbrev Fc:=[(rc,9)]
abbrev Fp:=[(jf,9)]
abbrev Fq:=[(ex,7),(gy,8),(ny,5),(1625,5),(nr,5),(402654744,5),(mz,5),(kd,6),(cx,6),(gq,6),(gw,5)]
abbrev Bg:=[(dy,10),(el,10)]
abbrev Bh:=[(ed,9),(fw,7),(lj,5),(fe,5),(ig,5),(py,6),(408946176,4),(o0,6)]
abbrev Bi:=[(1023663936,10)]
abbrev Bj:=[(sc,6),(fd,6),(nj,4),(687865897,4),(gw,4)]
abbrev Bk:=[(gq,6)]
abbrev Gi:=[(dy,10),(iw,8),(je,6),(sd,6),(gm,6),(kd,6),(rd,7),(os,7),(la,7),(jf,9)]
abbrev Gj:=[(dy,10),(iw,8),(je,6),(sd,6),(gm,6),(kd,6),(rd,7),(os,7),(la,7)]
abbrev Bl:=[(137313,4)]
abbrev Bm:=[(104025,6),(170601,5)]
abbrev Bn:=[(re,8),(jq,5),(kq,6),(me,6)]
abbrev Bo:=[(27924211354,10),(gr,7),(45097331370,8),(62292471424,9),(gf,5),(dg,6)]
abbrev Bp:=[(gl,9),(ix,9),(gx,9),(oc,11),(fz,11)]
abbrev Bq:=[(kw,7),(qe,7),(qd,7),(91542,7),(27917289114,7),(27917393946,7)]
abbrev Br:=[(ju,9),(6555225,7),(6922266,7),(6293016,5),(qk,5),(106522,5),(1235,5),(77843,5),(jv,4)]
abbrev Bs:=[(kv,9),(95703,9),(16106189775,10),(mj,10),(ec,10),(qe,7),(qd,7),(jq,5),(28679,5),(58240,5),(11811160075,5)]
abbrev Bu:=[(dt,5),(gf,5)]
abbrev Fe:=[(eo,8)]
abbrev Fs:=[(gx,9)]
abbrev Ft:=[(rl,8),(rz,8),(iw,8),(nj,5),(170560,5),(lm,5),(jh,5),(dp,5),(kd,6),(ey,6),(cx,6)]
abbrev Ex:=[(lh,8)]
abbrev Fl:=[(fk,8)]
abbrev Fz:=[(ep,7)]
abbrev Ge:=[(cx,7),(ey,7)]
abbrev Ck:List (ℕ×ℕ):=[]
abbrev Gf:=[(dw,6),(ey,6),(ep,6),(cx,6),(lh,7),(fk,7),(nd,5),(13581504,6)]
abbrev Bt:=[(gl,9),(ix,9),(gx,9),(511305600,10),(fr,10),(oc,11),(251719695,8),(ms,9),(14913080,7)]
abbrev Bv:List (ℕ×ℕ):=[]
abbrev Bw:=[(lm,5)]
abbrev Bx:=[(pd,8),(ma,8),(og,9),(1864135,8),(1597824,5),(798915,6)]
abbrev By:=[(dg,7),(gr,7),(23628087296,5),(5857280,5),(13844480,5),(53700198400,5),(jt,5),(kh,5),(mo,6),(ko,6),(19332071442,4),(19327426578,4),(53687091250,4),(23622320150,4),(90134,4)]
abbrev Bz:=[(jj,10),(ek,10)]
abbrev Ca:=[(dg,7),(pk,5),(kh,5),(ga,6)]
abbrev Cb:=[(gc,9)]
abbrev Cc:=[(dl,9)]
abbrev Cf:=[(jb,9)]
abbrev Cg:=[(pj,10)]
abbrev Ch:=[(qt,8)]
abbrev Ci:=[(mt,9)]
abbrev Cj:=[(ek,10)]
abbrev Ec:=[(eo,6)]
abbrev Cl:=[(gc,8),(dl,8),(ek,9),(ob,5),(mi,5),(kh,5),(55848422656,7),(kq,6),(dg,6)]
abbrev Cm:=[(jp,9),(og,9)]
abbrev Cn:=[(ia,10),(ek,10)]
abbrev Co:=[(dg,7),(ek,9),(sw,5),(pk,5),(5857302,6),(gr,6),(ga,6)]
abbrev Cp:=[(og,9)]
abbrev Cq:=[(jp,9)]
abbrev Cr:=[(rx,8),(dw,6),(jr,6),(ex,6),(fk,7),(nh,4)]
abbrev Cs:=[(dl,8),(gc,8),(ia,9),(ek,9),(jj,9),(dg,6),(gr,6),(ko,6),(40802344998,6),(kq,6),(sx,6),(91542,6),(ga,6),(mo,6),(40802191782,6),(kw,6),(5768598,5)]
abbrev Ct:=[(qc,9),(iy,10),(pl,10),(ec,10),(el,10),(db,10),(dv,10),(ck,11)]
abbrev Cu:=[(mr,4)]
abbrev Cv:=[(22548579669,6)]
abbrev Cw:=[(872631552,8),(jb,9),(352408917,9),(jg,5),(jy,6),(87381,6),(153957,6)]
abbrev Cx:=[(mq,9),(kv,9),(ly,7),(jo,7),(7516192775,5),(jq,5),(6543114246,4),(6543114624,4),(lx,6),(23991418902,6)]
abbrev Cy:=[(ma,8),(eo,8),(lh,8),(lm,5),(dp,5),(ey,6)]
abbrev Da:=[(fx,8)]
abbrev Dc:List (ℕ×ℕ):=[]
abbrev Dd:=[(83886405,5)]
abbrev De:=[(ig,5)]
abbrev Df:List (ℕ×ℕ):=[]
abbrev Dg:=[(1597446,5),(4792338,4)]
abbrev Dh:=[(ni,8),(28998217728,9),(26850203200,9),(rv,9),(ew,5),(306783360,6),(sf,6),(ma,6),(27269632000,7),(o0,6),(18258138176,6),(dp,5)]
abbrev Di:=ac
abbrev Dj:=ac
abbrev Dk:=ac
abbrev Dl:List (ℕ×ℕ):=[]
abbrev Dn:=[(po,5),(mf,4)]
abbrev Do:=[(ed,9),(db,10),(kt,7),(rx,8),(rz,8),(29451093696,9),(sw,5),(ew,5),(4527168,5),(dp,5),(18258068544,5),(qj,5),(25776096768,5),(ig,5),(il,5),(25776193536,5),(fe,5),(o0,6),(fw,6),(fx,6),(qg,7),(qf,7),(11998638080,7)]
abbrev Dp:=[(pu,8),(gc,9),(pn,8),(mi,5),(37580963875,5),(kq,6),(pt,6)]
abbrev Dq:=[(ic,11)]
abbrev Et:=[(fs,9),(922972215,10),(iy,10),(o9,10),(qr,8),(2405,5),(lc,9)]
abbrev Fi:=[(rf,9),(ot,10),(iy,10),(ci,10),(qr,8),(mr,5),(95703,9)]
abbrev Fj:=[(rf,9),(fs,9),(iy,10),(ci,10),(o9,10),(qr,8),(mr,5),(jt,5),(em,5),(2405,5),(1365,5),(352321557,5),(fl,6),(jy,6),(216372,6)]
abbrev Dr:=ad
abbrev Ds:=[(ra,10)]
abbrev Dt:=[(db,10),(dv,10)]
abbrev Du:=[(gl,9),(gx,9)]
abbrev Gg:=[(db,10),(iw,8),(fh,9),(cr,9),(jr,6),(gm,6),(ex,6),(ep,6),(ey,6),(cx,6),(rb,7),(cx,7),(jh,5),(ey,7)]
abbrev Gh:=[(db,10),(iw,8),(fh,9),(cr,9),(jr,6),(gm,6),(ex,6),(ep,6),(ey,6),(cx,6),(rb,7)]
abbrev Dv:=[(pu,8)]
abbrev Dw:=[(pj,10)]
abbrev Dx:=[(eo,8)]
abbrev Dy:=[(pp,9)]
abbrev Eb:=[(dl,9)]
abbrev Ed:=[(dl,8),(lc,8),(mi,5),(kh,5),(gq,6),(37590141155,7),(gb,7),(oh,6),(pt,6),(sy,6)]
abbrev Ee:=[(ku,9),(mh,9)]
abbrev Ef:=[(ec,10),(fz,11)]
abbrev Eg:=ad
abbrev Eh:=[(pp,9),(ec,10)]
abbrev Ei:=[(fr,10),(fz,11)]
abbrev Ej:=[(dl,8)]
abbrev Ek:=[(qk,5),(lz,5)]
abbrev El:=[(pw,8),(qq,8),(la,8),(ju,8),(28998217755,9),(62277267130,9),(qs,9)]
abbrev Em:=[(da,11)]
abbrev Er:=[(lc,9)]
abbrev Fh:=[(ec,10)]
abbrev Fu:=[(fr,10)]
abbrev Fv:=[(ks,8),(dl,8),(ml,9),(ec,9),(jn,9),(fr,9),(ee,9),(45097159338,6),(jr,6),(sy,6),(gq,6),(44023417449,5),(27917395584,5),(44023585344,5),(6817434,5),(10750569,5),(10918464,5),(37581107235,5),(13045809,5),(54761045235,9)]
abbrev Eo:=[(iy,10),(oc,11),(dd,11),(64340627195,11),(ck,11),(cn,12),(23991420310,8),(gc,8),(ox,8),(iz,8),(ks,8),(mm,8),(rk,8),(iw,8),(dl,8),(fx,6),(369100182,6),(ly,6),(7516193223,6),(mo,6),(7456512,6),(fw,6),(ik,10),(db,10),(ms,9),(nm,9),(cr,9),(392000960,9),(16357847055,9),(fu,8),(fr,9),(ib,7),(32220243840,9)]
lemma b7:((((((((((N (O 0x2dd1d939021c82268a08451619825b) lg cx af af)&&(N (O 0x5885ca50b4c748654941a45c39d3593183db4423844053413003c35e05225a34df49e5613944164573533123d5) gf kx aj ak))&&(N (O 0x4d74d20450401cb1c665d6587d18cc89078d80e84f7a37de) ew gf aj aj))&&(N (O 0x2d37554561528d42dd1d91db35c0587da2c52411c33c41c084244b28734940a3c688889f8a13a239e3cd310) jg ew af aj))&&((((N (O 0x7a018800230e61a494) jh jg af af)&&(N (O 0x8dd2e37d91df39081c22268a08451679819e21a22085b261) jc jh af af))&&(N (O 0x74b74582268a20439009c5166476416c96c3088682606600) 872628224 jg af af))&&(N (O 0x36340b3c531d3971e224419c21684179981301b09549a) gx fj ah af)))&&((((N (O 0x3dc25855d0da85928c59110e88d48b0087871548d3801) io gx ae ah)&&(N (O 0x71141d8a328b58511764d4c161031c7a218a48401660c48068e5026cf543) dw fv ae af))&&(N (O js) fw dw ae ae))&&(N (O 0x59141d72388b28511748d31961f78718101311059c12258a00c49801e48650e51a52050850254f55b561549543) dg cx ae af)))&&((((N (O 0x70a11c88460601878035164b05d4d77c51e33cd6c70d955384125f84985b84368809a802) ni dg ae ae)&&(N (O 0x70a11c88460601878074b15d8c53cd6c70d955384125f0c985b68809a802) jr dg ae ae))&&(N (O 0x58a11c1168844860180127805cb15d1578c53cd5470d96d384125f6c985b0d584350809a094802) ex dg ae ae))&&(N (O 0x59171d8a340b2851174cd4c74c149061c7a230a18401618c00648050e50850254f549543) dt jh ae af)))&&(((((((N (O lr) lz dt ae ae)&&(N (O 0x8a328b10571141d59764d82120908368f39b51560c) mz jg ae af))&&(N (O 0x58840e28211a7148a05cb5c55dd4c74c14d970a58448648049854954355b) ll 158080 ae ap))&&(N (O 0x59c4985dd3cd2475596d30c185f51a) gw ll ae ae))&&((((N (O 0x3511cb65d4d70457e3) ju io ae ae)&&(N (O it) nq dw ae ae))&&(N (O 0x70840a40b10788658975a45c41d1598d85db1423443457c04c34203a246335f41e5214543163973534124153d0311) dz ns ae ak))&&(N (O it) en dz ae ae)))&&((((N (O js) lj dz ae ae)&&(N (O 0x8a37a181e11d15c05901b0980da28b18920608308059749551241130f38c) 2405 en ai ao))&&(N (O 0x19731231661301479520538038468180344644a7478c945d41831c31939a89b34c7cf7de7e2) ob 2405 ap ai))&&(N (O 0x64804e3421da4d47e074b15170a11060600c6c90cf) li ob al ap)))&&((((N (O 0x74169f6d360770d0a30d700b11185478888e48958f28c) em li ao al)&&(N (O 0x2d72d31557568d245429d29911b89841a1858c10038847803021cb8c97c63487a13e035130f) dp em ae ao))&&(N (O du) ig dp ae ae))&&(N (O 0x6da0c28605542483ce) ov fl V V))))&&(((((((N (O 0x49749679d7d985b8dc89881a1851c12432c428020228b18a8a37a2311310) qh ov V V)&&(N (O 0x51208c20638069e8180cf6e159310d28740171f89959741128b1058a371d110722) je qh V V))&&(N (O oo) ex je V V))&&(N (O kl) fx ex V V))&&((((N (O lq) cx ex V V)&&(N (O ff) ey cx V V))&&(N (O du) 4981952 dt ae ae))&&(N (O 0x3511cb65d4d70457e3) 5058560 dt ae ae)))&&((((N (O oq) lm dt ae ae)&&(bl.all (fun a=>ah.contains a)))&&(ae.all (fun a=>a==cj||bl.contains a)))&&([cj].all (fun r=>(cj::[]).contains r))))&&((((N (O 0x3cd2476d95530c185f) 14909440 ll ae ae)&&(N (O mx) sv dt ae ae))&&(N (O 0x82338b08521169d51740a81f20708138d6995133c9388306) 91520 jg ap af))&&(N (O 0x82338b08521169d51740a3473c9306) jg jg ap af))))&&(((((((N (O 0x61169d6a370b6456d718d21971f28728125331039c62230a1843d600c09821e0d220e81a0888540cf85b0c9) 117440967 fv ao af)&&(N (O 0x2192dd1da25b19829c8018c57c284378088451338d) lx 117440967 ak ao))&&(N (O 0x68a80b38708650981a75c8dd4591585db8028c48854018c05833a04627e335f41e4e13944564173133523553113cd) sx lx ap ak))&&(bt.all (fun a=>ap.contains a)))&&((((N (O 0x7a348b60519101d3177e24ca6441d005c35685f5476c124d0d93d37a130900348f61b1957a030860248e01a194) rv 224694 au bt)&&(au.all (fun a=>ae.contains a)))&&(N (O 0x11c0183511cb05d4d76457e30db09a) gr dw ae ae))&&(N (O iu) ii dp ae ae)))&&((((N (O 0x11c1160180123511cb05d6574c57e34d90530db0d509a094) jt dz ae ae)&&(N (O fq) kh dp ae ae))&&(N (O 0x29011c1162cc4461587525c08de5dd1571cd05905324f0db0d520e09a094) gz dp ae ae))&&(N (O 0x6dd7056516976e360b0dc0500960e200a3d93933df30755b08338f5156a1489814788498792) ru ix ai ae)))&&((((N (O iv) fs ru ai ai)&&(N (O lp) gl fs ah ai))&&(N (O 0x2901cc18d2ce24f21165875a4d25d40401427de8e0) lk gl ak ah))&&(N (O 0x31d36340b3853d779988780185319c2042566806d20d4) cx cx ah af))))=true:=by decide +kernel
lemma b2:((((((((((N (O 0x2901cc18d24e2cf21188a7c67878488c980b6586da75b8967d27938148558d78847807c18428c38057de8e08e1) jo cx ak ah)&&(N (O 0x3a042246335f31e3e13944164573533123d5) se jo ak ak))&&(N (O 0x8622dd25c1d929b19821a0c45563d0) en en ak ao))&&(N (O 0x28e1822da1d42607116056576e328740d3017194133df18a11000461c3160e248055e0cf543) pa ob ak ap))&&((((N (O 0x35941d39a3db31845c1058a33534573943d531241634740b3883c930644a) ko jl V V)&&(N (O 0x11189d42328b70559770d41911f28788159301079c32218a60449608e81a0a00cf85b0e1) fd ko V V))&&(N (O lr) ry fd V V))&&(N (O 0x5937194454013c334430038228746335f3e142231e3a040d) o2 ry V V)))&&((((N (O 0x31048a61c0161847a20060123d154b6dd0d72458633cd0c76d925354185f508094) kd fd V V)&&(bs.all (fun a=>ak.contains a)))&&(bs.all (fun a=>ae.contains a)))&&(ak.all (fun a=>a==cb||bs.contains a))))&&(((([cb].all (fun r=>(cb::[]).contains r))&&(N (O 0x58888a88b4077061094da7dc41d35935805b5028045853814c05034a07a27e331f35e4e15544d64973d3392310351) pi gn ae ak))&&(N (O 0x1e324b20519129d2570620ca08401009c21665f6c768160d0990d30a108980378f69b69562078838230e01a19461e00648c) ot pi ai ae))&&(N (O 0x5975524d65547056c064474160268328b2461ca24841d3d835c45931a39b8a385e7e2860) ra ot ao ai)))&&(((((((bg.all (fun a=>ae.contains a))&&(bg.all (fun a=>ao.contains a)))&&(ae.all (fun a=>a==bR||bg.contains a)))&&([bL,bR].all (fun r=>(bR::[bL]).contains r)))&&((((ae.all (fun a=>a==bL||au.contains a))&&([bL].all (fun r=>(bL::[]).contains r)))&&(d4 cp 11 14 bl))&&(bl.all (fun a=>ae.contains a))))&&((((N (O iq) gm dw ag ae)&&(N (O ff) ep dw ag ae))&&(N (O 0x6196dd6da7183013c544238340034441f3a33e046135e3223534573943d53124163073cb44838940634a40d3913ce40c) fm em ao ao))&&(N (O 0x42171e5a029f12331b49a19901d39521309724d0d12431802842021c11c52c7) pb fm ag ao)))&&((((N (O 0x31018a61c4960047a23d124b6dd5570c5863) fm dz ag ae)&&(N (O 0x31060a19c4960047a235164b1dd4d70457e33cd6c72595530c185f6c9688) 45760 dz ag ae))&&(N (O 0x5d344d2c71418df7595d444e2c81428e075a) 170560 45760 ag ag))&&(N (O 0x6064d534f6490437e11db68874b70a) kg pb ag ag))))&&(((((((N (O 0x31018a61c4960047a2) ka dz ag ae)&&(N (O 0xc51508f20938382169b59310d28740189f719151) fs gl ag ag))&&(N (O 0x1d60549730b1917a311c40a0db3c905a6424d43481ce7e0) lc fj ag af))&&(N (O 0x31761601319479540560070470128288338b68a68780935d65c7db3508cf7e2) jc gf ag aj))&&((((N (O km) jh dt ag ae)&&(N (O 0x14445c8e22ca7505d639a00331b7a118960f495359) lg je V V))&&(N (O km) pc ll ag ae))&&(N (O 0x19161d7a330b00549730d61979f18700149329018c20e24f) 79040 jh ag af)))&&((((be.all (fun a=>ag.contains a))&&(bp.all (fun a=>ag.contains a)))&&(bp.all (fun a=>ak.contains a)))&&(N (O 0x2d72921962131d42554454003043813423c374b70660a6876486c971869989e81f) ri my V V)))&&((((N (O 0x35105d6631cb7c54d77d905f11c12201801e09a0a00db0e1) 208050 ri V V)&&(N (O 0x8a328b10571141d59764d6cf68e60c) lf 208050 V V))&&(N (O 0x2578536d60d23d41dd7d985b7dc05835a1857817843028c78ca44889f42040d) po lf V V))&&(N (O 0x5635e259f4a14de5206dd6dc6d961b48b54a5c74c95865084c54845415835c05025974d64934953d13d03cd30f) 28360310784 po V V))))&&(((((((N (O 0x32102262019f4a339b09c21951d4150121160942931170d024d0d12431800442021c12852c7) 87381 28360310784 V V)&&(N (O 0x6806416026c370474520638c6126536946d571675769881e) 352408896 87381 V V))&&(ag.all (fun a=>a==4032||bp.contains a)))&&([4032,bR].all (fun r=>(4032::[bR]).contains r)))&&((((ag.all (fun a=>a==bR||be.contains a))&&([bR].all (fun r=>(bR::[]).contains r)))&&(N (O 0x1018a49c61678432278c78009120b51d6978053a380d20769951338109f38f20951b69508382108e802) jy dg ag ae))&&(N (O kk) ey cx af af)))&&((((N (O 0x1d6051913174a378b61c00479019632248a0591cd1d31df0db24f25526109a20e21422001848c79219e) gq ey ag af)&&(N (O ir) ci db ag ae))&&(N (O 0x31030a35c4563c43a248c4464d85d254051e5cb1dd2452234cd4c76c169f54f5490a150e508) ep dw ah ae))&&(N (O 0x30a35c4563c43a21d82d224021e3d124b05d1570c50a30536c169f0d5521094) ii dz ah ae)))&&((((N (O 0x3174523564133943d54453004043413823c330b44634a4073883c961d65c7a37e2) 12483 gf ah aj)&&(N (O 0x8a17de7e08df41b3583dc31a45939d3d545241635439331710f04c0d000e14d0912891c61c82c7) jt fm ah ao))&&(N (O 0x8a18de8e041b4583dc31a35939d5955d25d438c44e1031401422892c62c8) dz fm ah ao))&&(N (O 0x58850a5cb4c748654989a81c8dd7d979885b1025205a25e34df49e56140e) ga fl V V))))=true:=by decide +kernel
lemma b4:((((((((((N (O 0x2e32a219f78700130d6194937a118900330f61b4951a078800230e61a494) oh ga V V)&&(N (O 0x4173124563533943d510528b45d31841c35939a3db4118a3) gq oh V V))&&(N (O 0x30a45c3563c43a22d81d224021e3d124b15d0570c50a33cd2470d90d36c169f0d552109a094) pd eo ah ae))&&(aN.all (fun a=>ah.contains a)))&&((((bh.all (fun a=>ag.contains a))&&(N (O 0x1d025c1962c422204c2c60d801214009e7d120b85d0978c58233d90537c139f0d58436a1814) 28353601562 gl ai ag))&&(N (O 0x6406c16826037047454c654750848958a5cb54c48d50e4cf5905d17d28538147958968d76d86d97de85f) jf 28353601562 ao ai))&&(N (O 0x8a189e7e27e041b3d835c31a39945d2952521d61942132d71cf28c21024e18d2d11832002441c22812c5) oz jf ah ao)))&&((((N (O 0x7502cc14d5ce44f8d168a2060875085c980b69811959a75b89d5120138157970801437c58e1) gk oz af ah)&&(az.all (fun a=>af.contains a)))&&(N (O 0x1598da5db2d845c7c24c31c034452121e3a22523d630a) li em af ao))&&(N (O 0x35131d42338b3453d764d61971f6873016d371079c80a78485668c19881e20638025268e0880d46cf25b0c9) ka li ah af)))&&((((N (O 0x3d234638045e4186d540f64968376171b6532012df29971440e2887025e059a59741128b70572311d116722) kg 45760 ah ag)&&(N (O 0x34804a1cb6477c64c939a09c35d39981851b4421443853418c05c34203a236345f39e5a13143564574133923953ce45030d) mr ns al ak))&&(N (O 0x35940139f3d330744d41d1050a30d700b11111a7021206d460840e41b88312111578970f71858041e11210688c89c284416) gz mr ah al))&&(ah.all (fun a=>a==cc||az.contains a))))&&((((((([cg,cd,cc].all (fun r=>(cc::[cg,cd]).contains r))&&(ah.all (fun a=>a==cg||bh.contains a)))&&([cg,cd].all (fun r=>(cg::[cd]).contains r)))&&(ah.all (fun a=>a==cd||aN.contains a)))&&(((([cd].all (fun r=>(cd::[]).contains r))&&(N (O ej) ci ci ai ah))&&(N (O fb) ci dy ao ai))&&(N (O js) kt dg ae ae)))&&((((N (O 0x89088a89c88484c3c62585526c00de7d134b1dd4d76450630cd8473d95532416df24f6c90db84380e80881a802) 27924103168 dt ae ae)&&(N (O 0x49700530b44640a3473883c961d7a3) 4527168 gf aj aj))&&(au.all (fun a=>aj.contains a)))&&(N (O 0x403463073883c940a44b4d26587de) ni su au au)))&&((((N (O 0x447dc6624ca1d035604265a7e03484ce1d40457dd6631cb3514d704365b7e14c91cf3550407d865e3464cc1d2) il ie V V)&&(N (O 0xc425c6e254a8503d60c255a2603c86ce8540c53dd56384b2516d785b3e13c954f19819e48648c1d91df4c74cd) qj ie V V))&&(N (O 0x7502ca45c1565c48e244c2c67585d21408de6d124b3dd0d754586364d05368e094) 38168168675 ed af ae))&&(N (O 0x7a378b7c589185d81732230a3443dc39619f78778130d2592136216096036954a048848201e) mh 38168168675 ar af))))&&(((((((N (O 0x5e34e259f56149e5205dd59c4d955b49851a1ca4453444013c33003824d6) io mh aj ar)&&(N (O 0x4d765d0451cb7e3351) ju io aj aj))&&(N (O 0x2172921961d32542d52451802841c12c220328669d7186da39140c3ce82389e860) ci db ak aj))&&(N (O fq) nf fd V V))&&((((N (O iu) 1235 dt ae ae)&&(N (O 0x1160123511cb65d0574c57e30d5094) 77843 dt ae ae))&&(N (O 0x1160121570530d5094) ny dp ae ae))&&(N (O 0x60868a6cb74770664901a09c0dd15911805b7a07a286385f49449655755330e3103d13cd) gk lk ao ak)))&&((((N (O 0x15905d09a0db01811c8df5d32c744d) em em ai ao)&&(bk.all (fun a=>ae.contains a)))&&(bk.all (fun a=>ai.contains a)))&&(ae.all (fun a=>a==63||bk.contains a))))&&(((([63,cj,bR].all (fun r=>(63::[cj,bR]).contains r))&&([cj,bR].all (fun r=>(cj::[bR]).contains r)))&&(N (O ej) ci ci al ae))&&(N (O 0x29011c2cc4461585d27408de24d3c70d95536c185f20f38909b51568382120e09a) ci dy af ag))))&&(((((((N (O 0x2d01ca19c1d624422274c6466526c069e15104b6dd2570c50a30cd0c76d90533c139f24f0d552108e088094) rk gy V V)&&(N (O 0x51551669b69c08308420920a82182238f390) fu rk V V))&&(N (O 0x1177122934148957402c14428c36463487c931a79b80f) jd fu V V))&&(N (O 0x501ca65c3564c47e200c0121511574cd0530cf0d508e094) rr cx V V))&&((((N (O ej) fv fd V V)&&(V.all (fun a=>a==cb||ae.contains a)))&&([63,4032,cj,bR,cg,cd,cb,cc].all (fun r=>(cb::[63,4032,cj,bR,cg,cd,cc]).contains r)))&&(V.all (fun a=>a==cg||ag.contains a))))&&(((([63,4032,cj,bR,cg,cd,cc].all (fun r=>(cg::[63,4032,cj,bR,cd,cc]).contains r))&&(V.all (fun a=>a==cc||af.contains a)))&&([63,4032,cj,bR,cd,cc].all (fun r=>(cc::[63,4032,cj,bR,cd]).contains r)))&&(V.all (fun a=>a==cd||al.contains a))))&&(((([63,4032,cj,bR,cd].all (fun r=>(cd::[63,4032,cj,bR]).contains r))&&(V.all (fun a=>a==cj||ah.contains a)))&&([63,4032,cj,bR].all (fun r=>(cj::[63,4032,bR]).contains r)))&&(V.all (fun a=>a==4032||ak.contains a)))))=true:=by decide +kernel
lemma c1:(((((((((([63,4032,bR].all (fun r=>(4032::[63,bR]).contains r))&&(V.all (fun a=>a==bR||ao.contains a)))&&([63,bR].all (fun r=>(bR::[63]).contains r)))&&(V.all (fun a=>a==63||ai.contains a)))&&(((([63].all (fun r=>(63::[]).contains r))&&(N (O 0x31048a61c0161847a20060123d154b6dd0d72458634c70530c90d5508094) db ci V V))&&(N (O 0x8217e269b65c3953123563d441345708f00c0500ce10d1510830442091ca) o9 db V V))&&(N (O 0x4971852c02841c120224331d45841c35939a3db7a3) qr fu V V)))&&((((N (O 0x5134453004043813423c374b60670a6876486c981f) iz fu V V)&&(N (O lp) iw fu V V))&&(N (O 0x40a14275a8e04482ce5d43c90406587de3461cc4d2) ox iw V V))&&(N (O 0x65d6c569770b6516237dc84481688a6107a205b09584904f0214da8084ce4a035960731f786) dl ox V V)))&&((((N (O 0x8dd5cb7d94c739081c6a250a08421638c69881e20608051281a50885b549) ro dl V V)&&(N (O ip) jb gy V V))&&(N (O 0x60878a30b00748981c39d09951b7c43454c34235a13944164573533124553d1) 117469639 fu V V))&&(N (O fb) 654471207 fu V V)))&&(((((((N (O 0x2dd21c08451668a3908221db0434d564934f7e1198) ow ex V V)&&(N (O 0x18830e60201a4947a01cb35164505d4d77e318a31000461c4967a26006c3) sy ow V V))&&(N (O 0x3591c135f35331d18562379700b49139a2023a039449b00332161518978f79818049e31241c284422416) 29127 fl V V))&&(N (O 0x44840a38b3073463c975a6191420013a042246335f31e3e14544163973133523d5) jy fl V V))&&((((N (O 0x5e34454e21ca34405065c7d65613c352038249e300) dg ga V V)&&(N (O 0x61179d32318b48501764d7d94c169081c3a220a50409678c79880e81a6cf85b543) 117469191 dg V V))&&(N (O 0xc60659510f7094038a129b59340d28710189f71959410e7084028a029a15174b) nf gm ag ag))&&(N (O ir) gk kc ag ae)))&&((((N (O gj) ng dz ag ae)&&(N (O 0x4d048a5dc5445221cc2d824021e3511cb35d4d73c53a37cd20739951384181f38f20981b5158036a168e802) il ll aj ae))&&(N (O 0x49701319561679231401d0591db05c7d835a1850c12431c48403c27cb2898864087a389f8a14603113cd40f) 620757029 il ag aj))&&(N (O 0xc51508f20938382169b5d314d2c74418df759110) 2405 45760 ag ag)))&&((((N (O gj) 2275 dt ag ae)&&(N (O ip) 153957 fd V V))&&(d4 cs 11 14 bh))&&(N (O 0x3d16dd8630cb24555704731061c7a200a1844963ce6da8602480c25540c9) kc gk an af))))&&(((((((N (O 0xc884a54b6c73c605a7dc4dd3588045053805a341e452) 184595147 lk an ak)&&(N (O 0x5406c13c22432448454c66473486496ca7cb48c60d48e4cf55079151269361569681769871989d81e89f8a1) jf ru an ai))&&(N (O 0xc43dc86254a6d025639a50845d5cb3184863594c7) 28360312448 ed an ae))&&(N (O ln) 452986587 gk an af))&&((((N (O 0x24854a84b6c70c63c955a59c89d59911841b3c25048055413c03838605e25df85e4613944964573933d231540e3cd) 443131546 gn an ak)&&(N (O 0x24884a54b6c73c60c96da7dc4dd35805b0c28045053805608e25e34df45e5213d44564973533123953ce310) 28353603226 gn an ak))&&(N (O 0x31044f48a5864c75085c954b61c75b0041437a28e1) fx cx ah ah))&&(N (O 0x4d204c3461c07de6585d514f4492c38e175b1cd0475d42ce1484428e075a11010a) ja gm al ag)))&&((((N (O 0x35940145f3133873cd41d10512301708b0d131a58202049448854e3db70342161530971888011e11288640c2845a2) 7188507 rn ah al)&&(N (O 0x7a131b3d841c39a35945d495003189) fm fm ah ao))&&(N (O 0x6577536d57166126940451cb36345f3e142231e3a0) rj ew ao aj))&&(N (O kl) 153391104 rj ah ao)))&&((((N (O mx) sc fd V V)&&(N (O 0x3a151e6a209f22341b59811929d3150131970cd2511c5) kb kb an ah))&&(N (O 0xa181e6a252039f22305b39865c4da3591dd0155123963131970cf08c05000e0cd2511030802852892061ca) 29444124699 kb an ah))&&(N (O iq) rl fk ag ae))))&&(((((((N (O 0x8d22cc1465c075e45881520f0895036a139b69308d50780139f21939480868275715174b8c589629010a884722) pn rl af ag)&&(N (O 0x2a340b10559189d7172623ca0c455085c6d621f38708150d8196931a130900348f79b61562078800218e49a31419e30648c498) mu pn ae af))&&(N (O 0x15901d05a09b0d811c0010c50c20038df7a37a07a15d34974944952c718b18818944d31130e30f) ng em V V))&&(N (O 0x1d04ca35c7d66440622cc5c64588d274015e4d17cb1dd05734566304d6477d905324f54955b85584320e50851a814802) me ou al ae))&&((((N (O 0x64868e60275a6d47201cb6511851dd2572a304760d0011990d311f60a01030419c3d60220c66cc4802585523de6c90cf855) 216372 me ai al)&&(N (O 0x1442ca48c4cd50e54f5d059175c8e2) 13634868 216372 ai ai))&&(N (O 0x64804a4cb7c634909c51d81839b5858804035205a25e34df5de461497315311) 5768598 lf V V))&&(N (O 0x4521562d37548d54002817028833466487c945d31841c35931a79b38c80f81e) 851971250 14159286 ae ai)))&&((((N (O 0x80884a78b8878c67c909a0dc01d11915805b8027c48c58417808835205624a359f5de4e13943d6317413452355) qa ph an ae)&&(N (O 0x56149e4e25a051f5e365c65a5164d40cf00c05010e08d1510840421ca1c8) 11998638795 qa an an))&&(N (O lu) re fj al ag))&&(N (O 0x1597418df5d32c744d01a6027a049418830e61b0037a149518930f01811c) lc re af al)))&&((((N (O 0x6dd2450d754b3d186361c18401648a3107a25432552022141c11d3480192) ju lc an af)&&(N (O 0x68868e50281460b19148531d7970236c724d5413d98530df3ca6d084425c0d656230660c780792) 45771 me an al))&&(N (O 0x59240c10628089e7180c904759440e2881028a071a59741110b2858a371d) 108186 45771 an an))&&(N (O 0x6d054a25c3d60c486260c4864982513cb55d6d70c586354d6c73d92530c185f68e50851a) 104025 ou an ae))))=true:=by decide +kernel
lemma c0:((((((((((N (O 0x86324b0c53d16dd557) ks dl V V)&&(N (O 0x6dd0c555784b2513e388a8903c984f80880e61900149378718d31f30678c) pw lc an af))&&(N (O 0x2d72d21564537548d51852c02c430160278328b40770888941d45831c35935a7db31140c38d80f8a389e81f) nd my V V))&&(N (O 0x65074a6166c46a204c1466d80120c009e7d18cb69d0978458237c70533c139f38f80969b855803221088814) mg nd V V))&&((((N (O 0x60419c7a200a31049618201a7a060830e49400561d7a318b31149760319b7a100930f4951801986411d9) 52613550129 pv V V)&&(N (O 0x5d074a45c8d61442e24cc6463587d20401de8d18cb5dd8d77cd7c74d97d354f6c955b85550e68851a814) mu ib V V))&&(N (O 0x18800a48b30760678949a15c5dd4595d88db0025854015808833204224e335f45e3615d439331544e3113cd) 13578291 jk V V))&&(N (O du) 4792338 jv V V)))&&((((N (O oo) nh ie V V)&&(N (O 0x2d24561537548d51c03446427c330a60878945d31841c35941a89b39080f822) pc jv V V))&&(N (O 0x30a45c3563c43a22d81d224021e3511cb5dd4d75455233cd2475590530c109f0db6a151a094) gr dw ah ae))&&(N (O 0x46335f3e142231e3a0) sw ew aj aj)))&&((((V.all (fun a=>a==bL||aj.contains a))&&([cj,bL,cg,cb].all (fun r=>(bL::[cj,cg,cb]).contains r)))&&([cj,cg,cb].all (fun r=>(cj::[cg,cb]).contains r)))&&([cg,cb].all (fun r=>(cg::[cb]).contains r))))&&(((((((N (O 0x29088a89c1cc7c63584d204065e25184b3dd5570c56e37cd64784f6c920e80881a) ml ee V V)&&(N (O fo) jn ml V V))&&(N (O 0xd96c185f5532473cd6dd0c586355724b3d10da6c28605542483ce01811c) 167813130 li an al))&&(N (O 0x5526cc3c60c085e2584d564f3490437e11db68e68875174b71070a) 167813760 pb an ag))&&((((N (O 0x62131e3224a001f1a33d83dc55a0d925d39239609321740c10d2911001c5286) nr fm an ao)&&(N (O 0xc86ca24b8475463c901a61c55d79949831b1024843058815804034a05a242349f51e3a13145563d74133d245544e3103cd) 419430425 ns an ak))&&(N (O 0x5526cc2463c00de85884f6c359370d28740111f89959488e28870242011a59711128b88572341d) en 45760 an ag))&&(N (O 0x50848a54b4c75865c961c6dd5025845c54c14805437a28634965573103d1) qf jk V V)))&&((((N (O 0x8506ca25c0d63c456278c6060127807d164b1dd0573454e354d2476d93d38410df80e688094802) qg ib V V)&&(N (O 0x64804a4cb7c634909c51d81839b5858804034a3321455) 6030807 jk V V))&&(N (O 0x6171967930143156c53002448410c23c370b8872484098d96da45b8d178c8907cd84e7cf81f) 26850100825 6030807 V V))&&(d4 ij 12 14 bj)))&&((((bj.all (fun a=>an.contains a))&&(N (O 0x11c38c20609851268081e3511cb05d4d76457e30db) cs cs ap ag))&&(d4 cs 11 14 ay))&&(ay.all (fun a=>ap.contains a)))))&&(((((((N (O 0x44f2c975b5d51438e1) ix oz ah ah)&&(N (O 0x5540c22486da3ce860) rc fs ai ai))&&(N (O 0x7576536d571669261408020681e38c) 1006882560 io ao aj))&&(N (O 0x29011c2cc4461585d27408de20d38709951368181f38f20969b51508382120e09a) dy ci ak ah))&&((((N (O 0x29011c1162cc4461587525c08de5dd15724d3c70d96d354185f55b0d520e09a094) 1625 dz ae ae)&&(N (O 0x29011c11624c3c60d86d254085e3d124b55d0d76c586324d3c76d95530c185f0db0d520e09a094) nr dp ae ae))&&(N (O 0x7625df2e115e46059929b11841a5470c63c85c55844c15434c034249331430d) 402654744 en ae ao))&&(N (O ky) el el ak ae)))&&((((N (O 0x88a88434c7c66584d21c005e35104b65d4d77c51e3849843808802) fe dp ae ae)&&(N (O 0x59755329d2591db2dc19821a2c51c124328418020288b8477c98ca7868084113cd) py ov V V))&&(N (O 0x8630cb3c52516dd55710a40485f3c72410cd6d9553088382006300) 408946176 nh V V))&&(N (O 0x5e34e259f56149e52065c1ca5c55844c15434805024d6350) o0 py V V)))&&((((N (O 0x31030a3dc4563443a248c4465585d24c051e4d134b0dd1570450a34cd04725921f54f5490d56a150e508094) 1023663936 px ah ae)&&(N (O fb) dy ci V V))&&(N (O lq) gm kd V V))&&(N (O 0x40445c3a230a3503d644275a76060864e6d434535d46300b0510d764305b3617897cf35530031831e1cc1d27c14cd) nj ie V V))))&&(((((((N (O 0x15c0a200a0500d614275a76060864e6d48dd78b7d185700379b6211891cf1950407d865e30634c1d27d94cd) 687865897 ie V V)&&(N (O 0x6457116d76a360b3443d63a230a0d309f007521489788) gw nh V V))&&(N (O ky) rd la V V))&&(N (O ln) sd nc V V))&&((((V.all (fun a=>a==co||an.contains a))&&([63,4032,cj,bR,co].all (fun r=>(co::[63,4032,cj,bR]).contains r)))&&(N (O lu) oc dd V V))&&(N (O 0x2901ca25c1962c42221cc3463d81d244039e3514cb55d1d71c55234cd0470d909f24f0c90d56a120e088094) 27924211354 fc ah ag)))&&((((N (O 0x7502ca5dc4561448e260c4985d15dd64d4d96cf55b68e51a) 137313 jv V V)&&(N (O ej) qq la an an))&&(N (O 0x2192c119f29324d09d0231170d16207146ce321415892) 45097331370 qq ah an))&&(N (O 0x631cb3457d165d4d712240435f3410e13c30a038201e300) jq jg al af)))&&((((N (O 0x81a8148dd8d77d97d389c89679879285b855) kq ow V V)&&(N (O 0x3d938145f31340785d80579788b55a5027a049458830e543615709480106584) 62292471424 pe ah al))&&(N (O 0x4173124563533943d510528b71d8a3) gf gf ah aj))&&(az.all (fun a=>ah.contains a)))))=true:=by decide +kernel
lemma c4:((((((((((N (O 0x1d004c64e4cf7d110670858988b09851b81d1160120530940157970c084585e) kv gx al ah)&&(N (O 0x1d004a65c3564c47e204c4c66581d23407de4d134b65d0571c57e320f08969b39550382108e508) 95703 io al ae))&&(N (O 0x7d105d3631cb6454d789011c80c09839e20668051284f0db) kw cx al af))&&(N (O 0x7d985d0c56e355724b3d181a79889c) qe ja al al))&&((((N (O 0x7d91c11d385d2456e30d754b3d181a20221454325579818019289c284296) qd ja al al)&&(N (O 0x35105d6631cb7c54d77d905f11c12238c09869e20680051281a0a00db0e1) 91542 cx al af))&&(N (O 0x1d004c64e4cf7d110670858988b59c0d84d96da55b85d1160120530d401579708080581e860) 27917289114 cx al ah))&&(N (O 0x7d985d0c56e355724b3d189a10272059428840e71810089e59228640c89c) 27917393946 ja al al)))&&((((N (O 0x31000a61c4961847a214b0470c9088) 16106189775 mj al al)&&(N (O 0x29011c2cc4461585d27408de24d3c70d95536c185f20e09a) 6555225 dw ae ae))&&(N (O 0x11c0183511cb05d4d76457e33cd2470d95536c185f0db09a) 6922266 dw ae ae))&&(N (O 0x11c3cc2460d85526c085e3d124b6dd5570c58633cd2470d95536c185f09a) 6293016 dp ae ae)))&&((((N (O 0x29011c24c3c60d85526c085e3d124b6dd5570c586324d3c70d95536c185f20e09a) qk dp ae ae)&&(N (O 0x11c1160180123511cb05d6574c57e33cd2470d96d354185f09a094) 106522 dz ae ae))&&(N (O 0x1d004a65c7d63444e204c3466584d21c07de2d114b8d77d324f0c985520e088814) ec fr al ae))&&(N (O 0x501ca65c3564c47e200c01209120b69d3975058234cd05350f20969b095383821) 28679 dt al ae)))&&(((((((N (O 0x1d064a35c4d60447e264c3461d84d20407de21168b39d51708582324d6c73d95530c185f24f6c968e688) 58240 dz al ae)&&(N (O 0x5034a1dc7d66444e200c0060187920d13cb25d8576c556364d0476cf0c908e08809a814) 11811160075 dt al ae))&&(d4 kr 11 14 aN))&&(aN.all (fun a=>al.contains a)))&&((((N (O 0x2d21564537548d52804017028833076087898dd79889c3d96da85b3ce7cf860) rz fu V V)&&(N (O 0x31018a49c6160047a25dd3cd2475596d30c185f51a) nj ll ag ae))&&(N (O 0x49030a61c1960047a25cc4467582d21408de4cd4c754f54950e508) lm dt ag ae))&&(N (O ff) dp dp ag ae)))&&((((N (O kk) dt jh af af)&&(aq.all (fun a=>af.contains a)))&&(aq.all (fun a=>aj.contains a)))&&(N (O oq) eo eo aw aq)))&&((((bh.all (fun a=>ah.contains a))&&(ag.all (fun a=>a==cj||bh.contains a)))&&([cj,bL].all (fun r=>(cj::[bL]).contains r)))&&(ag.all (fun a=>a==bL||aw.contains a)))))&&(((((((N (O 0x1d02ca21c1962c426204c1460980122c00de7d18cb81d0d724586364d8076990932016df68f6c939b2158036a108e80851a) ic dv ai ag)&&(N (O 0x11905d0da15b09801c4013453c244338030459f4e35605e151e4a249359759449528728b24828928638d31140f) 511305600 ic ah ai))&&(N (O im) fr cr ah ae))&&(N (O 0x5c52d761c48419600a3107a25432555022144c11d3180192) 251719695 ox V V))&&((((N (O ff) lh fk ag ae)&&(N (O 0x4d01ca35c0566447e25cc2c64581527408de0511cb4dd6573457e354f55b0d550e51a094) dw fd V V))&&(N (O 0x2d72e361c0043101964a278a1d31df61b00330f7951a148961a00230e4947a018819219e) ep dw V V))&&(N (O gi) lh ib V V)))&&((((N (O 0x4d004a35c7d66441e25cc1464588d27402de7d164b4dd1d734506304d4c74d97c154f0c955b85584350e08851a814802) fk ib V V)&&(N (O 0x45c75b1585dd2da8d944f10c59128e88d10a14900648b0087878968d50524d77947d38847c37c08c58c28418de7e0) 13581504 rg V V))&&([cj,cg,cb,cc].all (fun r=>(cc::[cj,cg,cb]).contains r)))&&([cg,cb].all (fun r=>(cb::[cg]).contains r))))&&(((([cg].all (fun r=>(cg::[]).contains r))&&(N (O lv) ek cr V V))&&(N (O 0x82338b08521169d51740a79f30700118d6194937a118900330f61b495306) ms ek V V))&&(N (O ej) qq la V V))))&&(((((((N (O 0x3d135d32340b3c539724d1d919f2874012136d029c62224469654c21849e68638051284e5205420cf) 14913080 qq V V)&&(d4 cp 11 14 bs))&&(d4 cs 11 14 bp))&&(d4 ij 12 14 (B 3581)))&&(((((B 3581).all (fun a=>an.contains a))&&(d4 cs 11 14 bt))&&(N (O 0x31000a61c1964847a248601235104b65d1d74c57e34c70530c90d5088094) pd eo aF aq))&&(N (O 0x31048a61c1960047a23514cb65d1d70457e3549508) ma eo aF aq)))&&((((N (O 0x501ca35c7d66444e200c01879215115d8d764d05908f20939b81568352168e09a) jp ed al ae)&&(N (O 0x35f4633a03e131e422) og jp al al))&&(N (O 0x11070a00c60615174b08d68721951338181f0cf6c9) 1864135 sp aF bu))&&(N (O 0x2d71d325521629219469c69808408018a20646335f3e13a241e32031038c) 1597824 ew ak aj)))&&((((N (O 0x2901ca2dc1962442221cc3464581d23c039e3514cb5dd1d754552324d0475593d30c109f5490db6a120e08851a094) 798915 qu ak ae)&&(aF.all (fun a=>al.contains a)))&&(aF.all (fun a=>ak.contains a)))&&(N (O lv) 903306560 nm bd aF))))=true:=by decide +kernel
lemma c3:((((((((((d4 903306560 10 14 bd)&&(d4 nm 10 14 aF))&&(N (O 0x7d185d88b7858173d940730139325c1842160d809255a) ku fj ar af))&&(N (O 0x2e32a221f1e125e1a015d11c09905b0d801a18720900108351351551238d38f38c) qc ku ak ar))&&((((N (O 0x4975541852c02841c124220331d45841c3593da39b7a3860) pl ic ak ai)&&(N (O 0x5000c10d08e0cf1511ca65c7d67928938148558d7) ec fr ai ah))&&(N (O 0x7181c12c520224328018489e59240c) ec ec ak ai))&&(N (O 0xd71120160531540952452801841c12c22032866dd7186da3d140c3ce86389e860) db ci ak ai)))&&((((N (O fo) dv pl ak ak)&&(N (O 0x59c59b41889d29a1194d010f34c7d11ce04d50a5091c680b0875561128570d30407858627de) 23628087296 rj ae ao))&&(N (O 0x38c20669851208081e3511cb65d4d70457e338d20769951308181f38f20969b515083821) 5857280 dt ae ae))&&(N (O 0x38c20669851208081e38d20769951308181f38f20969b515083821) 13844480 dt ae ae)))&&((((N (O 0x2a388b10559141d71771059c25f8470c154d3d96d322180908350f39b69522019e48c498) 53700198400 jg ae af)&&(N (O 0x82320b08539169d51782120908338f69b515) mo ga V V))&&(N (O 0x5d6457d14d73631cb11c8900db84f09a80e01878c) 19332071442 nh V V))&&(N (O 0x1d004a65c3567c44e204c7c66581d24c035e7d14cb65d0573451e34cd4c77d37c124f0c90d584320e088094802) 19327426578 jv V V)))&&(((((((N (O 0x1004a0dc1161440a278c7c68580928c081e81134b3dd8d78053a37cd2590537c121f84f0d58436a108e814) 53687091250 jv V V)&&(N (O 0x14415c0e204a0100968c20da8607c878e8547456e364b6110d764305b2611c918f7d560019e3463526414c7) 23622320150 ie V V))&&(N (O 0x1004a15c1160840e23464580123803de3511cb1dd0572052636472136816df38f20969b0955030a1688802) 90134 jv V V))&&(N (O 0x2d769c08439021682250a1d3255192) jj ia ap ae))&&((((N (O 0x39050a09c21668482238c20669851208081e3514cb05d1d76457e338f50909b215683821) ek cr ap ae)&&(N (O 0x4d048a55c5045e21cc2582002de7d185d8053d9381683) dg dg aj ae))&&(N (O 0x4d765d0457cb8c784988a78680836345f3e142231e3a0351) pk ew aj aj))&&(N (O 0x3171966130147954453002c47414428c340b70740888935d35a7db39180f823) kh 2405 af ai)))&&((((N (O 0x79200c7868550cf84981308d50738121f69989410e5884022a071a8d71518cb110) gc dl ax aq)&&(N (O 0x44830e34231a4143e074b61164531d7176e330718d30161929325f70a49070449c56260600c0de6c90cf6c3) jb iz bn be))&&(N (O 0x49030a79c1960046224cc3467d81d204065e3511cb7dd4d704566354d3c78592530c16df50f38981b2150836a1) pj rp bi bn))&&(N (O 0x38c69881e206080512) qt eo aq aq)))&&((((N (O 0x39050a69c2160848224865cb4c7549) mt mt bd aq)&&(N (O 0x6dd6c571165762368b3dc3c435632238a55954149f5070db02108901a60230e4947a078819e) ek fr ah ae))&&(N (O 0x7d98dd81a85b79889c) gc ro V V))&&(N (O 0x4482ce14275a5d48e034740a3063c9) ob ob af ap))))&&(((((((N (O 0x1598dd8da5db2d845c7c57c24c31c034482352121e3a25172523d620b30a391) mi em af ao)&&(N (O 0x2d05ca75c4561448e25cc4467582d21408de1cd4c724f54920e508) gb gb af ae))&&(N (O 0x21119d2e328b2451d738d31921f4073c139381079c2a284421650c49881e20654039268e2206c26cf55b261) 57996217728 gb ak af))&&(N (O 0x4485ca8cb8c774614935a4dc7dd8d98d805b3024847857c18c08c33a05223a345f35e3214144174134124153ce311) 55848422656 57996217728 af ak))&&((((af.all (fun a=>a==cj||az.contains a))&&([63,4032,cj,bL,bz,cl].all (fun r=>(cj::[63,4032,bL,bz,cl]).contains r)))&&(af.all (fun a=>a==4032||bd.contains a)))&&([63,4032,bL,bz,cl].all (fun r=>(4032::[63,bL,bz,cl]).contains r))))&&((((af.all (fun a=>a==63||bi.contains a))&&([63,bL,bz,cl].all (fun r=>(63::[bL,bz,cl]).contains r)))&&(af.all (fun a=>a==bL||aq.contains a)))&&([bL,bz,cl].all (fun r=>(bL::[bz,cl]).contains r))))&&((((af.all (fun a=>a==bz||ax.contains a))&&([bz,cl].all (fun r=>(bz::[cl]).contains r)))&&(N (O 0x58840e10271a2948a05cb4c7486549) ek ek ae ap))&&(N (O 0x69d0858115173a320b8907cd69b08338f51582120980e78c) 5857302 ga V V))))&&(((((((N (O 0x5d6453514d77e31cb11c0db09a018) gr dw V V)&&(N (O 0x46342235f3a13de32045d41c35931b3983da209206083080515512) og ku ah ar))&&(N (O 0x11c0db09805d01a15989084f80c7d178e8cd2061cb5124d7) jp gx ar ah))&&(N (O 0x8a159b49855c51a4d95dd2951922562141d32d728f18c25020e1cd2d1103) mm ks V V))&&((((N (O fo) rx mm V V)&&(N (O 0x59c55b4985dd51a4d9) jr ex V V))&&(N (O 0x501ca35c7d66444e200c0187926511cb05d4d73457e37d308f20939b81568352168e09a) jj fh V V))&&(N (O 0x58840e10229a7148a05cb5dd4c74d970a59c48649854955b) ia jj V V)))&&((((N (O 0x39069c82220a08451638c69881e206080512) 40802344998 ko V V)&&(N (O lw) sx 153957 V V))&&(N (O 0x2ca39a45c41d3593183db1443a042246335f31e3e13944564173533123d5) 91542 fl V V))&&(N (O 0x7d98dd81a85b79889c) 40802191782 fl V V)))&&((((N (O 0x2ca81a8dc89d7d979885b1445d6450) kw fl V V)&&(V.all (fun a=>a==bz||ar.contains a)))&&([cj,bL,bz,cd,cl,cb,cc].all (fun r=>(bz::[cj,bL,cd,cl,cb,cc]).contains r)))&&([cj,bL,cd,cl,cb,cc].all (fun r=>(cj::[bL,cd,cl,cb,cc]).contains r)))))=true:=by decide +kernel
lemma c5:(((((((((([bL,cd,cl,cb,cc].all (fun r=>(bL::[cd,cl,cb,cc]).contains r))&&([cd,cl,cb,cc].all (fun r=>(cb::[cd,cl,cc]).contains r)))&&([cd,cl,cc].all (fun r=>(cd::[cl,cc]).contains r)))&&([cl,cc].all (fun r=>(cc::[cl]).contains r)))&&((((V.all (fun a=>a==cl||ap.contains a))&&([cl].all (fun r=>(cl::[]).contains r)))&&(d4 cp 11 14 au))&&(N (O 0x9d50539768b21182351c38421608a6908220db5433d53c939a2023943880594c1353347018480312306) 872631552 qt ay aq)))&&((((N (O 0x21181d6a350b08539718d79961f48700131351069c82238a08421648c48681a24f85b549) jb dl ay aq)&&(N (O fp) mr em V V))&&(N (O 0x2d044a75c8d61445e21cc3466587d20404de21138b69d81708552324f85520e814) 22548579669 qv bc aq))&&(N (O 0x1030a19c7966044a20cc3c62588526c055e2516cb0dd8573c55633cd2476d95530c185f08f38921b81568352168e088) 187478720 mq bf bc)))&&((((N (O 0x7a189e7e001b1180dc05a09915d3154123d635439345718f28c2501ce20d2d12431802841c22012c52892861c8) 352408917 187478720 ay bf)&&(N (O 0x69d08539750b21182369c08421638a5108223d53c961900131348718d79f192306) 87381 qv ay aq))&&(N (O 0x29d70511740b5918a319c60401630a4907a249b30319500960f7a11da6420543484ce7e03591c1353347018480312306) db dy bf ay))&&(N (O 0x2901cc3466584d20407de2d124f20e) db db aw bf)))&&(((((((d4 db 10 14 aw)&&(N (O 0x8a382171d69b28b20910508359751541138f) kv mh ar ar))&&(N (O 0x69d38509181752320b65c3440507d64e21ca69908138d51381f20769b08338f515821209382814300792) ly ey ap af))&&(N (O 0x80a08b6875063897dc05d4d835b8c45c044359e421315) jo jo ap ak))&&((((N (O 0x8880a08b68750638905a7dc05d4d835b1028848057c15804035a07a25234df49e32159449745540e310311) 7516192775 kx ap ak)&&(N (O 0x80a68b08750638909a7dc65d0594d835b8c40455c04437e359e4214d7315351) jq kx ap ak))&&(N (O 0x7521562d34548d544568008420138280364620a3487c969c31a79b39088f822) 637534246 jv V V))&&(N (O 0x9969d81a51b21839c0857c24c31c03448235e12de4625172523d620b30a391) 6543114246 637534246 V V)))&&((((N (O 0x4465c3621ca4d07d63a050e04565d4e31cb7d135704365b7e11c934f4d504065835e1c64cc7d24df4cd) 6543114624 ie V V)&&(N (O 0x69d7181c12052c224328018482389e1d32d721425519229620b28639140c) lx jl V V))&&(N (O fp) ja jl V V))&&(N (O 0x7d94df1d334789d1055a329740b71181a52021438859b1032a141570988f29810041e71288658c41c42241640a) 23991418902 ja V V)))&&((((bc.all (fun a=>ar.contains a))&&(bc.all (fun a=>ap.contains a)))&&(N (O 0x4458d765c3440507d64e21ca69b38308f815521209300792) db ik br bc))&&(d4 db 10 14 br))))&&(((((((N (O du) ma eo aw aq)&&(aw.all (fun a=>ag.contains a)))&&(N (O 0x11c38c20609851268081e3511cb05d4d76457e338f20969b51508382109a) ek cr bv aw))&&(d4 ek 10 14 bv))&&((((N (O lw) ms ek aq bv)&&(d4 ms 10 14 aq))&&(d4 db 10 14 bf))&&(N (O 0x1036066476887096ca74b48c4cd50e58f5505d18a1) fx su bj au)))&&((((N (O 0xc00810c210324620724828954c50d48e58f4d05d18528137948957d68d77d885989a81b79c8dd81e89f8a08a1) 28998217728 oy au bj)&&(N (O 0x3407c24c31c46453867c780850980a68b40c7cd88e58f8107118127d37948158966178987d985a81b79c81d8e08a1) 26850203200 oy au bj))&&(N (O 0x4c04815825035445c56466077086896ca74b60c64d6ce70f6907515545956587de8a08a1) 306783360 83906885 aj ai))&&(N (O 0x28040110270358488530728860948a78b40e64f4d07d159469581771a85d8a0) ma pd ae ai)))&&((((N (O 0x571520960131140d51c52c020418128224320a65d65869c35134c3907e37de822) 1597446 gf ai aj)&&(N (O 0x8804015821037042857c63474c840964a34b84c3cd54e70f6d06d17928537948956167d781889979a81b79c85d8de81f8a1) 27269632000 6123543 ae ai))&&(N (O 0x5d048a4dc5445222cc1d824021e35d3c53a338d2077d951384181f38f20981b5158036a1802) 18258138176 qu aj ae))&&(N (O 0x56149e4e252059f5e365c0cf00c05008e10d1511ca) ed ku aj ar))))&&(((((((N (O 0x5576dd0c524b8633d1) kt dg aj aj)&&(N (O 0x75b6582902cf1cc25120e18d88a8c97c684b8087875d54d28848c37c0845802781) 29451093696 cr V V))&&(N (O 0x4905ca59c4d65445224464983523c039e5dd1d72452234d96c169f55b0a151a) dp dz aj ae))&&(N (O 0x49349561961b0010038cb7877c988a84680885f7a130d30f) 18258068544 ew aj aj))&&((((N (O ol) qj il aj aj)&&(N (O ol) 25776096768 ew aj aj))&&(N (O 0x56149e4e252059f5e365c3d53123563944134573500441ca) ig fe aj ar))&&(N (O 0x5536d90c18cb8477c988a7868084633df36142231e3a03cd) 25776193536 ew aj aj)))&&((((N (O 0x56149e4e252059f5e365c3500441ca) fe fe aj ar)&&(N (O 0x4d01ca35c0566447e254c2463d80d26c085e0511cb4dd6573457e30cd2475596d33c185f54f55b0d550e51a094) fw fd V V))&&(N (O 0x5d14dd56348b58551750d5193df3074013935503dc86278a84481638c5186de5063c069268e2605086c224f55b0e1) 11998638080 pf aj af))&&(aj.all (fun a=>a==cg||aw.contains a))))&&(((([cg,cd,co,cb].all (fun r=>(cg::[cd,co,cb]).contains r))&&(aj.all (fun a=>a==cd||bf.contains a)))&&([cd,co,cb].all (fun r=>(cd::[co,cb]).contains r)))&&(aj.all (fun a=>a==co||br.contains a)))))=true:=by decide +kernel
lemma c2:(((((((((([co,cb].all (fun r=>(co::[cb]).contains r))&&(aj.all (fun a=>a==cb||au.contains a)))&&(d4 cw 11 14 aj))&&(N (O ef) jm cw ar aj))&&((((d4 jm 11 14 (B 3039))&&((B 3039).all (fun a=>ar.contains a)))&&(d4 jm 11 14 (B 3999)))&&((B 3999).all (fun a=>ar.contains a))))&&((((d4 jm 11 14 (B 3551))&&((B 3551).all (fun a=>ar.contains a)))&&(d4 ik 10 14 bc))&&(N (O 0x4458d765c3440507d64e21ca3c385561a30200e7944a0188) pu qt ax aq)))&&((((N (O 0x2e34451a278a30401061c49679f18700130d6194932613c31a078830200e61a494) 37580963875 jg af af)&&(N (O 0x14b5c50474c131061c7a200a4841964864800885020c9543) pt dg V V))&&(ax.all (fun a=>af.contains a)))&&(d4 pm 11 14 ax)))&&(((((((d4 jm 11 14 (B 3935))&&((B 3935).all (fun a=>ar.contains a)))&&(d4 jm 11 14 ar))&&(N (O 0x8800a0cb04710614961c6dd7a28634965573103d1) rf lk ai ak))&&((((N (O 0x5174d208504038b34640a3074483c969d6588237de) 922972215 ot ai ai)&&(N (O 0x59710528b71d4118a3) 1365 2405 ai ai))&&(N (O 0x401421443463074483c938a40b40e4504d25d45d665875a75c7de8e08e2) mr 1365 ai ai))&&(N (O iv) jt 1365 ai ai)))&&((((N (O 0x51751608508468b60674a6477086c971d69c391390823822) 352321557 2405 ai ai)&&(bo.all (fun a=>ai.contains a)))&&(bo.all (fun a=>ag.contains a)))&&(bq.all (fun a=>ai.contains a))))&&((((bq.all (fun a=>al.contains a))&&(ai.all (fun a=>a==cd||bq.contains a)))&&([cg,cd].all (fun r=>(cd::[cg]).contains r)))&&(ai.all (fun a=>a==cg||bo.contains a)))))&&(((((((d4 cs 11 14 bk)&&(d4 cs 11 14 bo))&&(d4 ij 12 14 (B 3582)))&&((B 3582).all (fun a=>an.contains a)))&&((((d4 cs 11 14 bn)&&(bn.all (fun a=>ap.contains a)))&&(d4 cs 11 14 bi))&&(bi.all (fun a=>ai.contains a))))&&((((d4 kr 11 14 bq)&&(d4 cs 11 14 ai))&&(d4 cp 11 14 bg))&&(d4 cs 11 14 be)))&&((((d4 ij 12 14 (B 3567))&&((B 3567).all (fun a=>an.contains a)))&&(d4 cs 11 14 bu))&&(bu.all (fun a=>ap.contains a)))))&&(((((((N (O 0x7e31cb64535105d4d77046c37a018860230e01a494) cs cs ao ai)&&(d4 cs 11 14 (B 2031)))&&((B 2031).all (fun a=>ao.contains a)))&&(d4 cs 11 14 (B 3951)))&&(((((B 3951).all (fun a=>ao.contains a))&&(d4 cs 11 14 ao))&&(d4 cp 11 14 ae))&&(d4 cs 11 14 ag)))&&((((d4 ij 12 14 an)&&(d4 cs 11 14 ap))&&(N (O 0x80888a8cb7877c684961900149330d) 53435436145 jk V V))&&(N (O 0x70461c7626ca69065660201a1600c860e05464549d5e354b0514d748379b4e14c964f7d57801987de4c648c1d27c11d94cd) rb 53435436145 V V)))&&(((([4032,cj,bL,bR,cc].all (fun r=>(cc::[4032,cj,bL,bR]).contains r))&&([4032,cj,bL,bR].all (fun r=>(cj::[4032,bL,bR]).contains r)))&&([4032,bL,bR].all (fun r=>(4032::[bL,bR]).contains r)))&&(N (O 0x1882ca18b31a45c39d3594183db4023843053414403c37a08e27a34543164173533923d5) pp qc ak ak))))=true:=by decide +kernel
lemma d3:((((((((bd.all (fun a=>ak.contains a))&&(N (O 0x1d72921962d32142557c58807848c18028438dd79889c7d981a85b35140c7e389e) dl jd az aN))&&((N (O 0x2d08ca45c1567445e21cc7c63580526404de7d14cb1dd65734506304d6474d97c124f84985b0d584320e80881a094802) 37590141155 gb af ae)&&(([63,4032,cj,bL,bz].all (fun r=>(cj::[63,4032,bL,bz]).contains r))&&([63,4032,bL,bz].all (fun r=>(4032::[63,bL,bz]).contains r)))))&&(([63,bL,bz].all (fun r=>(bL::[63,bz]).contains r))&&(([63,bz].all (fun r=>(63::[bz]).contains r))&&([bz].all (fun r=>(bz::[]).contains r)))))&&((N (O 0x44840a38b3073463c975a6191420018e079f5d4493) cs cs af ap)&&((d4 cs 11 14 af)&&(d4 kr 11 14 al))))&&(((((N (O ef) 64340627195 cp V V)&&(N (O ef) fz fz ai ah))&&((N (O js) 28998217755 pg an af)&&((N (O 0x4537551562d28d43d90dc25885a40128088244b3473c940a3467c846331f3e142235e36038d) qk em an ao)&&(N (O 0x5503ca6dc2560c48624cc3466581d20407de25154b6dd3d70c58631cd4c750e508) lz dt an ae))))&&((N (O ef) 62277267130 qs an an)&&((N (O im) fr cr V V)&&(N (O 0x3004013823c33444452877928938148557d68d77987d981a85b89c8dd89f) ec fr V V))))&&((N (O 0x8dd7d985b89c79881a) 45097159338 ov V V)&&((N (O 0x1d92dd21a29b19825c1038a11d32d721425519229628940f) 44023417449 mg V V)&&(N (O 0x1dd05a4db7d835c4c12450c25438403c435f2a33e05a189e4221d32d72542d529245620b3c638a3d13ce40c) 27917395584 mg V V)))))&&(((((N (O 0x8d77928967d38548154453004043413c23832488dd79889c7d981a85b860) 44023585344 my V V)&&(N (O 0x2d37551568d24542590dc8583da2818804027c6348320) 6817434 lf V V))&&((N (O 0x5540c22486da3ce860) 10750569 my V V)&&((N (O 0x5544453004043413c238324845d31841c35939a3db3ce860) 10918464 my V V)&&(N (O gi) 37581107235 nd V V))))&&((N (O fq) 13045809 nd V V)&&((N (O 0x8e189e8e075b71875a2d52921962541d321744f40c44e2031802842c21c1245286) 54761045235 jn V V)&&([63,4032,cj,bL,bz,cg,cd,co,cb,cc].all (fun r=>(cb::[63,4032,cj,bL,bz,cg,cd,co,cc]).contains r)))))&&(([63,4032,cj,bL,bz,cg,cd,co,cc].all (fun r=>(cd::[63,4032,cj,bL,bz,cg,co,cc]).contains r))&&(([63,4032,cj,bL,bz,cg,co,cc].all (fun r=>(cg::[63,4032,cj,bL,bz,co,cc]).contains r))&&([63,4032,cj,bL,bz,co,cc].all (fun r=>(cc::[63,4032,cj,bL,bz,co]).contains r))))))&&((((([63,4032,cj,bL,bz,co].all (fun r=>(co::[63,4032,cj,bL,bz]).contains r))&&(N (O 0x82181e69b69820920608308051551238f38c) 23991420310 mm V V))&&((N (O 0x69b08351520938f821) 369100182 ry V V)&&((N (O 0x7c888a78b8078c684905a11c01d0991580db4d449734e311) ly fl V V)&&(N (O 0x51538f20908382169b) 7516193223 qh V V))))&&((N (O 0x59c5a251a5205dd5e355b56149849e4d94df) 7456512 je V V)&&((N (O 0x21169d3a380b08551718d61931f7870014932902a278c19e80e22024f261) ik ci V V)&&(N (O 0x52149e4e256059f5e355b49859c51a4d95dd3953123563d441345708f00c0500ce10d1510830442091ca) nm jn V V))))&&((N (O 0x5124cc58650055e5d869564f7095c36e175b39340738165f4590941085e015a88b763116722) 392000960 fr V V)&&((N (O 0x8175120963932146958c58008c44412c274378b20680a30760985d69885c3d97d138c7d08a3) 16357847055 fh V V)&&(N (O 0x81e69851238c080206) 32220243840 jn V V)))))=true:=by decide +kernel
lemma j3:(((((((a1 cx 285343808 536943616 et 0 0 6 Mi)&&(a1 kx 268435712 21541946368 255 0 0 4 Mj))&&(a1 fj sl rq ct dj 0x8e38e3861 8 Mk))&&(a1 fv 50470944 rt et 0 0 6 Kz))&&((((a1 fk 306323456 545852544 ct 32 32 7 La)&&(a1 158080 139520 18560 511 0 0 4 Lb))&&(a1 fh si rm ch cu 0x9249218a28a2 9 Lc))&&(a1 ns 268435732 67109888 255 0 0 4 Ld)))&&((((a1 en 285213248 134218752 255 0 0 4 Le)&&(a1 db sg so cf dc 0x249249228a0 9 Lf))&&(a1 fl 33554724 603981954 et 0 0 5 Lg))&&(a1 dv kf jx ch cu 0x8e38e49228a0 9 Lh)))&&((((a1 eo ql 8723456 gv 2080 2080 5 Li)&&(a1 cr es er ch 32 32 9 Ev))&&(a1 cr es er ch dm 0x8e38e4924924924862 9 Ew))&&(a1 224694 139572 85122 dq gh 0x218e38e3 8 Db)))=true:=by decide +kernel
lemma j4:(((((((a1 cp eh eg bx cu 0x8a69a6921862 11 Es)&&(a1 ix sj 545849346 ct cu mv 8 Ag))&&(a1 jl qm 52076478466 et 0 0 5 Lm))&&(a1 kc 318808640 134288512 ct gu 0x8618a2 7 Ap))&&((((a1 gn sh sn df dc 0x218e39248a0 9 Gk)&&(a1 gn sh sn df dj 0x8e39248a0 9 Gl))&&(a1 cp eh eg bx dr 0x219669a6924861861 11 Ff))&&(a1 cp eh eg bx gg qw 11 Fg)))&&((((a1 gl 50504256 671094912 ct cu mv 8 Lj)&&(a1 fj sl rq ct gu 0x8618a2 7 Lk))&&(a1 sq 50340160 67129472 et 32 33 6 Cd))&&(a1 iz 50471232 604002432 dq kz 0x23861 8 Ce)))&&((((a1 fc nt nn df 32 32 9 Ey)&&(a1 fc nt nn df dc 0x24924924862 9 Fm))&&(a1 2405 356 2049 255 0 0 3 Am))&&(a1 my 356 9701377 et 32 32 4 An)))=true:=by decide +kernel
lemma j5:(((((((a1 fc nt nn df cu 0x924924924862 9 Fn)&&(a1 dy nx np cf gh 0x249228a0 9 Ll))&&(a1 fv 50470944 rt et 0 0 6 Dz))&&(a1 jd 50471008 536877187 dq kz 0x23861 8 Ea))&&((((a1 ci dn ds cf 32 32 9 Fd)&&(a1 ci dn ds cf 32 32 9 Fr))&&(a1 ci dn ds cf 32 32 9 Ga))&&(a1 ci dn ds cf dx 0x9249238e49248a2 9 Gb)))&&((((a1 dy nx np cf 32 32 9 Ah)&&(a1 su 4227648 2429952 et 2080 2210 7 Cz))&&(a1 ed qo qb ct 32 32 8 Fa))&&(a1 ie 272630016 68158464 511 0 0 3 Bc)))&&((((a1 ed qo qb ct dj 0x9248e3861 8 Fb)&&(a1 db sg so cf 32 32 9 Ai))&&(a1 gy 285343856 536943617 dq gu 0x861861 7 Aj))&&(a1 ci dn ds cf 32 32 9 Eu)))=true:=by decide +kernel
lemma j6:(((((((a1 ci dn ds cf dc 0x228e4924924 9 Fk)&&(a1 ci dn ds cf cu 0x923924924921 9 Fw))&&(a1 nc sk 536936450 gv 0 0 5 Ak))&&(a1 ld sk 536939650 dq 32 32 6 Al))&&((((a1 ci dn ds cf dx 0x8a38e4924924921 9 Fx)&&(a1 ci dn ds cf cu 0x9249249228e1 9 Ep))&&(a1 ci dn ds cf dm 0x9249228e38e38e3861 9 Eq))&&(a1 iy 50471268 604002435 cf gg qx 9 Ao)))&&((((a1 cs ke jz dh oe od 11 Aq)&&(a1 rn 33693732 613957634 ct 32 32 7 Ar))&&(a1 kb 323002392 137170947 cf dj 0x8e49218a0 9 As))&&(a1 em 301989936 536870914 255 0 0 3 At)))&&((((a1 ou 289407024 545521665 et 32 33 5 Au)&&(a1 14159286 4194612 9964674 ct 2080 2144 6 Av))&&(a1 rh sj 545852546 df gh 0x228a1860 9 Aw))&&(a1 ph 2453807152 52085460098 s2 2080 2080 10 Ax)))=true:=by decide +kernel
lemma j7:(((((((a1 112347 41560 70787 dq kz 0x21861 7 Ay)&&(a1 pv 33536 30064854016 gv 0 0 3 En))&&(a1 ib 285343792 53150289921 ct kz 0x22860 6 Az))&&(a1 mf 2449473536 52076481664 gv 0 0 3 Dm))&&((((a1 jk qm 52076481666 ct kz 0x22860 6 Ba)&&(a1 jv 4194384 263169 511 0 0 3 Bb))&&(a1 ee kp kn cy 32 32 8 Ez))&&(a1 ee kp kn cy 32 31 8 Fo)))&&((((a1 ee kp kn cy 32 33 8 Fy)&&(a1 ee kp kn cy gu 0x8e3862 8 Gc))&&(a1 ee kp kn cy dj 0x9218628a2 8 Gd))&&(a1 ij 2470486616 26980717699 mw md mb 12 Bd)))&&((((a1 dd fy ft bx 2080 2145 10 Be)&&(a1 dd fy ft bx 2080 2145 10 Bf))&&(a1 el nv nl ch 32 32 9 Fc))&&(a1 el nv nl ch 32 32 9 Fp)))=true:=by decide +kernel
lemma j8:(((((((a1 el nv nl ch dr 0x248e38e4924924862 9 Fq)&&(a1 dd fy ft bx 2080 2080 10 Bg))&&(a1 px 2453709312 25906709632 df cu 0x8e58e49248a0 9 Bh))&&(a1 dd fy ft bx 32 32 10 Bi))&&((((a1 os 285376568 671158273 ct gh 0x228a2820 6 Bj)&&(a1 la 164472 72705 ct 32 32 6 Bk))&&(a1 dd fy ft bx dx 0x8638e39249248a0 10 Gi))&&(a1 dd fy ft bx ez 0x238e39249248a0 10 Gj)))&&((((a1 170601 164456 6145 gv 32 32 4 Bl)&&(a1 la 164472 72705 ct 2080 2209 7 Bm))&&(a1 pe 2449613056 56438639744 cy gu 0x8a28e0 8 Bn))&&(a1 fz 2151850552 60140620930 bx dj 0x9258628e0 10 Bo)))&&((((a1 a7 eb ei bw gh 0x238e5965 14 Bp)&&(a1 mj 2147525404 30064854146 cf dj 0x8a28a28a2 9 Bq))&&(a1 fr 4235864 2954371 ch ez 0x259249249228a0 9 Br))&&(a1 kr 2147525468 31138600067 bx dr 0x269a69a49218618a2 11 Bs)))=true:=by decide +kernel
lemma j9:(((((((a1 eo ql 8723456 gv 2080 2210 7 Bu)&&(a1 dv kf jx ch 32 33 9 Fe))&&(a1 dv kf jx ch 32 32 9 Fs))&&(a1 dv kf jx ch dr 0x238e3924924921861 9 Ft))&&((((a1 cr es er ch 32 32 8 Ex)&&(a1 cr es er ch 32 32 8 Fl))&&(a1 cr es er ch 32 33 8 Fz))&&(a1 cr es er ch 2080 2145 8 Ge)))&&((((a1 rg 272761088 613501952 ji 0 0 5 Ck)&&(a1 cr es er ch cu 0x8a38618a28a2 8 Gf))&&(a1 a7 eb ei bw ez 0x279668e4925965 14 Bt))&&(a1 sp 50339844 68964355 ji 0 0 7 Bv)))&&((((a1 qu 4194368 9178240 4095 32 32 5 Bw)&&(a1 nm 4202836 1922179 cy dj 0x9258a18a2 10 Bx))&&(a1 ia 2151817268 55844618242 ch gp qz 9 By))&&(a1 ck cz cv ce 2080 2080 10 Bz)))=true:=by decide +kernel
lemma k3:(((((((a1 dl qn 51548585986 dq gu 0x8a38e1 8 Ca)&&(a1 ck cz cv ce 32 33 10 Cb))&&(a1 ck cz cv ce 32 33 10 Cc))&&(a1 rp 16908644 613701633 0x3fffffffffffff 32 32 9 Cf))&&((((a1 ck cz cv ce 32 32 10 Cg)&&(a1 mt 4325684 9522176 dq 32 32 8 Ch))&&(a1 ck cz cv ce 32 33 10 Ci))&&(a1 ck cz cv ce 32 32 10 Cj)))&&((((a1 gb ql 52622072832 0x7ffffff 32 32 6 Ec)&&(a1 ck cz cv ce ez 0x249239659618a2 10 Cl))&&(a1 ck cz cv ce 2080 2145 10 Cm))&&(a1 ck cz cv ce 2080 2080 10 Cn)))&&((((a1 ck cz cv ce dc 0x24924965863 10 Co)&&(a1 ck cz cv ce 32 33 10 Cp))&&(a1 ck cz cv ce 32 33 10 Cq))&&(a1 fh si rm ch dj 0x9218a28a0 8 Cr)))=true:=by decide +kernel
lemma k4:(((((((a1 ck cz cv ce ea qi 10 Cs)&&(a1 a7 eb ei bw cu 0x8e4924924925 14 Ct))&&(a1 qv 139300 9977858 et 32 33 5 Cu))&&(a1 mq 285213012 22615688193 dq 32 34 8 Cv))&&((((a1 dy nx np cf dc 0x24924961862 10 Cw)&&(a1 ik 2466251092 22615688323 cf dx 0x9249a69658e3861 10 Cx))&&(a1 cr es er ch dj 0x9259628a2 10 Cy))&&(a1 oy 289439744 204820480 ji 32 32 8 Da)))&&((((a1 83886405 16777540 67108865 255 0 0 4 Dc)&&(a1 83906885 16777540 67129345 65535 32 32 5 Dd))&&(a1 sf 322969600 856064 et 32 32 5 De))&&(a1 pd 8272 70787 gv 0 0 5 Df)))&&((((a1 6123543 4202516 1921027 ji 2080 2209 6 Dg)&&(a1 cw fa ev bx dm 0x9a59649659668a28a3 11 Dh))&&(a1 cw fa ev bx 32 32 11 Di))&&(a1 cw fa ev bx 32 32 11 Dj)))=true:=by decide +kernel
lemma k5:(((((((a1 cw fa ev bx 32 32 11 Dk)&&(a1 fe 2453667840 17180393472 255 0 0 4 Dl))&&(a1 pf 2466250816 53150223488 ct 2080 2209 6 Dn))&&(a1 cw fa ev bx di nz 11 Do))&&((((a1 ic qp 39728470147 ch dc 0x24925962862 10 Dp)&&(a1 pm qp 39738693763 cq 32 32 11 Dq))&&(a1 cs ke jz dh dc oa 11 Et))&&(a1 cs ke jz dh dc oa 11 Fi)))&&((((a1 cs ke jz dh gp qy 11 Fj)&&(a1 cp eh eg bx 2080 2145 10 Dr))&&(a1 cp eh eg bx 32 32 10 Ds))&&(a1 cp eh eg bx 2080 2080 10 Dt)))&&((((a1 cp eh eg bx 2080 2145 10 Du)&&(a1 cp eh eg bx ss sr 10 Gg))&&(a1 cp eh eg bx dr 0x239249249248618a0 10 Gh))&&(a1 da fg eu cq 32 34 10 Dv)))=true:=by decide +kernel
lemma j2:(((((((a1 da fg eu cq 32 32 10 Dw)&&(a1 da fg eu cq 32 34 10 Dx))&&(a1 da fg eu cq 32 33 10 Dy))&&(a1 da fg eu cq 32 33 10 Eb))&&((((a1 da fg eu cq dx 0x9249238e49658a2 10 Ed)&&(a1 cn dk de ca 2080 2210 11 Ee))&&(a1 cn dk de ca 2080 2081 11 Ef))&&(a1 cn dk de ca 2080 2210 11 Eg)))&&((((a1 cn dk de ca 2080 2146 11 Eh)&&(a1 cn dk de ca 2080 2081 11 Ei))&&(a1 pg qn 52622594051 cy 32 32 8 Ej))&&(a1 qs 4366904 11078786 cf 2080 2275 8 Ek)))&&((((a1 cn dk de ca dc 0x228a28e38e3 11 El)&&(a1 cn dk de ca 32 32 11 Em))&&(a1 cn dk de ca 32 34 11 Er))&&(a1 cn dk de ca 32 33 11 Fh)))=true:=by decide +kernel
lemma O0:((a1 cn dk de ca 32 33 11 Fu)&&((a1 cn dk de ca oj oi 11 Fv)&&(a1 a7 eb ei bw cm jw 14 Eo)))=true:=by decide +kernel
lemma tE:a5 cx 285343808 536943616 et 0 0 6 [] Mi af=true:=by decide +kernel
lemma s0:X cx af 6:=c6 (J (J j3)) a3 tE
lemma s1:X lg af 6:=U (J (J (J b7))) s0
lemma tF:a5 kx 268435712 21541946368 255 0 0 4 [] Mj ak=true:=by decide +kernel
lemma f3:X kx ak 4:=c6 (F (J j3)) a3 tF
lemma u4:X gf aj 4:=U (F (J (J b7))) f3
lemma p6:X ew aj 4:=U (I (J (J b7))) u4
lemma q8:X jg af 4:=U (G (J (J b7))) p6
lemma A5:X jh af 4:=U (J (F (J b7))) q8
lemma tH:X jc af 4:=U (F (F (J b7))) A5
lemma tI:X 872628224 af 4:=U (I (F (J b7))) q8
lemma tG:a5 fj sl rq ct dj 0x8e38e3861 8 [] Mk af=true:=by decide +kernel
lemma U4:X fj af 8:=c6 (I (J j3)) (E s1 (E s0 (E q8 (E tH (E tI (E A5 a3)))))) tG
lemma u3:X gx ah 8:=U (G (F (J b7))) U4
lemma D7:X io ae 8:=U (J (I (J b7))) u3
lemma sD:a5 fv 50470944 rt et 0 0 6 [] Kz af=true:=by decide +kernel
lemma Ln:X fv af 6:=c6 (G (J j3)) a3 sD
lemma m9:X dw ae 6:=U (F (I (J b7))) Ln
lemma z7:X fw ae 6:=U (I (I (J b7))) m9
lemma v8:X dg ae 6:=U (G (I (J b7))) s0
lemma Lo:X ni ae 6:=U (J (G (J b7))) v8
lemma Lp:X jr ae 6:=U (F (G (J b7))) v8
lemma I9:X ex ae 6:=U (I (G (J b7))) v8
lemma sE:a5 fk 306323456 545852544 ct 32 32 7 [] La ae=true:=by decide +kernel
lemma z8:X fk ae 7:=c6 (J (F j3)) (E m9 a3) sE
lemma i2:X dt ae 4:=U (G (G (J b7))) A5
lemma J0:X lz ae 4:=U (J (J (F b7))) i2
lemma J1:X mz ae 4:=U (F (J (F b7))) q8
lemma sF:a5 158080 139520 18560 511 0 0 4 [] Lb ap=true:=by decide +kernel
lemma Lq:X 158080 ap 4:=c6 (F (F j3)) a3 sF
lemma z9:X ll ae 4:=U (I (J (F b7))) Lq
lemma D8:X gw ae 4:=U (G (J (F b7))) z9
lemma sG:a5 fh si rm ch cu 0x9249218a28a2 9 [] Lc ae=true:=by decide +kernel
lemma T0:X fh ae 9:=c6 (I (F j3)) (E z7 (E Lo (E Lp (E I9 (E z8 (E J0 (E J1 (E D8 a3)))))))) sG
lemma Lr:X ju ae 8:=U (J (F (F b7))) D7
lemma J2:X nq ae 6:=U (F (F (F b7))) m9
lemma sH:a5 ns 268435732 67109888 255 0 0 4 [] Ld ak=true:=by decide +kernel
lemma T1:X ns ak 4:=c6 (G (F j3)) a3 sH
lemma k9:X dz ae 4:=U (I (F (F b7))) T1
lemma Ls:X en ae 4:=U (G (F (F b7))) k9
lemma D9:X lj ae 4:=U (J (I (F b7))) k9
lemma sI:a5 en 285213248 134218752 255 0 0 4 [] Le ao=true:=by decide +kernel
lemma T2:X en ao 4:=c6 (J (I j3)) a3 sI
lemma A0:X 2405 ai 4:=U (F (I (F b7))) T2
lemma J3:X ob ap 4:=U (I (I (F b7))) A0
lemma Lt:X li al 4:=U (G (I (F b7))) J3
lemma A3:X em ao 4:=U (J (G (F b7))) Lt
lemma m0:X dp ae 4:=U (F (G (F b7))) A3
lemma E0:X ig ae 4:=U (I (G (F b7))) m0
lemma sJ:a5 db sg so cf dc 0x249249228a0 9 [] Lf ae=true:=by decide +kernel
lemma T3:X db ae 9:=c6 (F (I j3)) (E Lr (E J2 (E z7 (E Ls (E D9 (E E0 (E m0 a3))))))) sJ
lemma sK:a5 fl 33554724 603981954 et 0 0 5 [] Lg V=true:=by decide +kernel
lemma p5:a2 fl 5:=h8 (I (I j3)) a3 sK
lemma T4:a2 ov 5:=a8 (U (G (G (F b7))) (Z p5))
lemma Lu:a2 qh 5:=a8 (U (J (J (I b7))) (Z T4))
lemma v9:a2 je 5:=a8 (U (F (J (I b7))) (Z Lu))
lemma w1:a2 ex 5:=a8 (U (I (J (I b7))) (Z v9))
lemma J4:a2 fx 5:=a8 (U (G (J (I b7))) (Z w1))
lemma n0:a2 cx 5:=a8 (U (J (F (I b7))) (Z w1))
lemma w3:a2 ey 5:=a8 (U (F (F (I b7))) (Z n0))
lemma sL:a5 dv kf jx ch cu 0x8e38e49228a0 9 [] Lh ae=true:=by decide +kernel
lemma sR:X dv ae 9:=c6 (G (I j3)) (E D7 (E J2 (E I9 (E D8 (E m0 (E (a4 3071 J4) (E (a4 3071 w3) (E (a4 3071 n0) a3)))))))) sL
lemma sS:X 4981952 ae 4:=U (I (F (I b7))) i2
lemma sT:X 5058560 ae 4:=U (G (F (I b7))) i2
lemma Lv:X lm ae 4:=U (J (I (I b7))) i2
lemma sM:a5 eo ql 8723456 gv 2080 2080 5 [] Li ae=true:=by decide +kernel
lemma T5:X eo ae 5:=c6 (J (G j3)) (E Lv (E i2 a3)) sM
lemma Xw:a5 cr es er ch 32 32 9 [] Ev bl=true:=by decide +kernel
lemma pO:Y cr bl 9 []:=b6 (F (G j3)) (E (a9 (F (I (I b7))) u3) a3) Xw
set_option maxHeartbeats 0 in
lemma Xx:a5 cr es er ch dm 0x8e38e4924924924862 9 [cj] Ew ae=true:=by decide +kernel
lemma pP:Y cr ae 9 [cj]:=b6 (I (G j3)) (E m9 (E z8 (E E0 (E sS (E z9 (E sT (E k9 (E i2 (E m0 (E (a4 3071 w3) (E T5 (E (a4 3071 n0) a3)))))))))))) Xx
lemma pQ:Y cr ae 9 []:=b9 cj (I (I (I b7))) pO (b8 (G (I (I b7))) pP)
lemma E1:X cr ae 9:=i4 pQ
lemma sU:X 14909440 ae 4:=U (J (G (I b7))) z9
lemma T6:X sv ae 4:=U (F (G (I b7))) i2
lemma iO:X 91520 ap 4:=U (I (G (I b7))) q8
lemma Ju:X jg ap 4:=U (G (G (I b7))) q8
lemma oX:X 117440967 ao 6:=U (J (J (G b7))) Ln
lemma oY:X lx ak 6:=U (F (J (G b7))) oX
lemma oZ:X sx ap 6:=U (I (J (G b7))) oY
lemma Wc:a5 224694 139572 85122 dq gh 0x218e38e3 8 [] Db bt=true:=by decide +kernel
lemma iP:X 224694 bt 8:=c6 (G (G j3)) (E (a9 (G (J (G b7))) J3) (E (a9 (G (J (G b7))) iO) (E (a9 (G (J (G b7))) Lq) (E (a9 (G (J (G b7))) Ju) (E (a9 (G (J (G b7))) oZ) a3))))) Wc
lemma Kf:X rv au 8:=U (J (F (G b7))) iP
lemma Xt:a5 cp eh eg bx cu 0x8a69a6921862 11 [] Es au=true:=by decide +kernel
lemma pF:Y cp au 11 []:=b6 (J (J j4)) (E (a9 (F (F (G b7))) D7) (E (a9 (F (F (G b7))) T0) (E (a9 (F (F (G b7))) E1) (E (a9 (F (F (G b7))) z7) (E (a9 (F (F (G b7))) J0) (E (a9 (F (F (G b7))) T6) (E (a9 (F (F (G b7))) i2) (E Kf a3)))))))) Xt
lemma Mf:X gr ae 6:=U (I (F (G b7))) m9
lemma C6:X ii ae 4:=U (G (F (G b7))) m0
lemma y4:X jt ae 4:=U (J (I (G b7))) k9
lemma Gq:X kh ae 4:=U (F (I (G b7))) m0
lemma C7:X gz ae 4:=U (I (I (G b7))) m0
lemma Th:a5 ix sj 545849346 ct cu mv 8 [] Ag ae=true:=by decide +kernel
lemma Gr:X ix ae 8:=c6 (F (J j4)) (E Mf (E m9 (E C6 (E y4 (E E0 (E k9 (E Gq (E C7 a3)))))))) Th
lemma Gs:X ru ai 8:=U (G (I (G b7))) Gr
lemma y5:X fs ai 8:=U (J (G (G b7))) Gs
lemma H2:X gl ah 8:=U (F (G (G b7))) y5
lemma D1:X lk ak 8:=U (I (G (G b7))) H2
lemma E7:X cx ah 6:=U (G (G (G b7))) s0
lemma He:X jo ak 6:=U (J (J (J b2))) E7
lemma Hf:X se ak 6:=U (F (J (J b2))) He
lemma Hg:X en ak 4:=U (I (J (J b2))) T2
lemma Q0:X pa ak 4:=U (G (J (J b2))) J3
lemma sQ:a5 jl qm 52076478466 et 0 0 5 [] Lm V=true:=by decide +kernel
lemma K0:a2 jl 5:=h8 (I (J j4)) a3 sQ
lemma K1:a2 ko 5:=a8 (U (J (F (J b2))) (Z K0))
lemma n7:a2 fd 5:=a8 (U (F (F (J b2))) (Z K1))
lemma Hb:a2 ry 5:=a8 (U (I (F (J b2))) (Z n7))
lemma P4:a2 o2 5:=a8 (U (G (F (J b2))) (Z Hb))
lemma y7:a2 kd 5:=a8 (U (J (I (J b2))) (Z n7))
lemma Tq:a5 kc 318808640 134288512 ct gu 0x8618a2 7 [] Ap ae=true:=by decide +kernel
lemma Hc:X kc ae 7:=c6 (G (J j4)) (E Ls (E D9 (E (a4 3071 P4) (E (a4 3071 y7) a3)))) Tq
lemma Zl:a5 gn sh sn df dc 0x218e39248a0 9 [] Gk bs=true:=by decide +kernel
lemma rZ:Y gn bs 9 []:=b6 (J (F j4)) (E (a9 (F (I (J b2))) D1) (E (a9 (F (I (J b2))) Hf) (E (a9 (F (I (J b2))) Hg) (E (a9 (F (I (J b2))) Q0) (E (a4 3069 P4) (E (a4 3069 v9) (E (a9 (I (I (J b2))) Hc) a3))))))) Zl
lemma Zm:a5 gn sh sn df dj 0x8e39248a0 9 [cb] Gl ak=true:=by decide +kernel
lemma sB:Y gn ak 9 [cb]:=b6 (F (F j4)) (E D1 (E Hf (E Hg (E Q0 (E (a4 4093 P4) (E (a4 4093 v9) a3)))))) Zm
lemma sC:Y gn ak 9 []:=b9 cb (G (I (J b2))) rZ (b8 (J (G (J b2))) sB)
lemma Q1:X gn ak 9:=i4 sC
lemma Hk:X pi ae 9:=U (F (G (J b2))) Q1
lemma S4:X ot ai 9:=U (I (G (J b2))) Hk
lemma Kr:X ra ao 9:=U (G (G (J b2))) S4
lemma Yg:a5 cp eh eg bx dr 0x219669a6924861861 11 [bL] Ff bg=true:=by decide +kernel
lemma qN:Y cp bg 11 [bL]:=b6 (I (F j4)) (E (a9 (J (J (F b2))) T0) (E (a9 (J (J (F b2))) T3) (E (a9 (J (J (F b2))) sR) (E (a9 (J (J (F b2))) E1) (E (a9 (J (J (F b2))) J2) (E (a9 (J (J (F b2))) z7) (E (a9 (J (J (F b2))) J1) (E (a9 (J (J (F b2))) D9) (E (a9 (J (J (F b2))) D8) (E (a4 3055 J4) (E (a9 (F (J (F b2))) Kr) a3))))))))))) Yg
set_option maxHeartbeats 0 in
lemma Yh:a5 cp eh eg bx gg qw 11 [bL,bR] Fg ae=true:=by decide +kernel
lemma qO:Y cp ae 11 [bL,bR]:=b6 (G (F j4)) (E D7 (E T0 (E T3 (E E1 (E J2 (E z7 (E Lp (E I9 (E m9 (E J0 (E sU (E T6 (E J1 (E D9 (E D8 (E i2 a3)))))))))))))))) Yh
lemma pG:Y cp ae 11 [bL]:=b9 bR (I (J (F b2))) qN (b8 (G (J (F b2))) qO)
lemma pH:Y cp ae 11 []:=b9 bL (J (F (F b2))) pF (b8 (F (F (F b2))) pG)
lemma E2:X cp ae 11:=i4 pH
lemma sV:Y a7 bl 14 bl:=d8 d6 d9 (I (F (F b2))) (a9 (G (F (F b2))) E2)
lemma T7:X gm ag 6:=U (J (I (F b2))) m9
lemma J5:X ep ag 6:=U (F (I (F b2))) m9
lemma E3:X fm ao 4:=U (I (I (F b2))) A3
lemma T8:X pb ag 4:=U (G (I (F b2))) E3
lemma sW:X fm ag 4:=U (J (G (F b2))) k9
lemma E4:X 45760 ag 4:=U (F (G (F b2))) k9
lemma Lw:X 170560 ag 4:=U (I (G (F b2))) E4
lemma J6:X kg ag 4:=U (G (G (F b2))) T8
lemma T9:X ka ag 4:=U (J (J (I b2))) k9
lemma sN:a5 gl 50504256 671094912 ct cu mv 8 [] Lj ag=true:=by decide +kernel
lemma Lx:X gl ag 8:=c6 (J (I j4)) (E T7 (E J5 (E T8 (E sW (E E4 (E Lw (E J6 (E T9 a3)))))))) sN
lemma Ly:X fs ag 8:=U (F (J (I b2))) Lx
lemma E5:X lc ag 8:=U (I (J (I b2))) U4
lemma J7:X jc ag 4:=U (G (J (I b2))) u4
lemma E6:X jh ag 4:=U (J (F (I b2))) i2
lemma Lz:a2 lg 5:=a8 (U (F (F (I b2))) (Z v9))
lemma sO:a5 fj sl rq ct gu 0x8618a2 7 [] Lk ag=true:=by decide +kernel
lemma J8:X fj ag 7:=c6 (F (I j4)) (E J7 (E E6 (E (a4 4031 Lz) (E (a4 4031 n0) a3)))) sO
lemma U0:X pc ag 4:=U (I (F (I b2))) z9
lemma Ma:X 79040 ag 4:=U (G (F (I b2))) A5
lemma Ve:a5 sq 50340160 67129472 et 32 33 6 [] Cd be=true:=by decide +kernel
lemma fG:X sq be 6:=c6 (I (I j4)) (E (a9 (J (I (I b2))) J6) a3) Ve
lemma Vf:a5 iz 50471232 604002432 dq kz 0x23861 8 [] Ce be=true:=by decide +kernel
lemma Jl:X iz be 8:=c6 (G (I j4)) (E (a9 (J (I (I b2))) J5) (E fG (E (a9 (J (I (I b2))) J7) a3))) Vf
lemma Xz:a5 fc nt nn df 32 32 9 [] Ey be=true:=by decide +kernel
lemma pU:Y fc be 9 []:=b6 (J (G j4)) (E Jl a3) Xz
lemma Yn:a5 fc nt nn df dc 0x24924924862 9 [bR] Fm bp=true:=by decide +kernel
lemma qX:Y fc bp 9 [bR]:=b6 (F (G j4)) (E (a9 (F (I (I b2))) J5) (E (a9 (F (I (I b2))) J8) (E (a9 (F (I (I b2))) J6) (E (a9 (F (I (I b2))) U0) (E (a9 (F (I (I b2))) Ma) (E (a9 (F (I (I b2))) E6) (E (a9 (I (I (I b2))) Q0) a3))))))) Yn
lemma Tn:a5 2405 356 2049 255 0 0 3 [] Am V=true:=by decide +kernel
lemma aI:a2 2405 3:=h8 (I (G j4)) a3 Tn
lemma To:a5 my 356 9701377 et 32 32 4 [] An V=true:=by decide +kernel
lemma C8:a2 my 4:=h8 (G (G j4)) (E aI a3) To
lemma Gx:a2 ri 4:=a8 (U (G (I (I b2))) (Z C8))
lemma Gy:a2 208050 4:=a8 (U (J (G (I b2))) (Z Gx))
lemma C9:a2 lf 4:=a8 (U (F (G (I b2))) (Z Gy))
lemma Kj:a2 po 4:=a8 (U (I (G (I b2))) (Z C9))
lemma oC:a2 28360310784 4:=a8 (U (G (G (I b2))) (Z Kj))
lemma oD:a2 87381 4:=a8 (U (J (J (G b2))) (Z oC))
lemma oE:a2 352408896 4:=a8 (U (F (J (G b2))) (Z oD))
set_option maxHeartbeats 0 in
lemma Yo:a5 fc nt nn df cu 0x924924924862 9 [4032,bR] Fn ag=true:=by decide +kernel
lemma qY:Y fc ag 9 [4032,bR]:=b6 (J (J j5)) (E J5 (E J8 (E J6 (E T9 (E U0 (E Ma (E E6 (E (a4 4031 oE) a3)))))))) Yo
lemma pV:Y fc ag 9 [bR]:=b9 4032 (I (J (G b2))) qX (b8 (G (J (G b2))) qY)
lemma pW:Y fc ag 9 []:=b9 bR (J (F (G b2))) pU (b8 (F (F (G b2))) pV)
lemma Mb:X fc ag 9:=i4 pW
lemma sX:X jy ag 6:=U (I (F (G b2))) v8
lemma J9:X ey af 6:=U (G (F (G b2))) s0
lemma Mc:X gq ag 6:=U (J (I (G b2))) J9
lemma sP:a5 dy nx np cf gh 0x249228a0 9 [] Ll ag=true:=by decide +kernel
lemma Md:X dy ag 9:=c6 (F (J j5)) (E Ly (E sX (E Mc (E J7 (E E6 a3))))) sP
lemma Me:X ci ag 9:=U (F (I (G b2))) T3
lemma U1:X ep ah 6:=U (I (I (G b2))) m9
lemma sY:X ii ah 4:=U (G (I (G b2))) k9
lemma sZ:X 12483 ah 4:=U (J (G (G b2))) u4
lemma tA:X jt ah 4:=U (F (G (G b2))) E3
lemma tB:X dz ah 4:=U (I (G (G b2))) E3
lemma w4:a2 ga 5:=a8 (U (G (G (G b2))) (Z p5))
lemma K2:a2 oh 5:=a8 (U (J (J (J b4))) (Z w4))
lemma n8:a2 gq 5:=a8 (U (F (J (J b4))) (Z K2))
lemma tC:X pd ah 5:=U (I (J (J b4))) T5
lemma Xa:a5 fv 50470944 rt et 0 0 6 [] Dz aN=true:=by decide +kernel
lemma lO:X fv aN 6:=c6 (I (J j5)) a3 Xa
lemma Xb:a5 jd 50471008 536877187 dq kz 0x23861 8 [] Ea aN=true:=by decide +kernel
lemma Kt:X jd aN 8:=c6 (G (J j5)) (E (a9 (G (J (J b4))) U1) (E lO (E (a9 (G (J (J b4))) sZ) a3))) Xb
lemma Ye:a5 ci dn ds cf 32 32 9 [] Fd aN=true:=by decide +kernel
lemma qG:Y ci aN 9 []:=b6 (J (F j5)) (E Kt a3) Ye
lemma Ys:a5 ci dn ds cf 32 32 9 [cd] Fr bh=true:=by decide +kernel
lemma rD:Y ci bh 9 [cd]:=b6 (F (F j5)) (E (a9 (J (F (J b4))) E5) a3) Ys
lemma bC:X 28353601562 ai 8:=U (F (F (J b4))) Lx
lemma P7:X jf ao 8:=U (I (F (J b4))) bC
lemma P8:X oz ah 8:=U (G (F (J b4))) P7
lemma P9:X gk af 8:=U (J (I (J b4))) P8
lemma Zb:a5 ci dn ds cf 32 32 9 [cg,cd] Ga az=true:=by decide +kernel
lemma rP:Y ci az 9 [cg,cd]:=b6 (I (F j5)) (E (a9 (F (I (J b4))) P9) a3) Zb
lemma oI:X li af 4:=U (I (I (J b4))) A3
lemma oJ:X ka ah 4:=U (G (I (J b4))) oI
lemma oK:X kg ah 4:=U (J (G (J b4))) E4
lemma oL:X mr al 4:=U (F (G (J b4))) T1
lemma oM:X gz ah 4:=U (I (G (J b4))) oL
lemma Zc:a5 ci dn ds cf dx 0x9249238e49248a2 9 [cg,cd,cc] Gb ah=true:=by decide +kernel
lemma rQ:Y ci ah 9 [cg,cd,cc]:=b6 (G (F j5)) (E U1 (E E7 (E sY (E tA (E tB (E (a4 4091 n8) (E tC (E oJ (E oK (E oM a3)))))))))) Zc
lemma rE:Y ci ah 9 [cg,cd]:=b9 cc (G (G (J b4))) rP (b8 (J (J (F b4))) rQ)
lemma qH:Y ci ah 9 [cd]:=b9 cg (F (J (F b4))) rD (b8 (I (J (F b4))) rE)
lemma qI:Y ci ah 9 []:=b9 cd (G (J (F b4))) qG (b8 (J (F (F b4))) qH)
lemma U2:X ci ah 9:=i4 qI
lemma K3:X ci ai 9:=U (F (F (F b4))) U2
lemma tD:Y ci ai 9 []:=v4 [] K3
lemma Ti:a5 dy nx np cf 32 32 9 [] Ah ai=true:=by decide +kernel
lemma Zq:X dy ai 9:=c6 (J (I j5)) (E y5 a3) Ti
lemma Zr:X ci ao 9:=U (I (F (F b4))) Zq
lemma Zs:Y ci ao 9 [63]:=v4 [63] Zr
lemma Zt:X kt ae 6:=U (G (F (F b4))) v8
lemma Zu:X 27924103168 ae 4:=U (J (I (F b4))) i2
lemma Kb:X 4527168 aj 4:=U (F (I (F b4))) u4
lemma Wa:a5 su 4227648 2429952 et 2080 2210 7 [] Cz au=true:=by decide +kernel
lemma Kc:X su au 7:=c6 (F (I j5)) (E (a9 (I (I (F b4))) Kb) (E (a9 (F (F (G b7))) T6) a3)) Wa
lemma Kd:X ni au 7:=U (G (I (F b4))) Kc
lemma Yb:a5 ed qo qb ct 32 32 8 [] Fa au=true:=by decide +kernel
lemma qA:Y ed au 8 []:=b6 (I (I j5)) (E Kd a3) Yb
lemma Ud:a5 ie 272630016 68158464 511 0 0 3 [] Bc V=true:=by decide +kernel
lemma v7:a2 ie 3:=h8 (G (I j5)) a3 Ud
lemma oG:a2 il 3:=a8 (U (J (G (F b4))) (Z v7))
lemma oH:a2 qj 3:=a8 (U (F (G (F b4))) (Z v7))
set_option maxHeartbeats 0 in
lemma Yc:a5 ed qo qb ct dj 0x9248e3861 8 [bL] Fb ae=true:=by decide +kernel
lemma qB:Y ed ae 8 [bL]:=b6 (J (G j5)) (E Zt (E Lo (E Zu (E J0 (E (a4 3071 oG) (E (a4 3071 oH) a3)))))) Yc
lemma qC:Y ed ae 8 []:=b9 bL (J (F (F b2))) qA (b8 (F (F (F b2))) qB)
lemma G5:X ed ae 8:=i4 qC
lemma Zv:X 38168168675 af 8:=U (I (G (F b4))) G5
lemma O6:X mh ar 8:=U (G (G (F b4))) Zv
lemma G6:X io aj 8:=U (J (J (I b4))) O6
lemma O7:X ju aj 8:=U (F (J (I b4))) G6
lemma Tj:a5 db sg so cf 32 32 9 [] Ai aj=true:=by decide +kernel
lemma Gt:X db aj 9:=c6 (F (G j5)) (E O7 a3) Tj
lemma Zw:X ci ak 9:=U (I (J (I b4))) Gt
lemma Zx:Y ci ak 9 [63,bR]:=v4 [63,bR] Zw
lemma Zy:Y ci ah 9 [63,4032,bR]:=v4 [63,4032,bR] U2
lemma Zz:a2 nf 5:=a8 (U (G (J (I b4))) (Z n7))
lemma Tk:a5 gy 285343856 536943617 dq gu 0x861861 7 [] Aj V=true:=by decide +kernel
lemma v5:a2 gy 7:=h8 (I (G j5)) (E Zz (E n7 (E n8 (E n0 a3)))) Tk
lemma O8:X 1235 ae 4:=U (J (F (I b4))) i2
lemma G7:X 77843 ae 4:=U (F (F (I b4))) i2
lemma G8:X ny ae 4:=U (I (F (I b4))) m0
lemma qM:X gk ao 8:=U (G (F (I b4))) D1
lemma Xv:a5 ci dn ds cf 32 32 9 [] Eu bg=true:=by decide +kernel
lemma pL:Y ci bg 9 []:=b6 (G (G j5)) (E (a9 (F (J (F b2))) qM) a3) Xv
lemma Yl:a5 ci dn ds cf dc 0x228e4924924 9 [bR] Fk bl=true:=by decide +kernel
lemma qT:Y ci bl 9 [bR]:=b6 (J (J j6)) (E (a9 (G (F (F b2))) C6) (E (a9 (G (F (F b2))) y4) (E (a9 (G (F (F b2))) G7) (E (a9 (G (F (F b2))) k9) (E (a9 (G (F (F b2))) C7) (E (a4 3067 n8) (E (a9 (F (I (I b7))) E7) a3))))))) Yl
lemma Kq:X em ai 4:=U (J (I (I b4))) A3
lemma Yx:a5 ci dn ds cf cu 0x923924924921 9 [cj,bR] Fw bk=true:=by decide +kernel
lemma rJ:Y ci bk 9 [cj,bR]:=b6 (F (J j6)) (E (a4 3070 v5) (E (a9 (F (I (I b4))) C6) (E (a9 (F (I (I b4))) O8) (E (a9 (F (I (I b4))) y4) (E (a9 (F (I (I b4))) C7) (E (a9 (F (I (I b4))) G8) (E (a4 3070 n8) (E (a9 (I (I (I b4))) Kq) a3)))))))) Yx
lemma Tl:a5 nc sk 536936450 gv 0 0 5 [] Ak V=true:=by decide +kernel
lemma O9:a2 nc 5:=h8 (I (J j6)) a3 Tl
lemma Tm:a5 ld sk 536939650 dq 32 32 6 [] Al V=true:=by decide +kernel
lemma G9:a2 ld 6:=h8 (G (J j6)) (E O9 a3) Tm
set_option maxHeartbeats 0 in
lemma Yy:a5 ci dn ds cf dx 0x8a38e4924924921 9 [63,cj,bR] Fx ae=true:=by decide +kernel
lemma rK:Y ci ae 9 [63,cj,bR]:=b6 (J (F j6)) (E (a4 3071 v5) (E C6 (E O8 (E y4 (E G7 (E C7 (E G8 (E (a4 3071 n8) (E (a4 3071 n0) (E (a4 3071 G9) a3)))))))))) Yy
lemma qU:Y ci ae 9 [cj,bR]:=b9 63 (G (I (I b4))) rJ (b8 (J (G (I b4))) rK)
lemma pM:Y ci ae 9 [bR]:=b9 cj (I (I (I b7))) qT (b8 (F (G (I b4))) qU)
lemma pN:Y ci ae 9 []:=b9 bR (I (J (F b2))) pL (b8 (F (F (G b2))) pM)
lemma aA:X ci ae 9:=i4 pN
lemma aB:X ci al 9:=U (I (G (I b4))) aA
lemma aC:Y ci al 9 [63,4032,cj,bR]:=v4 [63,4032,cj,bR] aB
lemma aD:X ci af 9:=U (G (G (I b4))) Md
lemma aE:Y ci af 9 [63,4032,cj,bR,cd]:=v4 [63,4032,cj,bR,cd] aD
lemma aG:Y ci ag 9 [63,4032,cj,bR,cd,cc]:=v4 [63,4032,cj,bR,cd,cc] Me
lemma Gu:a2 rk 7:=a8 (U (J (J (G b4))) (Z v5))
lemma p4:a2 fu 7:=a8 (U (F (J (G b4))) (Z Gu))
lemma Gv:a2 jd 7:=a8 (U (I (J (G b4))) (Z p4))
lemma Gw:a2 rr 5:=a8 (U (G (J (G b4))) (Z n0))
lemma aH:a2 fv 5:=a8 (U (J (F (G b4))) (Z n7))
set_option maxHeartbeats 0 in
lemma Xq:a5 ci dn ds cf cu 0x9249249228e1 9 [63,4032,cj,bR,cg,cd,cc] Ep ae=true:=by decide +kernel
lemma pB:Y ci ae 9 [63,4032,cj,bR,cg,cd,cc]:=b6 (F (F j6)) (E (a4 3071 v5) (E (a4 3071 n8) (E (a4 3071 G9) (E C6 (E y4 (E C7 (E G7 (E G8 a3)))))))) Xq
abbrev Sz:=g6 ci dn Eq V
abbrev Tg:=t4 ci dn ds cf dm
abbrev O5:=l8 cf dm 0x9249228e38e38e3861 9 [63,4032,cj,bR,cg,cd,cb,cc] ci Sz
abbrev N9:=O5.flatMap (fun s=>k8 ci cf dm 8 (true,s))
abbrev N8:=B7 ci dn ds cf dm 8
set_option maxHeartbeats 0 in
lemma Sl:(N9.take 42).all (N8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sm:(N9.drop 42).all (N8)=true:=by decide +kernel
lemma Sw:N9.all (N8)=true:=A4 Sl Sm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:O5.all (Tg 9)=true:=E9 ci dn ds cf dm 6 O5 (by decide +kernel) Sw
lemma pC:Y ci V 9 [63,4032,cj,bR,cg,cd,cb,cc]:=b6 (I (F j6)) (E (Z v5) (E (Z Gv) (E (Z Gw) (E (Z n8) (E (Z n7) (E (Z aH) (E (Z n0) (E (Z O9) (E (Z G9) (E (Z C9) (E (Z Gx) (E (Z Gy) a3)))))))))))) Xr
lemma aJ:Y ci V 9 [63,4032,cj,bR,cg,cd,cc]:=b9 cb (F (F (G b4))) pB (b8 (I (F (G b4))) pC)
lemma aK:Y ci V 9 [63,4032,cj,bR,cd,cc]:=b9 cg (G (F (G b4))) aG (b8 (J (I (G b4))) aJ)
lemma aL:Y ci V 9 [63,4032,cj,bR,cd]:=b9 cc (F (I (G b4))) aE (b8 (I (I (G b4))) aK)
lemma aM:Y ci V 9 [63,4032,cj,bR]:=b9 cd (G (I (G b4))) aC (b8 (J (G (G b4))) aL)
lemma aO:Y ci V 9 [63,4032,bR]:=b9 cj (F (G (G b4))) Zy (b8 (I (G (G b4))) aM)
lemma aP:Y ci V 9 [63,bR]:=b9 4032 (G (G (G b4))) Zx (b8 (J (J (J c1))) aO)
lemma aQ:Y ci V 9 [63]:=b9 bR (F (J (J c1))) Zs (b8 (I (J (J c1))) aP)
lemma aR:Y ci V 9 []:=b9 63 (G (J (J c1))) tD (b8 (J (F (J c1))) aQ)
lemma P0:a2 ci 9:=a8 (i4 aR)
lemma H0:a2 db 9:=a8 (U (F (F (J c1))) (Z P0))
lemma P1:a2 o9 9:=a8 (U (I (F (J c1))) (Z H0))
lemma D0:a2 qr 7:=a8 (U (G (F (J c1))) (Z p4))
lemma Gz:a2 iz 7:=a8 (U (J (I (J c1))) (Z p4))
lemma v6:a2 iw 7:=a8 (U (F (I (J c1))) (Z p4))
lemma P2:a2 ox 7:=a8 (U (I (I (J c1))) (Z v6))
lemma t9:a2 dl 7:=a8 (U (G (I (J c1))) (Z P2))
lemma Ha:a2 ro 7:=a8 (U (J (G (J c1))) (Z t9))
lemma aS:a2 jb 7:=a8 (U (F (G (J c1))) (Z v5))
lemma aT:a2 117469639 7:=a8 (U (I (G (J c1))) (Z p4))
lemma aU:a2 654471207 7:=a8 (U (G (G (J c1))) (Z p4))
lemma P3:a2 ow 5:=a8 (U (J (J (F c1))) (Z w1))
lemma H1:a2 sy 5:=a8 (U (F (J (F c1))) (Z P3))
lemma oV:a2 29127 5:=a8 (U (I (J (F c1))) (Z p5))
lemma S1:a2 jy 5:=a8 (U (G (J (F c1))) (Z p5))
lemma D5:a2 dg 5:=a8 (U (J (F (F c1))) (Z w4))
lemma oW:a2 117469191 5:=a8 (U (F (F (F c1))) (Z D5))
lemma Tp:a5 iy 50471268 604002435 cf gg qx 9 [] Ao V=true:=by decide +kernel
lemma y6:a2 iy 9:=h8 (G (F j6)) (E D0 (E p4 (E Gz (E Ha (E Gv (E aS (E aT (E aU (E p5 (E P3 (E H1 (E Gw (E oV (E Lz (E S1 (E oW a3)))))))))))))))) Tp
lemma aV:X nf ag 6:=U (I (F (F c1))) T7
lemma aW:X gk ag 7:=U (G (F (F c1))) Hc
lemma aX:X ng ag 4:=U (J (I (F c1))) k9
lemma P5:X il aj 4:=U (F (I (F c1))) z9
lemma aY:X 620757029 ag 4:=U (I (I (F c1))) P5
lemma aZ:X 2405 ag 4:=U (G (I (F c1))) E4
lemma bA:X 2275 ag 4:=U (J (G (F c1))) i2
lemma P6:a2 153957 5:=a8 (U (F (G (F c1))) (Z n7))
set_option maxHeartbeats 0 in
lemma Tr:a5 cs ke jz dh oe od 11 [] Aq ag=true:=by decide +kernel
lemma y8:X cs ag 11:=c6 (J (I j6)) (E Ly (E E5 (E Mb (E Md (E Me (E (a4 4031 P1) (E (a4 4031 y6) (E aV (E Mc (E aW (E J8 (E (a4 4031 p4) (E (a4 4031 D0) (E aX (E aY (E J7 (E T9 (E aZ (E bA (E U0 (E (a4 4031 P6) a3))))))))))))))))))))) Tr
lemma bB:Y a7 bh 14 bh:=d8 d6 d9 (I (G (F c1))) (a9 (J (F (J b4))) y8)
lemma bD:X kc an 8:=U (G (G (F c1))) P9
lemma bE:X 184595147 an 8:=U (J (J (I c1))) D1
lemma Hd:X jf an 8:=U (F (J (I c1))) Gs
lemma bF:X 28360312448 an 8:=U (I (J (I c1))) G5
lemma bG:X 452986587 an 8:=U (G (J (I c1))) P9
lemma bH:X 443131546 an 9:=U (J (F (I c1))) Q1
lemma bI:X 28353603226 an 9:=U (F (F (I c1))) Q1
lemma bJ:X fx ah 6:=U (I (F (I c1))) E7
lemma H3:X ja al 6:=U (G (F (I c1))) T7
lemma Ts:a5 rn 33693732 613957634 ct 32 32 7 [] Ar al=true:=by decide +kernel
lemma bK:X rn al 7:=c6 (F (I j6)) (E H3 a3) Ts
lemma bM:X 7188507 ah 7:=U (J (I (I c1))) bK
lemma bN:X fm ah 4:=U (F (I (I c1))) E3
lemma Hh:X rj ao 4:=U (I (I (I c1))) p6
lemma bO:X 153391104 ah 4:=U (G (I (I c1))) Hh
lemma Hi:a2 sc 5:=a8 (U (J (G (I c1))) (Z n7))
lemma Tt:a5 kb 323002392 137170947 cf dj 0x8e49218a0 9 [] As ah=true:=by decide +kernel
lemma Hj:X kb ah 9:=c6 (I (I j6)) (E P8 (E bJ (E bM (E bN (E bO (E (a4 4091 Hi) a3)))))) Tt
lemma bP:X kb an 9:=U (F (G (I c1))) Hj
lemma bQ:X 29444124699 an 9:=U (I (G (I c1))) Hj
lemma Hl:X rl ag 7:=U (G (G (I c1))) z8
lemma Hm:X pn af 7:=U (J (J (G c1))) Hl
lemma Hn:X mu ae 7:=U (F (J (G c1))) Hm
lemma Tu:a5 em 301989936 536870914 255 0 0 3 [] At V=true:=by decide +kernel
lemma Ho:a2 em 3:=h8 (G (I j6)) a3 Tu
lemma bS:a2 ng 3:=a8 (U (I (J (G c1))) (Z Ho))
lemma Tv:a5 ou 289407024 545521665 et 32 33 5 [] Au ae=true:=by decide +kernel
lemma Hp:X ou ae 5:=c6 (J (G j6)) (E (a4 3071 bS) a3) Tv
lemma Q2:X me al 5:=U (G (J (G c1))) Hp
lemma Hq:X 216372 ai 5:=U (J (F (G c1))) Q2
lemma bT:X 13634868 ai 5:=U (F (F (G c1))) Hq
lemma Hr:a2 5768598 4:=a8 (U (I (F (G c1))) (Z C9))
lemma Tw:a5 14159286 4194612 9964674 ct 2080 2144 6 [] Av ai=true:=by decide +kernel
lemma bU:X 14159286 ai 6:=c6 (F (G j6)) (E bT (E (a4 4094 Hr) a3)) Tw
lemma bV:X 851971250 ae 6:=U (G (F (G c1))) bU
set_option maxHeartbeats 0 in
lemma Tx:a5 rh sj 545852546 df gh 0x228a1860 9 [] Aw ae=true:=by decide +kernel
lemma bW:X rh ae 9:=c6 (I (G j6)) (E Gr (E z8 (E Hn (E (a4 3071 G9) (E bV a3))))) Tx
lemma Ty:a5 ph 2453807152 52085460098 s2 2080 2080 10 [] Ax ae=true:=by decide +kernel
lemma bX:X ph ae 10:=c6 (G (G j6)) (E Hk (E bW a3)) Ty
lemma Hs:X qa an 10:=U (J (I (G c1))) bX
lemma bY:X 11998638795 an 10:=U (F (I (G c1))) Hs
lemma Ht:X re al 7:=U (I (I (G c1))) J8
lemma Q3:X lc af 7:=U (G (I (G c1))) Ht
lemma Hu:X ju an 7:=U (J (G (G c1))) Q3
lemma Hv:X 45771 an 5:=U (F (G (G c1))) Q2
lemma bZ:X 108186 an 5:=U (I (G (G c1))) Hv
lemma Hw:X 104025 an 5:=U (G (G (G c1))) Hp
lemma Tz:a5 112347 41560 70787 dq kz 0x21861 7 [] Ay an=true:=by decide +kernel
lemma cA:X 112347 an 7:=c6 (J (J j7)) (E Hv (E bZ (E Hw a3))) Tz
lemma H4:a2 ks 7:=a8 (U (J (J (J c0))) (Z t9))
lemma Hx:X pw an 7:=U (F (J (J c0))) Q3
lemma H5:a2 nd 4:=a8 (U (I (J (J c0))) (Z C8))
lemma Q4:a2 mg 4:=a8 (U (G (J (J c0))) (Z H5))
lemma Xo:a5 pv 33536 30064854016 gv 0 0 3 [] En V=true:=by decide +kernel
lemma nM:a2 pv 3:=h8 (F (J j7)) a3 Xo
lemma pA:a2 52613550129 3:=a8 (U (J (F (J c0))) (Z nM))
lemma Ua:a5 ib 285343792 53150289921 ct kz 0x22860 6 [] Az V=true:=by decide +kernel
lemma D2:a2 ib 6:=h8 (I (J j7)) (E n7 (E Q4 (E pA a3))) Ua
lemma cB:a2 mu 6:=a8 (U (F (F (J c0))) (Z D2))
lemma Wn:a5 mf 2449473536 52076481664 gv 0 0 3 [] Dm V=true:=by decide +kernel
lemma Kk:a2 mf 3:=h8 (G (J j7)) a3 Wn
lemma Ub:a5 jk qm 52076481666 ct kz 0x22860 6 [] Ba V=true:=by decide +kernel
lemma H6:a2 jk 6:=h8 (J (F j7)) (E K0 (E C9 (E Kk a3))) Ub
lemma Hy:a2 13578291 6:=a8 (U (I (F (J c0))) (Z H6))
lemma Uc:a5 jv 4194384 263169 511 0 0 3 [] Bb V=true:=by decide +kernel
lemma u0:a2 jv 3:=h8 (F (F j7)) a3 Uc
lemma cC:a2 4792338 3:=a8 (U (G (F (J c0))) (Z u0))
lemma H7:a2 nh 3:=a8 (U (J (I (J c0))) (Z v7))
lemma cD:a2 pc 3:=a8 (U (F (I (J c0))) (Z u0))
lemma Ya:a5 ee kp kn cy 32 32 8 [] Ez ae=true:=by decide +kernel
lemma pX:Y ee ae 8 []:=b6 (I (F j7)) (E Hn a3) Ya
lemma Yp:a5 ee kp kn cy 32 31 8 [cb] Fo ag=true:=by decide +kernel
lemma qZ:Y ee ag 8 [cb]:=b6 (G (F j7)) (E E5 a3) Yp
lemma Ik:X gr ah 6:=U (I (I (J c0))) m9
lemma Yz:a5 ee kp kn cy 32 33 8 [cg,cb] Fy ah=true:=by decide +kernel
lemma rL:Y ee ah 8 [cg,cb]:=b6 (J (I j7)) (E Ik a3) Yz
lemma R9:X sw aj 4:=U (G (I (J c0))) p6
lemma Zd:a5 ee kp kn cy gu 0x8e3862 8 [cj,cg,cb] Gc aj=true:=by decide +kernel
lemma rR:Y ee aj 8 [cj,cg,cb]:=b6 (F (I j7)) (E (a4 4087 K2) (E (a4 4087 Hy) (E u4 (E R9 a3)))) Zd
lemma Ze:a5 ee kp kn cy dj 0x9218628a2 8 [cj,bL,cg,cb] Gd V=true:=by decide +kernel
lemma rS:Y ee V 8 [cj,bL,cg,cb]:=b6 (I (I j7)) (E (Z H1) (E (Z K2) (E (Z n8) (E (Z cB) (E (Z Hy) (E (Z cD) a3)))))) Ze
lemma rM:Y ee V 8 [cj,cg,cb]:=b9 bL (J (G (J c0))) rR (b8 (F (G (J c0))) rS)
lemma rA:Y ee V 8 [cg,cb]:=b9 cj (F (G (G b4))) rL (b8 (I (G (J c0))) rM)
lemma pY:Y ee V 8 [cb]:=b9 cg (G (F (G b4))) qZ (b8 (G (G (J c0))) rA)
lemma pZ:Y ee V 8 []:=b9 cb (F (F (G b4))) pX (b8 (J (G (J b2))) pY)
lemma Hz:a2 ee 8:=a8 (i4 pZ)
lemma Q5:a2 ml 8:=a8 (U (J (J (F c0))) (Z Hz))
lemma D3:a2 jn 8:=a8 (U (F (J (F c0))) (Z Q5))
lemma cE:X 167813130 an 4:=U (I (J (F c0))) Lt
lemma cF:X 167813760 an 4:=U (G (J (F c0))) T8
lemma cG:X nr an 4:=U (J (F (F c0))) E3
lemma cH:X 419430425 an 4:=U (F (F (F c0))) T1
lemma cI:X en an 4:=U (I (F (F c0))) E4
lemma Ia:a2 qf 6:=a8 (U (G (F (F c0))) (Z H6))
lemma Ki:a2 qg 6:=a8 (U (J (I (F c0))) (Z D2))
lemma nZ:a2 6030807 6:=a8 (U (F (I (F c0))) (Z H6))
lemma oA:a2 26850100825 6:=a8 (U (I (I (F c0))) (Z nZ))
set_option maxHeartbeats 0 in
lemma Ue:a5 ij 2470486616 26980717699 mw md mb 12 [] Bd an=true:=by decide +kernel
lemma D4:X ij an 12:=c6 (G (I j7)) (E bD (E bE (E Hd (E bF (E bG (E bH (E bI (E bP (E bQ (E bY (E Hs (E Hu (E cA (E (a4 3583 H4) (E Hx (E (a4 3583 D3) (E (a4 3583 Q5) (E cE (E cF (E cG (E cH (E cI (E (a4 3583 Ia) (E (a4 3583 Ki) (E (a4 3583 oA) a3))))))))))))))))))))))))) Ue
lemma cJ:Y a7 bj 14 bj:=d8 d6 d9 (G (I (F c0))) (a9 (J (G (F c0))) D4)
lemma y9:X cs ap 11:=U (F (G (F c0))) y8
lemma cK:Y a7 ay 14 ay:=d8 d6 d9 (I (G (F c0))) (a9 (G (G (F c0))) y9)
lemma Ib:X ix ah 8:=U (J (J (I c0))) P8
lemma Ic:X rc ai 8:=U (F (J (I c0))) y5
lemma Uf:a5 dd fy ft bx 2080 2145 10 [] Be ai=true:=by decide +kernel
lemma cL:Y dd ai 10 []:=b6 (J (G j7)) (E y5 (E Ic a3)) Uf
lemma cM:X 1006882560 ao 8:=U (I (J (I c0))) G6
lemma Ug:a5 dd fy ft bx 2080 2145 10 [63] Bf ao=true:=by decide +kernel
lemma cN:Y dd ao 10 [63]:=b6 (F (G j7)) (E cM (E P7 a3)) Ug
lemma cO:X dy ak 9:=U (G (J (I c0))) U2
lemma cP:X 1625 ae 4:=U (J (F (I c0))) k9
lemma cQ:X nr ae 4:=U (F (F (I c0))) m0
lemma cR:X 402654744 ae 4:=U (I (F (I c0))) T2
lemma Yd:a5 el nv nl ch 32 32 9 [] Fc bk=true:=by decide +kernel
lemma qD:Y el bk 9 []:=b6 (I (G j7)) (E (a9 (I (I (I b4))) Ic) a3) Yd
lemma Yq:a5 el nv nl ch 32 32 9 [63] Fp bg=true:=by decide +kernel
lemma rB:Y el bg 9 [63]:=b6 (G (G j7)) (E (a9 (F (J (F b2))) P7) a3) Yq
set_option maxHeartbeats 0 in
lemma Yr:a5 el nv nl ch dr 0x248e38e4924924862 9 [63,bR] Fq ae=true:=by decide +kernel
lemma rC:Y el ae 9 [63,bR]:=b6 (J (J j8)) (E I9 (E (a4 3071 v5) (E G8 (E cP (E cQ (E cR (E J1 (E (a4 3071 y7) (E (a4 3071 n0) (E (a4 3071 n8) (E D8 a3))))))))))) Yr
lemma qE:Y el ae 9 [63]:=b9 bR (I (J (F b2))) rB (b8 (I (J (J c1))) rC)
lemma qF:Y el ae 9 []:=b9 63 (G (I (I b4))) qD (b8 (J (F (J c1))) qE)
lemma cS:X el ae 9:=i4 qF
lemma Id:X el ak 9:=U (G (F (I c0))) cS
lemma Uh:a5 dd fy ft bx 2080 2080 10 [63,bR] Bg ak=true:=by decide +kernel
lemma cT:Y dd ak 10 [63,bR]:=b6 (F (J j8)) (E cO (E Id a3)) Uh
lemma cU:X fe ae 4:=U (J (I (I c0))) m0
lemma Ie:a2 py 5:=a8 (U (F (I (I c0))) (Z T4))
lemma oU:a2 408946176 3:=a8 (U (I (I (I c0))) (Z H7))
lemma S3:a2 o0 5:=a8 (U (G (I (I c0))) (Z Ie))
lemma Ui:a5 px 2453709312 25906709632 df cu 0x8e58e49248a0 9 [] Bh ae=true:=by decide +kernel
lemma cV:X px ae 9:=c6 (I (J j8)) (E G5 (E z7 (E D9 (E cU (E E0 (E (a4 3071 Ie) (E (a4 3071 oU) (E (a4 3071 S3) a3)))))))) Ui
lemma cW:X 1023663936 ah 9:=U (J (G (I c0))) cV
lemma Uj:a5 dd fy ft bx 32 32 10 [63,4032,bR] Bi ah=true:=by decide +kernel
lemma cX:Y dd ah 10 [63,4032,bR]:=b6 (G (J j8)) (E cW a3) Uj
lemma If:a2 dy 9:=a8 (U (F (G (I c0))) (Z P0))
lemma H8:a2 gm 5:=a8 (U (I (G (I c0))) (Z y7))
lemma cY:a2 nj 3:=a8 (U (G (G (I c0))) (Z v7))
lemma cZ:a2 687865897 3:=a8 (U (J (J (G c0))) (Z v7))
lemma dA:a2 gw 3:=a8 (U (F (J (G c0))) (Z H7))
lemma Uk:a5 os 285376568 671158273 ct gh 0x228a2820 6 [] Bj V=true:=by decide +kernel
lemma Ig:a2 os 6:=h8 (J (F j8)) (E Hi (E n7 (E cY (E cZ (E dA a3))))) Uk
lemma Ul:a5 la 164472 72705 ct 32 32 6 [] Bk V=true:=by decide +kernel
lemma H9:a2 la 6:=h8 (F (F j8)) (E n8 a3) Ul
lemma Ih:a2 rd 6:=a8 (U (I (J (G c0))) (Z H9))
lemma Ii:a2 sd 5:=a8 (U (G (J (G c0))) (Z O9))
lemma Zj:a5 dd fy ft bx dx 0x8638e39249248a0 10 [63,4032,cj,bR] Gi an=true:=by decide +kernel
lemma rX:Y dd an 10 [63,4032,cj,bR]:=b6 (I (F j8)) (E (a4 3583 If) (E (a4 3583 v6) (E (a4 3583 v9) (E (a4 3583 Ii) (E (a4 3583 H8) (E (a4 3583 y7) (E (a4 3583 Ih) (E (a4 3583 Ig) (E (a4 3583 H9) (E Hd a3)))))))))) Zj
lemma Zk:a5 dd fy ft bx ez 0x238e39249248a0 10 [63,4032,cj,bR,co] Gj V=true:=by decide +kernel
lemma rY:Y dd V 10 [63,4032,cj,bR,co]:=b6 (G (F j8)) (E (Z If) (E (Z v6) (E (Z v9) (E (Z Ii) (E (Z H8) (E (Z y7) (E (Z Ih) (E (Z Ig) (E (Z H9) a3))))))))) Zk
lemma dB:Y dd V 10 [63,4032,cj,bR]:=b9 co (J (F (G c0))) rX (b8 (F (F (G c0))) rY)
lemma dC:Y dd V 10 [63,4032,bR]:=b9 cj (F (G (G b4))) cX (b8 (I (G (G b4))) dB)
lemma dD:Y dd V 10 [63,bR]:=b9 4032 (G (G (G b4))) cT (b8 (J (J (J c1))) dC)
lemma dE:Y dd V 10 [63]:=b9 bR (F (J (J c1))) cN (b8 (I (J (J c1))) dD)
lemma dF:Y dd V 10 []:=b9 63 (G (J (J c1))) cL (b8 (J (F (J c1))) dE)
lemma Ij:a2 dd 10:=a8 (i4 dF)
lemma Q6:a2 oc 10:=a8 (U (I (F (G c0))) (Z Ij))
lemma dG:X 27924211354 ah 9:=U (G (F (G c0))) Mb
lemma dH:a2 137313 3:=a8 (U (J (I (G c0))) (Z u0))
lemma Um:a5 170601 164456 6145 gv 32 32 4 [] Bl V=true:=by decide +kernel
lemma dI:a2 170601 4:=h8 (J (I j8)) (E dH a3) Um
lemma Un:a5 la 164472 72705 ct 2080 2209 7 [] Bm an=true:=by decide +kernel
lemma Il:X la an 7:=c6 (F (I j8)) (E Hw (E (a4 3583 dI) a3)) Un
lemma Im:X qq an 7:=U (F (I (G c0))) Il
lemma dJ:X 45097331370 ah 7:=U (I (I (G c0))) Im
lemma In:X jq al 4:=U (G (I (G c0))) q8
lemma I0:a2 kq 5:=a8 (U (J (G (G c0))) (Z P3))
lemma Uo:a5 pe 2449613056 56438639744 cy gu 0x8a28e0 8 [] Bn al=true:=by decide +kernel
lemma dK:X pe al 8:=c6 (I (I j8)) (E Ht (E In (E (a4 3967 I0) (E Q2 a3)))) Uo
lemma dL:X 62292471424 ah 8:=U (F (G (G c0))) dK
lemma dM:X gf ah 4:=U (I (G (G c0))) u4
lemma Up:a5 fz 2151850552 60140620930 bx dj 0x9258628e0 10 [] Bo ah=true:=by decide +kernel
lemma Q7:X fz ah 10:=c6 (G (I j8)) (E dG (E Ik (E dJ (E dL (E dM (E (a4 4091 D5) a3)))))) Up
abbrev Ac:=g6 a7 eb Bp az
abbrev Ta:=t4 a7 eb ei bw gh
abbrev Zn:List e4:=[⟨0,Nat.sub 0x238e5965 (d1 Ac),Ac⟩]
lemma Uq:Zn.all (Ta 14)=true:=by decide +kernel
lemma dN:Y a7 az 14 az:=E8 (J (G j8)) (E (a9 (G (G (G c0))) H2) (E (a9 (G (G (G c0))) Ib) (E (a9 (G (G (G c0))) u3) (E (a4 2043 Q6) (E (a9 (G (G (G c0))) Q7) a3))))) Uq
lemma dO:X kv al 8:=U (J (J (J c4))) u3
lemma Io:X 95703 al 8:=U (F (J (J c4))) D7
lemma dP:X kw al 6:=U (I (J (J c4))) s0
lemma Ip:X qe al 6:=U (G (J (J c4))) H3
lemma Iq:X qd al 6:=U (J (F (J c4))) H3
lemma dQ:X 91542 al 6:=U (F (F (J c4))) s0
lemma dR:X 27917289114 al 6:=U (I (F (J c4))) E7
lemma dS:X 27917393946 al 6:=U (G (F (J c4))) H3
lemma Ur:a5 mj 2147525404 30064854146 cf dj 0x8a28a28a2 9 [] Bq al=true:=by decide +kernel
lemma Ir:X mj al 9:=c6 (F (G j8)) (E dP (E Ip (E Iq (E dQ (E dR (E dS a3)))))) Ur
lemma dT:X 16106189775 al 9:=U (J (I (J c4))) Ir
lemma dU:X 6555225 ae 6:=U (F (I (J c4))) m9
lemma dV:X 6922266 ae 6:=U (I (I (J c4))) m9
lemma dW:X 6293016 ae 4:=U (G (I (J c4))) m0
lemma dX:X qk ae 4:=U (J (G (J c4))) m0
lemma dY:X 106522 ae 4:=U (F (G (J c4))) k9
lemma Us:a5 fr 4235864 2954371 ch ez 0x259249249228a0 9 [] Br ae=true:=by decide +kernel
lemma Q8:X fr ae 9:=c6 (I (G j8)) (E Lr (E dU (E dV (E dW (E dX (E dY (E O8 (E G7 (E (a4 3071 u0) a3))))))))) Us
lemma Is:X ec al 9:=U (I (G (J c4))) Q8
lemma dZ:X 28679 al 4:=U (G (G (J c4))) i2
lemma eA:X 58240 al 4:=U (J (J (F c4))) k9
lemma eB:X 11811160075 al 4:=U (F (J (F c4))) i2
set_option maxHeartbeats 0 in
lemma Ut:a5 kr 2147525468 31138600067 bx dr 0x269a69a49218618a2 11 [] Bs al=true:=by decide +kernel
lemma Q9:X kr al 11:=c6 (G (G j8)) (E dO (E Io (E dT (E Ir (E Is (E Ip (E Iq (E In (E dZ (E eA (E eB a3))))))))))) Ut
lemma eC:Y a7 aN 14 aN:=d8 d6 d9 (I (J (F c4))) (a9 (G (J (F c4))) Q9)
lemma It:a2 rz 7:=a8 (U (J (F (F c4))) (Z p4))
lemma eD:X nj ag 4:=U (F (F (F c4))) z9
lemma Iu:X lm ag 4:=U (I (F (F c4))) i2
lemma Iv:X dp ag 4:=U (G (F (F c4))) m0
lemma eL:X dt af 4:=U (J (I (F c4))) A5
lemma Uv:a5 eo ql 8723456 gv 2080 2210 7 [] Bu aq=true:=by decide +kernel
lemma z3:X eo aq 7:=c6 (J (J j9)) (E (a9 (F (I (F c4))) eL) (E (a9 (I (I (F c4))) u4) a3)) Uv
lemma Jy:X eo aw 7:=U (G (I (F c4))) z3
lemma Yf:a5 dv kf jx ch 32 33 9 [] Fe aw=true:=by decide +kernel
lemma qJ:Y dv aw 9 []:=b6 (F (J j9)) (E Jy a3) Yf
lemma Yt:a5 dv kf jx ch 32 32 9 [bL] Fs bh=true:=by decide +kernel
lemma rF:Y dv bh 9 [bL]:=b6 (I (J j9)) (E (a9 (J (G (F c4))) u3) a3) Yt
set_option maxHeartbeats 0 in
lemma Yu:a5 dv kf jx ch dr 0x238e3924924921861 9 [cj,bL] Ft ag=true:=by decide +kernel
lemma rG:Y dv ag 9 [cj,bL]:=b6 (G (J j9)) (E Hl (E (a4 4031 It) (E (a4 4031 v6) (E eD (E Lw (E Iu (E E6 (E Iv (E (a4 4031 y7) (E (a4 4031 w3) (E (a4 4031 n0) a3))))))))))) Yu
lemma qK:Y dv ag 9 [bL]:=b9 cj (F (G (F c4))) rF (b8 (I (G (F c4))) rG)
lemma qL:Y dv ag 9 []:=b9 bL (G (G (F c4))) qJ (b8 (F (F (F b2))) qK)
lemma eE:X dv ag 9:=i4 qL
lemma Iw:X ic ai 9:=U (J (J (I c4))) eE
lemma eF:X 511305600 ah 9:=U (F (J (I c4))) Iw
lemma R0:X fr ah 9:=U (I (J (I c4))) E1
lemma nK:a2 251719695 7:=a8 (U (G (J (I c4))) (Z P2))
lemma Jz:X lh ag 7:=U (J (F (I c4))) z8
lemma Xy:a5 cr es er ch 32 32 8 [] Ex ag=true:=by decide +kernel
lemma pR:Y cr ag 8 []:=b6 (J (F j9)) (E Jz a3) Xy
lemma Ym:a5 cr es er ch 32 32 8 [cg] Fl ae=true:=by decide +kernel
lemma qV:Y cr ae 8 [cg]:=b6 (F (F j9)) (E z8 a3) Ym
lemma Za:a5 cr es er ch 32 33 8 [cg,cb] Fz ah=true:=by decide +kernel
lemma rN:Y cr ah 8 [cg,cb]:=b6 (I (F j9)) (E U1 a3) Za
lemma Zf:a5 cr es er ch 2080 2145 8 [cj,cg,cb] Ge af=true:=by decide +kernel
lemma rT:Y cr af 8 [cj,cg,cb]:=b6 (G (F j9)) (E s0 (E J9 a3)) Zf
lemma I2:a2 dw 5:=a8 (U (F (F (I c4))) (Z n7))
lemma R7:a2 ep 5:=a8 (U (I (F (I c4))) (Z I2))
lemma fP:a2 lh 6:=a8 (U (G (F (I c4))) (Z D2))
lemma Jn:a2 fk 6:=a8 (U (J (I (I c4))) (Z D2))
lemma Vl:a5 rg 272761088 613501952 ji 0 0 5 [] Ck V=true:=by decide +kernel
lemma fQ:a2 rg 5:=h8 (J (I j9)) a3 Vl
lemma fR:a2 13581504 5:=a8 (U (F (I (I c4))) (Z fQ))
lemma Zg:a5 cr es er ch cu 0x8a38618a28a2 8 [cj,cg,cb,cc] Gf V=true:=by decide +kernel
lemma rU:Y cr V 8 [cj,cg,cb,cc]:=b6 (F (I j9)) (E (Z I2) (E (Z w3) (E (Z R7) (E (Z n0) (E (Z fP) (E (Z Jn) (E (Z H5) (E (Z fR) a3)))))))) Zg
lemma rO:Y cr V 8 [cj,cg,cb]:=b9 cc (F (I (G b4))) rT (b8 (I (I (I c4))) rU)
lemma qW:Y cr V 8 [cg,cb]:=b9 cj (F (G (G b4))) rN (b8 (I (G (J c0))) rO)
lemma pS:Y cr V 8 [cg]:=b9 cb (F (F (G b4))) qV (b8 (G (I (I c4))) qW)
lemma pT:Y cr V 8 []:=b9 cg (G (F (G b4))) pR (b8 (J (G (I c4))) pS)
lemma z4:a2 cr 8:=a8 (i4 pT)
lemma I3:a2 ek 8:=a8 (U (F (G (I c4))) (Z z4))
lemma Kx:a2 ms 8:=a8 (U (I (G (I c4))) (Z I3))
lemma mB:a2 qq 6:=a8 (U (G (G (I c4))) (Z H9))
lemma oP:a2 14913080 6:=a8 (U (J (J (G c4))) (Z mB))
abbrev Ad:=g6 a7 eb Bt ah
abbrev Tb:=t4 a7 eb ei bw ez
abbrev Zo:List e4:=[⟨0,Nat.sub 0x279668e4925965 (d1 Ad),Ad⟩]
lemma Uu:Zo.all (Tb 14)=true:=by decide +kernel
lemma eG:Y a7 ah 14 ah:=E8 (I (I j9)) (E H2 (E Ib (E u3 (E eF (E R0 (E (a4 4091 Q6) (E (a4 4091 nK) (E (a4 4091 Kx) (E (a4 4091 oP) a3))))))))) Uu
lemma eH:Y a7 bs 14 bs:=d8 d6 d9 (F (J (G c4))) (a9 (I (I (J b2))) E2)
lemma eI:Y a7 bp 14 bp:=d8 d6 d9 (I (J (G c4))) (a9 (F (I (I b2))) y8)
lemma eJ:Y a7 (B 3581) 14 (B 3581):=d8 d6 d9 (G (J (G c4))) (a9 (J (F (G c4))) D4)
lemma eK:Y a7 bt 14 bt:=d8 d6 d9 (F (F (G c4))) (a9 (G (J (G b7))) y9)
lemma eM:X pd aF 7:=U (I (F (G c4))) z3
lemma eN:X ma aF 7:=U (G (F (G c4))) z3
lemma Ix:X jp al 8:=U (J (I (G c4))) G5
lemma Iy:X og al 8:=U (F (I (G c4))) Ix
lemma Uw:a5 sp 50339844 68964355 ji 0 0 7 [] Bv bu=true:=by decide +kernel
lemma eO:X sp bu 7:=c6 (G (I j9)) a3 Uw
lemma eP:X 1864135 aF 7:=U (I (I (G c4))) eO
lemma eQ:X 1597824 ak 4:=U (G (I (G c4))) p6
lemma Ux:a5 qu 4194368 9178240 4095 32 32 5 [] Bw ae=true:=by decide +kernel
lemma Iz:X qu ae 5:=c6 (J (G j9)) (E Lv a3) Ux
lemma eR:X 798915 ak 5:=U (J (G (G c4))) Iz
lemma Uy:a5 nm 4202836 1922179 cy dj 0x9258a18a2 10 [] Bx aF=true:=by decide +kernel
lemma Ja:X nm aF 10:=c6 (F (G j9)) (E eM (E eN (E (a9 (F (G (G c4))) Iy) (E eP (E (a9 (I (G (G c4))) eQ) (E (a9 (I (G (G c4))) eR) a3)))))) Uy
lemma eS:X 903306560 bd 10:=U (G (G (G c4))) Ja
lemma eT:Y a7 bd 14 bd:=d8 d6 d9 (J (J (J c3))) eS
lemma eU:Y a7 aF 14 aF:=d8 d6 d9 (F (J (J c3))) Ja
lemma I1:X ku ar 8:=U (I (J (J c3))) U4
lemma Jb:X qc ak 8:=U (G (J (J c3))) I1
lemma Jc:X pl ak 9:=U (J (F (J c3))) Iw
lemma Jd:X ec ai 9:=U (F (F (J c3))) R0
lemma Je:X ec ak 9:=U (I (F (J c3))) Jd
lemma Jf:X db ak 9:=U (G (F (J c3))) K3
lemma Jg:X dv ak 9:=U (J (I (J c3))) Jc
lemma eV:X 23628087296 ae 4:=U (F (I (J c3))) Hh
lemma eW:X 5857280 ae 4:=U (I (I (J c3))) i2
lemma eX:X 13844480 ae 4:=U (G (I (J c3))) i2
lemma eY:X 53700198400 ae 4:=U (J (G (J c3))) q8
lemma R1:a2 mo 5:=a8 (U (F (G (J c3))) (Z w4))
lemma eZ:a2 19332071442 3:=a8 (U (I (G (J c3))) (Z H7))
lemma fA:a2 19327426578 3:=a8 (U (G (G (J c3))) (Z u0))
lemma fB:a2 53687091250 3:=a8 (U (J (J (F c3))) (Z u0))
lemma nY:a2 23622320150 3:=a8 (U (F (J (F c3))) (Z v7))
lemma nL:a2 90134 3:=a8 (U (I (J (F c3))) (Z u0))
set_option maxHeartbeats 0 in
lemma Uz:a5 ia 2151817268 55844618242 ch gp qz 9 [] By ae=true:=by decide +kernel
lemma Jh:X ia ae 9:=c6 (I (G j9)) (E v8 (E Mf (E eV (E eW (E eX (E eY (E y4 (E Gq (E (a4 3071 R1) (E (a4 3071 K1) (E (a4 3071 eZ) (E (a4 3071 fA) (E (a4 3071 fB) (E (a4 3071 nY) (E (a4 3071 nL) a3))))))))))))))) Uz
lemma fC:X jj ap 9:=U (G (J (F c3))) Jh
lemma Ji:X ek ap 9:=U (J (F (F c3))) E1
lemma Va:a5 ck cz cv ce 2080 2080 10 [] Bz ap=true:=by decide +kernel
lemma fD:Y ck ap 10 []:=b6 (G (G j9)) (E fC (E Ji a3)) Va
lemma R2:X dg aj 6:=U (F (F (F c3))) v8
lemma Jj:X pk aj 4:=U (I (F (F c3))) p6
lemma R3:X kh af 4:=U (G (F (F c3))) A0
lemma Vb:a5 dl qn 51548585986 dq gu 0x8a38e1 8 [] Ca aq=true:=by decide +kernel
lemma R4:X dl aq 8:=c6 (J (J k3)) (E (a9 (I (I (F c4))) R2) (E (a9 (I (I (F c4))) Jj) (E (a9 (F (I (F c4))) R3) (E (a4 2039 w4) a3)))) Vb
lemma Jk:X gc ax 8:=U (J (I (F c3))) R4
lemma Vc:a5 ck cz cv ce 32 33 10 [cl] Cb ax=true:=by decide +kernel
lemma fE:Y ck ax 10 [cl]:=b6 (F (J k3)) (E Jk a3) Vc
lemma Vd:a5 ck cz cv ce 32 33 10 [bz,cl] Cc aq=true:=by decide +kernel
lemma fF:Y ck aq 10 [bz,cl]:=b6 (I (J k3)) (E R4 a3) Vd
lemma fH:X jb bn 8:=U (F (I (F c3))) Jl
lemma Vg:a5 rp 16908644 613701633 0x3fffffffffffff 32 32 9 [] Cf bn=true:=by decide +kernel
lemma fI:X rp bn 9:=c6 (G (J k3)) (E fH a3) Vg
lemma Jm:X pj bi 9:=U (I (I (F c3))) fI
lemma Vh:a5 ck cz cv ce 32 32 10 [bL,bz,cl] Cg bi=true:=by decide +kernel
lemma fJ:Y ck bi 10 [bL,bz,cl]:=b6 (J (F k3)) (E Jm a3) Vh
lemma R5:X qt aq 7:=U (G (I (F c3))) z3
lemma Vi:a5 mt 4325684 9522176 dq 32 32 8 [] Ch aq=true:=by decide +kernel
lemma fK:X mt aq 8:=c6 (F (F k3)) (E R5 a3) Vi
lemma fL:X mt bd 8:=U (J (G (F c3))) fK
lemma Vj:a5 ck cz cv ce 32 33 10 [63,bL,bz,cl] Ci bd=true:=by decide +kernel
lemma fM:Y ck bd 10 [63,bL,bz,cl]:=b6 (I (F k3)) (E fL a3) Vj
lemma fN:X ek ah 9:=U (F (G (F c3))) Q8
lemma Vk:a5 ck cz cv ce 32 32 10 [63,4032,bL,bz,cl] Cj az=true:=by decide +kernel
lemma fO:Y ck az 10 [63,4032,bL,bz,cl]:=b6 (G (F k3)) (E (a9 (G (G (G c0))) fN) a3) Vk
lemma R6:a2 gc 7:=a8 (U (I (G (F c3))) (Z Ha))
lemma fS:X ob af 4:=U (G (G (F c3))) J3
lemma R8:X mi af 4:=U (J (J (I c3))) A3
lemma Xd:a5 gb ql 52622072832 0x7ffffff 32 32 6 [] Ec ae=true:=by decide +kernel
lemma Ku:X gb ae 6:=c6 (J (I k3)) (E T5 a3) Xd
lemma Kv:X gb af 6:=U (F (J (I c3))) Ku
lemma oN:X 57996217728 ak 6:=U (I (J (I c3))) Kv
lemma oO:X 55848422656 af 6:=U (G (J (I c3))) oN
set_option maxHeartbeats 0 in
lemma Vm:a5 ck cz cv ce ez 0x249239659618a2 10 [63,4032,cj,bL,bz,cl] Cl af=true:=by decide +kernel
lemma fT:Y ck af 10 [63,4032,cj,bL,bz,cl]:=b6 (F (I k3)) (E (a4 2047 R6) (E (a4 2047 t9) (E (a4 2047 I3) (E fS (E R8 (E R3 (E oO (E (a4 2047 I0) (E (a4 2047 D5) a3))))))))) Vm
lemma fU:Y ck af 10 [63,4032,bL,bz,cl]:=b9 cj (J (F (I c3))) fO (b8 (F (F (I c3))) fT)
lemma fV:Y ck af 10 [63,bL,bz,cl]:=b9 4032 (I (F (I c3))) fM (b8 (G (F (I c3))) fU)
lemma fW:Y ck af 10 [bL,bz,cl]:=b9 63 (J (I (I c3))) fJ (b8 (F (I (I c3))) fV)
lemma fX:Y ck af 10 [bz,cl]:=b9 bL (I (I (I c3))) fF (b8 (G (I (I c3))) fW)
lemma fY:Y ck af 10 [cl]:=b9 bz (J (G (I c3))) fE (b8 (F (G (I c3))) fX)
lemma Vn:a5 ck cz cv ce 2080 2145 10 [cl,cc] Cm al=true:=by decide +kernel
lemma fZ:Y ck al 10 [cl,cc]:=b6 (I (I k3)) (E Ix (E Iy a3)) Vn
lemma gA:X ek ae 9:=U (I (G (I c3))) Ji
lemma Vo:a5 ck cz cv ce 2080 2080 10 [cd,cl,cc] Cn ae=true:=by decide +kernel
lemma gB:Y ck ae 10 [cd,cl,cc]:=b6 (G (I k3)) (E Jh (E gA a3)) Vo
lemma gC:a2 5857302 5:=a8 (U (G (G (I c3))) (Z w4))
lemma Jo:a2 gr 5:=a8 (U (J (J (G c3))) (Z I2))
set_option maxHeartbeats 0 in
lemma Vp:a5 ck cz cv ce dc 0x24924965863 10 [cd,cl,cb,cc] Co aj=true:=by decide +kernel
lemma gD:Y ck aj 10 [cd,cl,cb,cc]:=b6 (J (G k3)) (E R2 (E (a4 4087 I3) (E R9 (E Jj (E (a4 4087 gC) (E (a4 4087 Jo) (E (a4 4087 w4) a3))))))) Vp
lemma gE:X og ah 8:=U (F (J (G c3))) I1
lemma Vq:a5 ck cz cv ce 32 33 10 [bL,cd,cl,cb,cc] Cp ah=true:=by decide +kernel
lemma gH:Y ck ah 10 [bL,cd,cl,cb,cc]:=b6 (F (G k3)) (E gE a3) Vq
lemma gI:X jp ar 8:=U (I (J (G c3))) u3
lemma Vr:a5 ck cz cv ce 32 33 10 [cj,bL,cd,cl,cb,cc] Cq ar=true:=by decide +kernel
lemma gJ:Y ck ar 10 [cj,bL,cd,cl,cb,cc]:=b6 (I (G k3)) (E gI a3) Vr
lemma S0:a2 mm 7:=a8 (U (G (J (G c3))) (Z H4))
lemma Jp:a2 rx 7:=a8 (U (J (F (G c3))) (Z S0))
lemma I4:a2 jr 5:=a8 (U (F (F (G c3))) (Z w1))
lemma Vs:a5 fh si rm ch dj 0x9218a28a0 8 [] Cr V=true:=by decide +kernel
lemma I5:a2 fh 8:=h8 (G (G k3)) (E Jp (E I2 (E I4 (E w1 (E Jn (E H7 a3)))))) Vs
lemma Jq:a2 jj 8:=a8 (U (I (F (G c3))) (Z I5))
lemma gK:a2 ia 8:=a8 (U (G (F (G c3))) (Z Jq))
lemma gM:a2 40802344998 5:=a8 (U (J (I (G c3))) (Z K1))
lemma gN:a2 sx 5:=a8 (U (F (I (G c3))) (Z P6))
lemma gO:a2 91542 5:=a8 (U (I (I (G c3))) (Z p5))
lemma gP:a2 40802191782 5:=a8 (U (G (I (G c3))) (Z p5))
lemma gQ:a2 kw 5:=a8 (U (J (G (G c3))) (Z p5))
abbrev Sx:=g6 ck cz Cs V
abbrev Tc:=t4 ck cz cv ce ea
abbrev O2:=l8 ce ea qi 10 [cj,bL,bz,cd,cl,cb,cc] ck Sx
abbrev C5:=O2.flatMap (fun s=>k8 ck ce ea 9 (true,s))
abbrev B9:=B7 ck cz cv ce ea 9
set_option maxHeartbeats 0 in
lemma Ro:(C5.take 58).all (B9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rp:((C5.drop 58).take 5).all (B9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rq:((C5.drop 63).take 23).all (B9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rr:(C5.drop 86).all (B9)=true:=by decide +kernel
lemma Ss:C5.all (B9)=true:=A4 Ro (g7 Rp (g7 Rq Rr))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:O2.all (Tc 10)=true:=E9 ck cz cv ce ea 7 O2 (by decide +kernel) Ss
lemma gR:Y ck V 10 [cj,bL,bz,cd,cl,cb,cc]:=b6 (J (J k4)) (E (Z t9) (E (Z R6) (E (Z gK) (E (Z I3) (E (Z Jq) (E (Z D5) (E (Z Jo) (E (Z K1) (E (Z gM) (E (Z I0) (E (Z gN) (E (Z gO) (E (Z w4) (E (Z R1) (E (Z gP) (E (Z gQ) (E (Z Hr) a3))))))))))))))))) Vt
lemma gS:Y ck V 10 [cj,bL,cd,cl,cb,cc]:=b9 bz (F (G (G c3))) gJ (b8 (I (G (G c3))) gR)
lemma gT:Y ck V 10 [bL,cd,cl,cb,cc]:=b9 cj (F (G (G b4))) gH (b8 (G (G (G c3))) gS)
lemma gU:Y ck V 10 [cd,cl,cb,cc]:=b9 bL (J (G (J c0))) gD (b8 (J (J (J c5))) gT)
lemma gV:Y ck V 10 [cd,cl,cc]:=b9 cb (F (F (G b4))) gB (b8 (F (J (J c5))) gU)
lemma gW:Y ck V 10 [cl,cc]:=b9 cd (G (I (G b4))) fZ (b8 (I (J (J c5))) gV)
lemma gX:Y ck V 10 [cl]:=b9 cc (F (I (G b4))) fY (b8 (G (J (J c5))) gW)
lemma gY:Y ck V 10 []:=b9 cl (J (F (J c5))) fD (b8 (F (F (J c5))) gX)
lemma Jr:a2 ck 10:=a8 (i4 gY)
abbrev Ae:=g6 a7 eb Ct ak
abbrev Td:=t4 a7 eb ei bw cu
abbrev Zp:List e4:=[⟨0,Nat.sub 0x8e4924924925 (d1 Ae),Ae⟩]
lemma Vu:Zp.all (Td 14)=true:=by decide +kernel
lemma gZ:Y a7 ak 14 ak:=E8 (F (J k4)) (E Jb (E (a4 4093 y6) (E Jc (E Je (E Id (E Jf (E Jg (E (a4 4093 Jr) a3)))))))) Vu
lemma hB:Y a7 au 14 au:=d8 d6 d9 (I (F (J c5))) (a9 (F (F (G b7))) E2)
lemma hC:X 872631552 ay 7:=U (G (F (J c5))) R5
lemma hE:X jb ay 8:=U (J (I (J c5))) R4
lemma hH:a2 mr 3:=a8 (U (F (I (J c5))) (Z Ho))
lemma Vv:a5 qv 139300 9977858 et 32 33 5 [] Cu aq=true:=by decide +kernel
lemma Js:X qv aq 5:=c6 (I (J k4)) (E (a4 2039 hH) a3) Vv
lemma hI:X 22548579669 bc 5:=U (I (I (J c5))) Js
set_option maxHeartbeats 0 in
lemma Vw:a5 mq 285213012 22615688193 dq 32 34 8 [] Cv bc=true:=by decide +kernel
lemma Jt:X mq bc 8:=c6 (G (J k4)) (E hI a3) Vw
lemma hJ:X 187478720 bf 8:=U (G (I (J c5))) Jt
lemma hO:X 352408917 ay 8:=U (J (G (J c5))) hJ
lemma hQ:X 87381 ay 5:=U (F (G (J c5))) Js
set_option maxHeartbeats 0 in
lemma Vx:a5 dy nx np cf dc 0x24924961862 10 [] Cw ay=true:=by decide +kernel
lemma hU:X dy ay 10:=c6 (J (F k4)) (E hC (E hE (E hO (E (a9 (G (G (F c0))) Ju) (E (a4 3835 S1) (E hQ (E (a4 3835 P6) a3))))))) Vx
lemma S2:X db bf 10:=U (I (G (J c5))) hU
lemma Jv:X db aw 10:=U (G (G (J c5))) S2
lemma hV:Y a7 aw 14 aw:=d8 d6 d9 (J (J (F c5))) Jv
lemma hW:X kv ar 8:=U (F (J (F c5))) O6
lemma hX:X ly ap 6:=U (I (J (F c5))) J9
lemma hY:X jo ap 6:=U (G (J (F c5))) He
lemma hZ:X 7516192775 ap 4:=U (J (F (F c5))) f3
lemma iA:X jq ap 4:=U (F (F (F c5))) f3
lemma iB:a2 637534246 3:=a8 (U (I (F (F c5))) (Z u0))
lemma iC:a2 6543114246 3:=a8 (U (G (F (F c5))) (Z iB))
lemma iD:a2 6543114624 3:=a8 (U (J (I (F c5))) (Z v7))
lemma oR:a2 lx 5:=a8 (U (F (I (F c5))) (Z K0))
lemma oS:a2 ja 5:=a8 (U (I (I (F c5))) (Z K0))
lemma oT:a2 23991418902 5:=a8 (U (G (I (F c5))) (Z oS))
lemma Vy:a5 ik 2466251092 22615688323 cf dx 0x9249a69658e3861 10 [] Cx bc=true:=by decide +kernel
lemma Jw:X ik bc 10:=c6 (F (F k4)) (E Jt (E (a9 (J (G (F c5))) hW) (E (a9 (F (G (F c5))) hX) (E (a9 (F (G (F c5))) hY) (E (a9 (F (G (F c5))) hZ) (E (a9 (F (G (F c5))) iA) (E (a4 3807 iC) (E (a4 3807 iD) (E (a4 3807 oR) (E (a4 3807 oT) a3)))))))))) Vy
lemma Jx:X db br 10:=U (I (G (F c5))) Jw
lemma iE:Y a7 br 14 br:=d8 d6 d9 (G (G (F c5))) Jx
lemma iF:X ma aw 7:=U (J (J (I c5))) z3
set_option maxHeartbeats 0 in
lemma Vz:a5 cr es er ch dj 0x9259628a2 10 [] Cy aw=true:=by decide +kernel
lemma iG:X cr aw 10:=c6 (I (F k4)) (E iF (E Jy (E (a9 (F (J (I c5))) Jz) (E (a9 (F (J (I c5))) Iu) (E (a9 (F (J (I c5))) Iv) (E (a4 4023 w3) a3)))))) Vz
lemma Ka:X ek bv 10:=U (I (J (I c5))) iG
lemma iH:Y a7 bv 14 bv:=d8 d6 d9 (G (J (I c5))) Ka
lemma iI:X ms aq 10:=U (J (F (I c5))) Ka
lemma iJ:Y a7 aq 14 aq:=d8 d6 d9 (F (F (I c5))) iI
lemma iK:Y a7 bf 14 bf:=d8 d6 d9 (I (F (I c5))) S2
lemma iL:X fx bj 7:=U (G (F (I c5))) Kc
lemma Wb:a5 oy 289439744 204820480 ji 32 32 8 [] Da bj=true:=by decide +kernel
lemma Ke:X oy bj 8:=c6 (G (F k4)) (E iL a3) Wb
lemma iM:X 28998217728 au 8:=U (J (I (I c5))) Ke
lemma iN:X 26850203200 au 8:=U (F (I (I c5))) Ke
lemma Wd:a5 83886405 16777540 67108865 255 0 0 4 [] Dc ai=true:=by decide +kernel
lemma iQ:X 83886405 ai 4:=c6 (J (I k4)) a3 Wd
lemma We:a5 83906885 16777540 67129345 65535 32 32 5 [] Dd ai=true:=by decide +kernel
lemma iR:X 83906885 ai 5:=c6 (F (I k4)) (E iQ a3) We
lemma iS:X 306783360 aj 5:=U (I (I (I c5))) iR
lemma Wf:a5 sf 322969600 856064 et 32 32 5 [] De ae=true:=by decide +kernel
lemma iT:X sf ae 5:=c6 (I (I k4)) (E E0 a3) Wf
lemma Wg:a5 pd 8272 70787 gv 0 0 5 [] Df ai=true:=by decide +kernel
lemma iU:X pd ai 5:=c6 (G (I k4)) a3 Wg
lemma iV:X ma ae 5:=U (G (I (I c5))) iU
lemma iW:X 1597446 ai 4:=U (J (G (I c5))) u4
lemma Wh:a5 6123543 4202516 1921027 ji 2080 2209 6 [] Dg ai=true:=by decide +kernel
lemma iX:X 6123543 ai 6:=c6 (J (G k4)) (E iW (E (a4 4094 cC) a3)) Wh
lemma iY:X 27269632000 ae 6:=U (F (G (I c5))) iX
lemma oQ:X 18258138176 aj 5:=U (I (G (I c5))) Iz
lemma Wi:a5 cw fa ev bx dm 0x9a59649659668a28a3 11 [] Dh au=true:=by decide +kernel
lemma iZ:Y cw au 11 []:=b6 (F (G k4)) (E Kd (E iM (E iN (E Kf (E (a9 (I (I (F b4))) p6) (E (a9 (I (I (F b4))) iS) (E (a9 (F (F (G b7))) iT) (E (a9 (F (F (G b7))) iV) (E (a9 (F (F (G b7))) iY) (E (a4 3063 S3) (E (a9 (I (I (F b4))) oQ) (E (a9 (F (F (G b7))) m0) a3)))))))))))) Wi
lemma Wj:a5 cw fa ev bx 32 32 11 [cb] Di br=true:=by decide +kernel
lemma jA:Y cw br 11 [cb]:=b6 (I (G k4)) (E Jx a3) Wj
lemma Wk:a5 cw fa ev bx 32 32 11 [co,cb] Dj bf=true:=by decide +kernel
lemma jB:Y cw bf 11 [co,cb]:=b6 (G (G k4)) (E S2 a3) Wk
lemma Wl:a5 cw fa ev bx 32 32 11 [cd,co,cb] Dk aw=true:=by decide +kernel
lemma jC:Y cw aw 11 [cd,co,cb]:=b6 (J (J k5)) (E Jv a3) Wl
lemma jD:X ed aj 8:=U (G (G (I c5))) I1
lemma jE:X kt aj 6:=U (J (J (G c5))) R2
lemma jF:a2 29451093696 8:=a8 (U (F (J (G c5))) (Z z4))
lemma jG:X dp aj 4:=U (I (J (G c5))) k9
lemma jH:X 18258068544 aj 4:=U (G (J (G c5))) p6
lemma jI:X qj aj 4:=U (J (F (G c5))) P5
lemma jJ:X 25776096768 aj 4:=U (F (F (G c5))) p6
lemma Wm:a5 fe 2453667840 17180393472 255 0 0 4 [] Dl ar=true:=by decide +kernel
lemma Kg:X fe ar 4:=c6 (F (J k5)) a3 Wm
lemma jK:X ig aj 4:=U (I (F (G c5))) Kg
lemma jL:X 25776193536 aj 4:=U (G (F (G c5))) p6
lemma jM:X fe aj 4:=U (J (I (G c5))) Kg
lemma Kh:a2 fw 5:=a8 (U (F (I (G c5))) (Z n7))
lemma Wo:a5 pf 2466250816 53150223488 ct 2080 2209 6 [] Dn af=true:=by decide +kernel
lemma jN:X pf af 6:=c6 (I (J k5)) (E (a4 2047 Kj) (E (a4 2047 Kk) a3)) Wo
lemma jO:X 11998638080 aj 6:=U (I (I (G c5))) jN
abbrev Sy:=g6 cw fa Do aj
abbrev Te:=t4 cw fa ev bx di
abbrev O3:=l8 bx di nz 11 [cg,cd,co,cb] cw Sy
abbrev p3:=O3.flatMap (fun s=>k8 cw bx di 10 (true,s))
abbrev p0:=B7 cw fa ev bx di 10
set_option maxHeartbeats 0 in
lemma Rs:(p3.take 1).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rt:((p3.drop 1).take 2).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ru:((p3.drop 3).take 3).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rv:((p3.drop 6).take 1).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rw:((p3.drop 7).take 9).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rx:((p3.drop 16).take 1).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ry:((p3.drop 17).take 7).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rz:((p3.drop 24).take 8).all (p0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sa:(p3.drop 32).all (p0)=true:=by decide +kernel
lemma Su:p3.all (p0)=true:=A4 Rs (g7 Rt (g7 Ru (g7 Rv (g7 Rw (g7 Rx (g7 Ry (g7 Rz Sa)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:O3.all (Te 11)=true:=E9 cw fa ev bx di 8 O3 (by decide +kernel) Su
lemma jP:Y cw aj 11 [cg,cd,co,cb]:=b6 (G (J k5)) (E jD (E Gt (E jE (E (a4 4087 Jp) (E (a4 4087 It) (E (a4 4087 jF) (E R9 (E p6 (E Kb (E jG (E jH (E jI (E jJ (E jK (E P5 (E jL (E jM (E (a4 4087 S3) (E (a4 4087 Kh) (E (a4 4087 J4) (E (a4 4087 Ki) (E (a4 4087 Ia) (E jO a3))))))))))))))))))))))) Wp
lemma jQ:Y cw aj 11 [cd,co,cb]:=b9 cg (G (I (G c5))) jC (b8 (J (G (G c5))) jP)
lemma jR:Y cw aj 11 [co,cb]:=b9 cd (F (G (G c5))) jB (b8 (I (G (G c5))) jQ)
lemma jS:Y cw aj 11 [cb]:=b9 co (G (G (G c5))) jA (b8 (J (J (J c2))) jR)
lemma jT:Y cw aj 11 []:=b9 cb (F (J (J c2))) iZ (b8 (J (G (J b2))) jS)
lemma Kl:X cw aj 11:=i4 jT
lemma jU:Y a7 aj 14 aj:=d8 d6 d9 (I (J (J c2))) Kl
lemma D6:X jm ar 11:=U (G (J (J c2))) Kl
lemma jV:Y a7 (B 3039) 14 (B 3039):=d8 d6 d9 (J (F (J c2))) (a9 (F (F (J c2))) D6)
lemma jW:Y a7 (B 3999) 14 (B 3999):=d8 d6 d9 (I (F (J c2))) (a9 (G (F (J c2))) D6)
lemma jX:Y a7 (B 3551) 14 (B 3551):=d8 d6 d9 (J (I (J c2))) (a9 (F (I (J c2))) D6)
lemma jY:Y a7 bc 14 bc:=d8 d6 d9 (I (I (J c2))) Jw
lemma Km:X pu ax 7:=U (G (I (J c2))) R5
lemma jZ:X 37580963875 af 4:=U (J (G (J c2))) q8
lemma Kn:a2 pt 5:=a8 (U (F (G (J c2))) (Z D5))
set_option maxHeartbeats 0 in
lemma Wq:a5 ic qp 39728470147 ch dc 0x24925962862 10 [] Dp ax=true:=by decide +kernel
lemma kA:X ic ax 10:=c6 (J (F k5)) (E Km (E Jk (E (a9 (I (G (J c2))) Hm) (E (a9 (I (G (J c2))) R8) (E (a9 (I (G (J c2))) jZ) (E (a4 2015 I0) (E (a4 2015 Kn) a3))))))) Wq
lemma Wr:a5 pm qp 39738693763 cq 32 32 11 [] Dq ax=true:=by decide +kernel
lemma kB:X pm ax 11:=c6 (F (F k5)) (E kA a3) Wr
lemma kC:Y a7 ax 14 ax:=d8 d6 d9 (G (G (J c2))) kB
lemma kD:Y a7 (B 3935) 14 (B 3935):=d8 d6 d9 (J (J (F c2))) (a9 (F (J (F c2))) D6)
lemma kE:Y a7 ar 14 ar:=d8 d6 d9 (I (J (F c2))) D6
lemma Ko:X rf ai 8:=U (G (J (F c2))) D1
lemma kF:X 922972215 ai 9:=U (J (F (F c2))) S4
lemma S5:X 1365 ai 4:=U (F (F (F c2))) A0
lemma Kp:X mr ai 4:=U (I (F (F c2))) S5
lemma kG:X jt ai 4:=U (G (F (F c2))) S5
lemma kH:X 352321557 ai 4:=U (J (I (F c2))) A0
lemma Xu:a5 cs ke jz dh dc oa 11 [] Et bo=true:=by decide +kernel
lemma pI:Y cs bo 11 []:=b6 (I (F k5)) (E (a9 (F (I (F c2))) y5) (E (a9 (F (I (F c2))) kF) (E (a4 4030 y6) (E (a4 4030 P1) (E (a4 4030 D0) (E (a9 (F (I (F c2))) A0) (E (a9 (I (I (F c2))) E5) a3))))))) Xu
lemma Yj:a5 cs ke jz dh dc oa 11 [cg] Fi bq=true:=by decide +kernel
lemma qR:Y cs bq 11 [cg]:=b6 (G (F k5)) (E (a9 (G (I (F c2))) Ko) (E (a9 (G (I (F c2))) S4) (E (a4 3966 y6) (E (a9 (G (I (F c2))) K3) (E (a4 3966 D0) (E (a9 (G (I (F c2))) Kp) (E (a9 (J (G (F c2))) Io) a3))))))) Yj
set_option maxHeartbeats 0 in
lemma Yk:a5 cs ke jz dh gp qy 11 [cg,cd] Fj ai=true:=by decide +kernel
lemma qS:Y cs ai 11 [cg,cd]:=b6 (J (I k5)) (E Ko (E y5 (E (a4 4094 y6) (E K3 (E (a4 4094 P1) (E (a4 4094 D0) (E Kp (E kG (E Kq (E A0 (E S5 (E kH (E (a4 4094 p5) (E (a4 4094 S1) (E Hq a3))))))))))))))) Yk
lemma pJ:Y cs ai 11 [cg]:=b9 cd (F (G (F c2))) qR (b8 (I (G (F c2))) qS)
lemma pK:Y cs ai 11 []:=b9 cg (G (G (F c2))) pI (b8 (J (G (I c4))) pJ)
lemma I6:X cs ai 11:=i4 pK
lemma kI:Y a7 bk 14 bk:=d8 d6 d9 (J (J (I c2))) (a9 (I (I (I b4))) I6)
lemma kJ:Y a7 bo 14 bo:=d8 d6 d9 (F (J (I c2))) (a9 (I (I (F c2))) y8)
lemma kK:Y a7 (B 3582) 14 (B 3582):=d8 d6 d9 (I (J (I c2))) (a9 (G (J (I c2))) D4)
lemma kL:Y a7 bn 14 bn:=d8 d6 d9 (J (F (I c2))) (a9 (F (F (I c2))) y9)
lemma kM:Y a7 bi 14 bi:=d8 d6 d9 (I (F (I c2))) (a9 (G (F (I c2))) I6)
lemma kN:Y a7 bq 14 bq:=d8 d6 d9 (J (I (I c2))) (a9 (J (G (F c2))) Q9)
lemma kO:Y a7 ai 14 ai:=d8 d6 d9 (F (I (I c2))) I6
lemma kP:Y a7 bg 14 bg:=d8 d6 d9 (I (I (I c2))) (a9 (J (J (F b2))) E2)
lemma kQ:Y a7 be 14 be:=d8 d6 d9 (G (I (I c2))) (a9 (J (I (I b2))) y8)
lemma kR:Y a7 (B 3567) 14 (B 3567):=d8 d6 d9 (J (G (I c2))) (a9 (F (G (I c2))) D4)
lemma kS:Y a7 bu 14 bu:=d8 d6 d9 (I (G (I c2))) (a9 (G (G (I c2))) y9)
lemma S6:X cs ao 11:=U (J (J (G c2))) I6
lemma kT:Y a7 (B 2031) 14 (B 2031):=d8 d6 d9 (F (J (G c2))) (a9 (I (J (G c2))) S6)
lemma kU:Y a7 (B 3951) 14 (B 3951):=d8 d6 d9 (G (J (G c2))) (a9 (J (F (G c2))) S6)
lemma kV:Y a7 ao 14 ao:=d8 d6 d9 (F (F (G c2))) S6
lemma kW:Y a7 ae 14 ae:=d8 d6 d9 (I (F (G c2))) E2
lemma kX:Y a7 ag 14 ag:=d8 d6 d9 (G (F (G c2))) y8
lemma kY:Y a7 an 14 an:=d8 d6 d9 (J (I (G c2))) D4
lemma kZ:Y a7 ap 14 ap:=d8 d6 d9 (F (I (G c2))) y9
lemma Ws:a5 cp eh eg bx 2080 2145 10 [] Dr aj=true:=by decide +kernel
lemma lA:Y cp aj 10 []:=b6 (F (I k5)) (E O7 (E G6 a3)) Ws
lemma Wt:a5 cp eh eg bx 32 32 10 [bL] Ds ao=true:=by decide +kernel
lemma lB:Y cp ao 10 [bL]:=b6 (I (I k5)) (E Kr a3) Wt
lemma Wu:a5 cp eh eg bx 2080 2080 10 [bL,bR] Dt ak=true:=by decide +kernel
lemma lC:Y cp ak 10 [bL,bR]:=b6 (G (I k5)) (E Jf (E Jg a3)) Wu
lemma Wv:a5 cp eh eg bx 2080 2145 10 [4032,bL,bR] Du ah=true:=by decide +kernel
lemma lD:Y cp ah 10 [4032,bL,bR]:=b6 (J (G k5)) (E H2 (E u3 a3)) Wv
lemma oF:a2 53435436145 6:=a8 (U (I (I (G c2))) (Z H6))
lemma Ky:a2 rb 6:=a8 (U (G (I (G c2))) (Z oF))
set_option maxHeartbeats 0 in
lemma Zh:a5 cp eh eg bx ss sr 10 [4032,cj,bL,bR] Gg af=true:=by decide +kernel
lemma rV:Y cp af 10 [4032,cj,bL,bR]:=b6 (F (G k5)) (E (a4 2047 H0) (E (a4 2047 v6) (E (a4 2047 I5) (E (a4 2047 z4) (E (a4 2047 I4) (E (a4 2047 H8) (E (a4 2047 w1) (E (a4 2047 R7) (E (a4 2047 w3) (E (a4 2047 n0) (E (a4 2047 Ky) (E s0 (E A5 (E J9 a3)))))))))))))) Zh
lemma Zi:a5 cp eh eg bx dr 0x239249249248618a0 10 [4032,cj,bL,bR,cc] Gh V=true:=by decide +kernel
lemma rW:Y cp V 10 [4032,cj,bL,bR,cc]:=b6 (I (G k5)) (E (Z H0) (E (Z v6) (E (Z I5) (E (Z z4) (E (Z I4) (E (Z H8) (E (Z w1) (E (Z R7) (E (Z w3) (E (Z n0) (E (Z Ky) a3))))))))))) Zi
lemma lE:Y cp V 10 [4032,cj,bL,bR]:=b9 cc (F (I (G b4))) rV (b8 (J (G (G c2))) rW)
lemma lF:Y cp V 10 [4032,bL,bR]:=b9 cj (F (G (G b4))) lD (b8 (F (G (G c2))) lE)
lemma lG:Y cp V 10 [bL,bR]:=b9 4032 (G (G (G b4))) lC (b8 (I (G (G c2))) lF)
lemma lH:Y cp V 10 [bL]:=b9 bR (F (J (J c1))) lB (b8 (G (J (F b2))) lG)
lemma lI:Y cp V 10 []:=b9 bL (J (G (J c0))) lA (b8 (F (F (F b2))) lH)
lemma lJ:a2 cp 10:=a8 (i4 lI)
lemma Ww:a5 da fg eu cq 32 34 10 [] Dv ax=true:=by decide +kernel
lemma lK:Y da ax 10 []:=b6 (G (G k5)) (E Km a3) Ww
lemma Wx:a5 da fg eu cq 32 32 10 [bz] Dw bi=true:=by decide +kernel
lemma lL:Y da bi 10 [bz]:=b6 (J (J j2)) (E Jm a3) Wx
lemma Wy:a5 da fg eu cq 32 34 10 [63,bz] Dx aq=true:=by decide +kernel
lemma lM:Y da aq 10 [63,bz]:=b6 (F (J j2)) (E z3 a3) Wy
lemma Ks:X pp ak 8:=U (G (G (G c2))) Jb
lemma Wz:a5 da fg eu cq 32 33 10 [63,bL,bz] Dy bd=true:=by decide +kernel
lemma lN:Y da bd 10 [63,bL,bz]:=b6 (I (J j2)) (E (a9 (e6 (J (J d3))) Ks) a3) Wz
lemma lP:X dl az 8:=U (d0 (J (J d3))) Kt
lemma Xc:a5 da fg eu cq 32 33 10 [63,4032,bL,bz] Eb az=true:=by decide +kernel
lemma lQ:Y da az 10 [63,4032,bL,bz]:=b6 (G (J j2)) (E lP a3) Xc
lemma lR:X 37590141155 af 6:=U (e6 (F (J d3))) Ku
set_option maxHeartbeats 0 in
lemma Xe:a5 da fg eu cq dx 0x9249238e49658a2 10 [63,4032,cj,bL,bz] Ed af=true:=by decide +kernel
lemma lS:Y da af 10 [63,4032,cj,bL,bz]:=b6 (J (F j2)) (E (a4 2047 t9) (E Q3 (E R8 (E R3 (E (a4 2047 n8) (E lR (E Kv (E (a4 2047 K2) (E (a4 2047 Kn) (E (a4 2047 H1) a3)))))))))) Xe
lemma lT:Y da af 10 [63,4032,bL,bz]:=b9 cj (J (F (I c3))) lQ (b8 (e6 (d0 (F (J d3)))) lS)
lemma lU:Y da af 10 [63,bL,bz]:=b9 4032 (I (F (I c3))) lN (b8 (d0 (d0 (F (J d3)))) lT)
lemma lV:Y da af 10 [63,bz]:=b9 bL (I (I (I c3))) lM (b8 (e6 (I (J d3))) lU)
lemma lW:Y da af 10 [bz]:=b9 63 (J (I (I c3))) lL (b8 (e6 (d0 (I (J d3)))) lV)
lemma lX:Y da af 10 []:=b9 bz (J (G (I c3))) lK (b8 (d0 (d0 (I (J d3)))) lW)
lemma lY:X da af 10:=i4 lX
lemma oB:X cs af 11:=U (e6 (G (J d3))) y9
lemma lZ:Y a7 af 14 af:=d8 d6 d9 (e6 (d0 (G (J d3)))) oB
lemma mA:Y a7 al 14 al:=d8 d6 d9 (d0 (d0 (G (J d3)))) Q9
lemma mC:a2 64340627195 10:=a8 (U (e6 (J (F d3))) (Z lJ))
lemma Xf:a5 cn dk de ca 2080 2210 11 [] Ee ar=true:=by decide +kernel
lemma mD:Y cn ar 11 []:=b6 (F (F j2)) (E I1 (E O6 a3)) Xf
lemma mE:X fz ai 10:=U (d0 (J (F d3))) Q7
lemma Xg:a5 cn dk de ca 2080 2081 11 [bz] Ef ai=true:=by decide +kernel
lemma mF:Y cn ai 11 [bz]:=b6 (I (F j2)) (E Jd (E mE a3)) Xg
lemma Xh:a5 cn dk de ca 2080 2210 11 [63,bz] Eg aj=true:=by decide +kernel
lemma mG:Y cn aj 11 [63,bz]:=b6 (G (F j2)) (E O7 (E G6 a3)) Xh
lemma Xi:a5 cn dk de ca 2080 2146 11 [63,bL,bz] Eh ak=true:=by decide +kernel
lemma mH:Y cn ak 11 [63,bL,bz]:=b6 (J (I j2)) (E Ks (E Je a3)) Xi
lemma Xj:a5 cn dk de ca 2080 2081 11 [63,4032,bL,bz] Ei ah=true:=by decide +kernel
lemma mI:Y cn ah 11 [63,4032,bL,bz]:=b6 (F (I j2)) (E R0 (E Q7 a3)) Xj
lemma Xk:a5 pg qn 52622594051 cy 32 32 8 [] Ej af=true:=by decide +kernel
lemma mJ:X pg af 8:=c6 (I (I j2)) (E (a4 2047 t9) a3) Xk
lemma mK:X 28998217755 an 8:=U (e6 (F (F d3))) mJ
lemma mL:X qk an 4:=U (e6 (d0 (F (F d3)))) A3
lemma mM:X lz an 4:=U (d0 (d0 (F (F d3)))) i2
lemma Xl:a5 qs 4366904 11078786 cf 2080 2275 8 [] Ek an=true:=by decide +kernel
lemma Kw:X qs an 8:=c6 (G (I j2)) (E mL (E mM a3)) Xl
lemma mN:X 62277267130 an 8:=U (e6 (I (F d3))) Kw
lemma Xm:a5 cn dk de ca dc 0x228a28e38e3 11 [63,4032,cj,bL,bz] El an=true:=by decide +kernel
lemma mO:Y cn an 11 [63,4032,cj,bL,bz]:=b6 (J (G j2)) (E Hx (E Im (E Il (E Hu (E mK (E mN (E Kw a3))))))) Xm
lemma Xn:a5 cn dk de ca 32 32 11 [63,4032,cj,bL,bz,co] Em af=true:=by decide +kernel
lemma mP:Y cn af 11 [63,4032,cj,bL,bz,co]:=b6 (F (G j2)) (E lY a3) Xn
lemma I7:a2 fr 8:=a8 (U (e6 (d0 (I (F d3)))) (Z z4))
lemma mQ:a2 ec 8:=a8 (U (d0 (d0 (I (F d3)))) (Z I7))
lemma mR:a2 45097159338 5:=a8 (U (e6 (G (F d3))) (Z T4))
lemma mS:a2 44023417449 4:=a8 (U (e6 (d0 (G (F d3)))) (Z Q4))
lemma mT:a2 27917395584 4:=a8 (U (d0 (d0 (G (F d3)))) (Z Q4))
lemma mU:a2 44023585344 4:=a8 (U (e6 (J (I d3))) (Z C8))
lemma mV:a2 6817434 4:=a8 (U (d0 (J (I d3))) (Z C9))
lemma mW:a2 10750569 4:=a8 (U (e6 (F (I d3))) (Z C8))
lemma mX:a2 10918464 4:=a8 (U (e6 (d0 (F (I d3)))) (Z C8))
lemma mY:a2 37581107235 4:=a8 (U (d0 (d0 (F (I d3)))) (Z H5))
lemma mZ:a2 13045809 4:=a8 (U (e6 (I (I d3))) (Z H5))
lemma Xs:a5 cn dk de ca 32 34 11 [63,4032,cj,bL,bz,co,cc] Er ag=true:=by decide +kernel
lemma pD:Y cn ag 11 [63,4032,cj,bL,bz,co,cc]:=b6 (I (G j2)) (E E5 a3) Xs
lemma Yi:a5 cn dk de ca 32 33 11 [63,4032,cj,bL,bz,cg,co,cc] Fh al=true:=by decide +kernel
lemma qP:Y cn al 11 [63,4032,cj,bL,bz,cg,co,cc]:=b6 (G (G j2)) (E Is a3) Yi
lemma Yv:a5 cn dk de ca 32 33 11 [63,4032,cj,bL,bz,cg,cd,co,cc] Fu ae=true:=by decide +kernel
lemma rH:Y cn ae 11 [63,4032,cj,bL,bz,cg,cd,co,cc]:=b6 (e6 O0) (E Q8 a3) Yv
lemma nX:a2 54761045235 8:=a8 (U (e6 (d0 (I (I d3)))) (Z D3))
set_option maxHeartbeats 0 in
lemma Yw:a5 cn dk de ca oj oi 11 [63,4032,cj,bL,bz,cg,cd,co,cb,cc] Fv V=true:=by decide +kernel
lemma rI:Y cn V 11 [63,4032,cj,bL,bz,cg,cd,co,cb,cc]:=b6 (e6 (d0 O0)) (E (Z H4) (E (Z t9) (E (Z Q5) (E (Z mQ) (E (Z D3) (E (Z I7) (E (Z Hz) (E (Z mR) (E (Z I4) (E (Z H1) (E (Z n8) (E (Z mS) (E (Z mT) (E (Z mU) (E (Z mV) (E (Z mW) (E (Z mX) (E (Z mY) (E (Z mZ) (E (Z nX) a3)))))))))))))))))))) Yw
lemma qQ:Y cn V 11 [63,4032,cj,bL,bz,cg,cd,co,cc]:=b9 cb (F (F (G b4))) rH (b8 (d0 (d0 (I (I d3)))) rI)
lemma pE:Y cn V 11 [63,4032,cj,bL,bz,cg,co,cc]:=b9 cd (G (I (G b4))) qP (b8 (e6 (G (I d3))) qQ)
lemma nA:Y cn V 11 [63,4032,cj,bL,bz,co,cc]:=b9 cg (G (F (G b4))) pD (b8 (e6 (d0 (G (I d3)))) pE)
lemma nB:Y cn V 11 [63,4032,cj,bL,bz,co]:=b9 cc (F (I (G b4))) mP (b8 (d0 (d0 (G (I d3)))) nA)
lemma nC:Y cn V 11 [63,4032,cj,bL,bz]:=b9 co (J (F (G c0))) mO (b8 (e6 (J (G d3))) nB)
lemma nD:Y cn V 11 [63,4032,bL,bz]:=b9 cj (F (G (G b4))) mI (b8 (e6 (d0 (F (J d3)))) nC)
lemma nE:Y cn V 11 [63,bL,bz]:=b9 4032 (G (G (G b4))) mH (b8 (d0 (d0 (F (J d3)))) nD)
lemma nF:Y cn V 11 [63,bz]:=b9 bL (J (G (J c0))) mG (b8 (e6 (I (J d3))) nE)
lemma nG:Y cn V 11 [bz]:=b9 63 (G (J (J c1))) mF (b8 (e6 (d0 (I (J d3)))) nF)
lemma nH:Y cn V 11 []:=b9 bz (F (G (G c3))) mD (b8 (d0 (d0 (I (J d3)))) nG)
lemma nI:a2 cn 11:=a8 (i4 nH)
lemma nJ:a2 23991420310 7:=a8 (U (d0 (J (G d3))) (Z S0))
lemma nN:a2 369100182 5:=a8 (U (e6 (F (G d3))) (Z Hb))
lemma nO:a2 ly 5:=a8 (U (e6 (d0 (F (G d3)))) (Z p5))
lemma nP:a2 7516193223 5:=a8 (U (d0 (d0 (F (G d3)))) (Z Lu))
lemma nQ:a2 7456512 5:=a8 (U (e6 (I (G d3))) (Z v9))
lemma nS:a2 ik 9:=a8 (U (e6 (d0 (I (G d3)))) (Z P0))
lemma nT:a2 nm 8:=a8 (U (d0 (d0 (I (G d3)))) (Z D3))
lemma nU:a2 392000960 8:=a8 (U (e6 (G (G d3))) (Z I7))
lemma nV:a2 16357847055 8:=a8 (U (e6 (d0 (G (G d3)))) (Z I5))
lemma nW:a2 32220243840 8:=a8 (U (d0 (d0 (G (G d3)))) (Z D3))
abbrev Af:=g6 a7 eb Eo (B 4095)
abbrev Tf:=t4 a7 eb ei bw cm
abbrev O4:List e4:=[⟨0,Nat.sub jw (d1 Af),Af⟩]
abbrev h6:=O4.flatMap (fun s=>k8 a7 bw cm 13 (true,s))
abbrev i5:=B7 a7 eb ei bw cm 13
abbrev x6:=B7 a7 eb ei bw cm 12
abbrev N4:=(h6.take 1).flatMap (k8 a7 bw cm 12)
set_option maxHeartbeats 0 in
lemma Pn:(N4.take 20).all (x6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Po:(N4.drop 20).all (x6)=true:=by decide +kernel
lemma Qb:N4.all (x6)=true:=A4 Pn Po
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:(h6.take 1).all (i5)=true:=L1 a7 eb ei bw cm 10 (h6.take 1) (by decide +kernel) Qb
set_option maxHeartbeats 0 in
lemma Sc:((h6.drop 1).take 1).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sd:((h6.drop 2).take 2).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Se:((h6.drop 4).take 3).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sf:((h6.drop 7).take 1).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sg:((h6.drop 8).take 1).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sh:((h6.drop 9).take 2).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Si:((h6.drop 11).take 2).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sj:((h6.drop 13).take 2).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sk:((h6.drop 15).take 8).all (i5)=true:=by decide +kernel
abbrev M9:=((h6.drop 23).take 1).flatMap (k8 a7 bw cm 12)
set_option maxHeartbeats 0 in
lemma Pd:(M9.take 18).all (x6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pe:(M9.drop 18).all (x6)=true:=by decide +kernel
lemma Pp:M9.all (x6)=true:=A4 Pd Pe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:((h6.drop 23).take 1).all (i5)=true:=L1 a7 eb ei bw cm 10 ((h6.drop 23).take 1) (by decide +kernel) Pp
set_option maxHeartbeats 0 in
lemma Ra:((h6.drop 24).take 3).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rb:((h6.drop 27).take 3).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rc:((h6.drop 30).take 5).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rd:((h6.drop 35).take 1).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Re:((h6.drop 36).take 4).all (i5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rf:(h6.drop 40).all (i5)=true:=by decide +kernel
lemma Sv:h6.all (i5)=true:=A4 Sb (g7 Sc (g7 Sd (g7 Se (g7 Sf (g7 Sg (g7 Sh (g7 Si (g7 Sj (g7 Sk (g7 Qz (g7 Ra (g7 Rb (g7 Rc (g7 Rd (g7 Re Rf)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:O4.all (Tf 14)=true:=E9 a7 eb ei bw cm 11 O4 (by decide +kernel) Sv
lemma nR:Y a7 (B 4095) 14 (B 4095):=E8 (d0 (d0 O0)) (E (a4 4095 y6) (E (a4 4095 Q6) (E (a4 4095 Ij) (E (a4 4095 mC) (E (a4 4095 Jr) (E (a4 4095 nI) (E (a4 4095 nJ) (E (a4 4095 R6) (E (a4 4095 P2) (E (a4 4095 Gz) (E (a4 4095 H4) (E (a4 4095 S0) (E (a4 4095 Gu) (E (a4 4095 v6) (E (a4 4095 t9) (E (a4 4095 J4) (E (a4 4095 nN) (E (a4 4095 nO) (E (a4 4095 nP) (E (a4 4095 R1) (E (a4 4095 nQ) (E (a4 4095 Kh) (E (a4 4095 nS) (E (a4 4095 H0) (E (a4 4095 Kx) (E (a4 4095 nT) (E (a4 4095 z4) (E (a4 4095 nU) (E (a4 4095 nV) (E (a4 4095 p4) (E (a4 4095 I7) (E (a4 4095 D2) (E (a4 4095 nW) a3))))))))))))))))))))))))))))))))) Xp
abbrev Qd:List ℕ:=[3067,4027,3579,3835,2043,3963,4091,3069,4029,3581,3837,2045,3965,4093,3063,4023,3575,3831,2039,3959,4087,3039,3999,3551,3807,2015,3935,4063,3070,4030,3582,3838,2046,3966,4094,3055,4015,3567,3823,2031,3951,4079,3071,4031,3583,3839,2047,3967,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:a1 a7 e7 ei bw 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(l8 bw 0 0 14 [] a7 (g6 a7 e7 [] V)).all (fun s=>Qd.any (fun m=>s.ws.map H.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:a2 a7 14:=Pc Qh d6 Pa (E sV (E bB (E cJ (E cK (E dN (E eC (E eG (E eH (E eI (E eJ (E eK (E eT (E eU (E gZ (E hB (E hV (E iE (E iH (E iJ (E iK (E jU (E jV (E jW (E jX (E jY (E kC (E kD (E kE (E kI (E kJ (E kK (E kL (E kM (E kN (E kO (E kP (E kQ (E kR (E kS (E kT (E kU (E kV (E kW (E kX (E kY (E kZ (E lZ (E mA (E nR a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev G3:List (Nat×Nat):=[(10,34),(28,12),(28,6),(12,30),(22,15),(22,9),(15,33),(18,27),(10,14),(16,8),(15,20),(14,32),(4,2),(12,26),(10,17),(10,11),(9,23),(8,35),(4,5),(6,29),(5,13),(4,7),(3,19),(2,31),(0,25)]
abbrev r4:Nat:=12109555877
lemma X1:r4≠0/\r4≠a7:=by decide +kernel
lemma Ok:q7 (Z0.map (fun p=>(r4:ℕ).testBit (6*p.1.val+p.2.val)))=r4:=by decide +kernel
lemma Pr:g5 G3 a7=a7:=by decide +kernel
lemma Oy:g5 G3 r4=e7&&&a7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(z5 a7).image (g5 G3)=z5 a7:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,N6 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(12109555877:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f5 a7 (z5 a7) (d7 q5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Qi i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d7 q5 i=0
      . exact Or.inl hx0
      . by_cases hx1:d7 q5 i=a7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Pk Z6 (Nat.le_of_not_lt h))
 have hfin:d7 (B8 C.gates q5) C.output=r4:=by
  rw [← Ok,d7,Pt,List.map_map]
  congr 1;unfold q5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=F5 (nu2:=1) (Pu r4 C.gates hF X1.1 X1.2 12 q5 (z5 a7) Z6 Rn hinv C.output hfin) hs (by rw [Mp];exact hN)
 have moved:=V1 G3 a7 r4 14 1 (z5 a7) hb
 rw [Pr,Oy,Ox] at moved
 exact Pf moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Sr (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (12109555877:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124997__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def N7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,7]⟩,⟨.or,[0,10]⟩,⟨.or,[1,13]⟩,⟨.or,[2,8]⟩,⟨.or,[4,11]⟩,⟨.or,[13,16]⟩,⟨.or,[8,17]⟩,⟨.or,[15,16]⟩,⟨.and,[14,19]⟩,⟨.not,[18]⟩,⟨.or,[20,21]⟩,⟨.or,[12,17]⟩,⟨.or,[3,6]⟩,⟨.or,[22,24]⟩,⟨.and,[23,25]⟩],26⟩
theorem Sq:PEqualNP.MetaComplexity.FanInTwo N7:=by
 intro g hg
 simp only [N7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124997__k15_aux
open PEqualNP.Outside.V_meta_124997__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124997__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12109555877 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12109555877 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨N7, Sq, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Sr C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
