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
namespace PEqualNP.Outside.V_meta_125014__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f9:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f9 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f9 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f9 k (nu - 1) (insert z av))
def g3:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>g3 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,g3 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,g3 u (un - 1) (insert z av0) av)
def M2 (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def j2 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,M2 bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def d6:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (j2 bop uop false s z s'/\d6 nu zs s') \/
   (0 < nu/\j2 bop uop true s z s'/\d6 (nu - 1) zs s')
variable {bop uop goal}
theorem q5 {k nu1 nu2:ℕ} {av:Finset α} (h:f9 bop uop goal k nu1 av) (hle:nu1<=nu2) :
  f9 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem C3 {k n nu1 nu2:ℕ} {av:Finset α} (h:f9 bop uop goal k nu1 av)
  (hle:k<=n) (hnu:nu1<=nu2):f9 bop uop goal n nu2 av:=by
 have h1:f9 bop uop goal k nu2 av:=q5 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem v8 {k nu:ℕ} {av1 av2:Finset α} (h:f9 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f9 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem B7 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:g3 bop uop u un av0 av1) (hsub:av2 ⊆ av1):g3 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem J5 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:g3 bop uop u un av0 av) (hb:f9 bop uop goal m mn av) :
  f9 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using q5 (v8 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem I2 {u un:ℕ} {av0 av:Finset α} (h:g3 bop uop u un av0 av) :
  g3 bop uop (u+1) un av0 av:=Or.inl h
theorem I7 {u un:ℕ} {av0 av:Finset α} (h:g3 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  g3 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem I9 {u un:ℕ} {av0 av:Finset α} (h:g3 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  g3 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem H9 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:g3 bop uop u un av0 s) (hs:j2 bop uop isU s z s') :
  g3 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using B7 (I7 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using B7 (I9 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem I1 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:d6 bop uop goal nu1 zs s) (hle:nu1<=nu2) :
  d6 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem J4 {k nu:ℕ} {av:Finset α} (h:f9 bop uop goal k nu av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,d6 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,I1 htr (by omega)⟩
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
theorem Ds {nu:ℕ} {zs:List α} {s:Finset α} (h:d6 bop uop goal nu zs s) :
  f9 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,v8 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,v8 hb hsub⟩)
theorem k4 {nu:ℕ} {zs:List α} {s:Finset α} (h:d6 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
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
theorem Dr (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:d6 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Dt (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:d6 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem B9 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:d6 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=k4 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=k4 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def v9 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,M2 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g7:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (v9 bop uop false ls s z s'/\g7 nu z zs s') \/
   (0 < nu/\v9 bop uop true ls s z s'/\g7 (nu - 1) z zs s')
variable {bop uop goal}
theorem l5 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:g7 bop uop goal nu ls zs s) :
  d6 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Dy {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g7 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  g7 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=k4 (l5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=k4 (l5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Ev {isU1 isU2:Bool} {s0 s1 e6:Finset ℕ} {z1 z2:ℕ}
  (h1:j2 bop uop isU1 s0 z1 s1) (h2:j2 bop uop isU2 s1 z2 e6)
  (hnot:¬ v9 bop uop isU2 z1 s1 z2 e6) :
  (∃ s' ⊆ s0,j2 bop uop isU1 s' z1 e6) \/
  (z2 < z1/\∃ sm,j2 bop uop isU2 s0 z2 sm/\j2 bop uop isU1 sm z1 e6):=by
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
def t9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\t9 xs ys)
 | _,_=>False
lemma Dx (pfx:List ℕ) {xs ys:List ℕ} (h:t9 xs ys) :
  t9 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Fe:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ t9 ys xs:=by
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
def j9 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (j2 bop uop false s0 z sm/\j9 bop uop un zs sm s) \/
   (0 < un/\j2 bop uop true s0 z sm/\j9 bop uop (un - 1) zs sm s)
lemma Eh {u1 u2:ℕ} {p q:List ℕ} {s0 s1 e6:Finset ℕ}
  (h1:j9 bop uop u1 p s0 s1) (h2:j9 bop uop u2 q s1 e6) :
  j9 bop uop (u1+u2) (p++q) s0 e6:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Ew {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 e6:Finset ℕ} {z:ℕ}
  (h1:j9 bop uop un p s0 s1) (h2:j2 bop uop isU s1 z e6) :
  j9 bop uop (un+isU.toNat) (p++[z]) s0 e6:=by
 apply Eh h1
 cases isU with
 | false=>exact ⟨e6,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨e6,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Dl {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:j9 bop uop u1 p s0 s1) (h2:d6 bop uop goal u2 q s1) :
  d6 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Du {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j9 bop uop un p s0 s) :
  g3 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 e6:Finset ℕ),
   g3 bop uop u un0 av0 s1->j9 bop uop un1 p s1 e6 ->
   g3 bop uop (u+p.length) (un0+un1) av0 e6:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 e6 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 e6 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=H9 hr hst
     have res:=ih (u+1) un0 un1 sm e6 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=H9 hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm e6 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Dn:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  j9 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\j9 bop uop u_prev L s_cur s_prev/\j2 bop uop isU1 s_prev z1 s:=by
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
lemma Ef {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d6 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,d6 bop uop goal nu_tot ys s')->¬ t9 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx<=nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j9 bop uop un_pfx pfx s0 s ->
   d6 bop uop goal nu_sfx sfx s ->
   g7 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl<=nu_sfx ->
    j2 bop uop isU2 s z2 s_next ->
    d6 bop uop goal nu_tl sfx s_next ->
    v9 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    g7 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:v9 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Dn prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Ev hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:g3 bop uop prev_rev.reverse.length u_prev av0 s' :=
        B7 (Du hs0 hr_prev) hs'sub
       have htr_short:d6 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f9 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Ds htr_short
       have hb_all:f9 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        q5 (J5 hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=J4 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_tail:d6 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:d6 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨hst_b,by simpa using htr_tl⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_b,by simpa using htr_tl⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨hst_a,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_a,by simpa using h1⟩⟩
       have htr_ys:d6 bop uop goal nu_tot ys s0 :=
        I1 (Dl hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:t9 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Dx prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j9 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Ew hreach hst2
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
theorem Ey {k nu:ℕ} {av0:Finset ℕ} (h:f9 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g7 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=J4 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d6 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d6 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d6 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Fe t (fun xs=>∃ s ⊆ av0,d6 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ef hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem n3 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem m9 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Z {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Gi {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem x9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma L1 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma f7 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d7 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma n7 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem g8 {α:Type} (f t:α) (c:Bool) :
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
lemma j7 (x:ℕ):a7 x 0=x % 64:=by rw [y7];simp
lemma j6 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [y7,y7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma o6 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w4 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma H8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [j7] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [j6] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [j7,j7,j7,hmod]
    | succ l=>rw [j6,j6,j6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:y % 64<=x % 64:=by simpa [j7] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [j6] using hle (l+1) (Nat.succ_lt_succ hl)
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
     have hhd:b % 64<=a % 64:=by simpa [j7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [j6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [j7,j7,j7,hmod]
  | succ l=>rw [j6,j6,j6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def e2:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*e2 L
def g1 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g1 K rest
lemma o2:∀ (L x:ℕ),x < 64^L ->
  (x&&&e2 L=e2 L<->∀ l < L,32<=a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [e2]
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
  unfold e2
  have hm:(32+64*e2 L) % 64=32:=by omega
  have hd:(32+64*e2 L)/64=e2 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [j7];exact h0
    | succ l=>rw [j6];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [j7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [j6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma B8 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  g1 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (g1 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [g1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold g1
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [j7];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [j6]
     have hdiv:((32+K - p.2)+64*g1 K rest)/64=g1 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma v4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma C9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma C6 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Fh {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Eo {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ex {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Fi {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Fj {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def c8 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f6 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma K8 (M a b:ℕ):b4 M a b=b4 M b a:=by
 simp [b4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma j8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma k7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w1 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma o7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma J0 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f6 M' av (a&&&M')) (hb:f6 M' av (b&&&M'))
  (hz:z ∈ b4 M a b) :
  f6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b4 M' a' b'):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [j8] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,j8];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [k7] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,o7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma J1 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f6 M' av (a&&&M')) (hz:z ∈ c8 M a) :
  f6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ c8 M' a'):=by
 simp only [c8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w1 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c5 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma l6 (M' w:ℕ):c5 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c5;simp
theorem H4 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   d6 (b4 M) (c8 M) target nu zs s ->
   (∀ w ∈ s,f6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c5 M' w=true)).card<=zs.length /\
    f9 (b4 M') (c8 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c5 M' target=false:=by
   cases h:c5 M' target
   . rfl
   . rcases (l6 M' target).mp h with h0 | h1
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
  intro nu s av htr hinv
  rcases htr with ⟨s',⟨⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
            ⟨hpos,⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,f6 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c5 M' w=true)).card <=
      (rest.filter (fun w=>c5 M' w=true)).card +
      (if c5 M' a=true then 1 else 0)+(if c5 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c5 M' w=true))
      (rest.filter (fun w=>c5 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c5 M' w=true)).card <=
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
     rw [l6] at hfa hfb ⊢
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [j8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [k7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c5 M' a=true\/c5 M' b=true\/c5 M' z=true
    . have hz_in:f6 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (l6 M' a).mp hfa with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j8,h0];left;simp
           . rw [k7,h0,Nat.zero_or];exact hb_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [k7,h1,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (l6 M' b).mp hfb with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j8,h0];left;simp
           . rw [k7,h0,Nat.or_zero];exact ha_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j8,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [k7,h1,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (l6 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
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
      rcases J0 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,f6 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,f6 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c5 M' z=c5 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,l6,l6,w1 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c5 M' w=true)).card <=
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
    . have hz_in:f6 M' av (z&&&M'):=by
       rcases (l6 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,q5 hb' (by omega)⟩
    . rcases J1 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,q5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,f6 M' (insert (z&&&M') av) (w&&&M'):=by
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
def n8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*n8 l
theorem C4 (l:List Bool) (i:ℕ):(n8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [n8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [n8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [n8];cases b
   . simp
   . simp;omega
def g5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=n8 (pairs.map fun pq=>w.testBit pq.1)
def g9 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=n8 (pairs.map fun pq=>w.testBit pq.2)
lemma J7 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma k6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (g5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [g5,C4,J7]
lemma k5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (g9 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [g9,C4,J7]
lemma Gv (pairs:List (ℕ×ℕ)) (a b:ℕ):g5 pairs (a&&&b)=g5 pairs a&&&g5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k6,k6,k6]
 split_ifs <;> simp
lemma Hf (pairs:List (ℕ×ℕ)) (a b:ℕ):g5 pairs (a|||b)=g5 pairs a|||g5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k6,k6,k6]
 split_ifs <;> simp
lemma Gt (pairs:List (ℕ×ℕ)) (a b:ℕ):g9 pairs (a&&&b)=g9 pairs a&&&g9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k5,k5,k5]
 split_ifs <;> simp
lemma Hd (pairs:List (ℕ×ℕ)) (a b:ℕ):g9 pairs (a|||b)=g9 pairs a|||g9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k5,k5,k5]
 split_ifs <;> simp
lemma Gw {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  g5 pairs (M^^^a)=(2^pairs.length - 1)^^^g5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k6,k6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Gu {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  g9 pairs (M^^^a)=(2^pairs.length - 1)^^^g9 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k5,k5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def m4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma K0 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ m4 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [m4,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
structure I where
 ls:ℕ
 pz:ℕ
 ws:List H
 deriving DecidableEq
section FastEval
def d4 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def t1 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem m7 (n:ℕ) (f:ℕ->Bool):d4 n f=f n:=by cases n <;> rfl
theorem M3 {α:Type} (n:ℕ) (f:ℕ->α):t1 n f=f n:=by cases n <;> rfl
def e0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem j3 (x y:Bool):e0 x y=(x||y):=by cases x <;> rfl
def q0 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def r6 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Gx (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):q0 ls a b s=true:=by
 unfold q0;simp only [g8]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Gm (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):r6 ls a s=true:=by
 unfold r6;simp only [g8]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def b6 (d:Bool) (w:H):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a5 (d:Bool) (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (b6 d w) ih) ws
theorem t7 (d:Bool):a5 d []=0:=rfl
theorem k8 (d:Bool) (w:H) (ws:List H):a5 d (w::ws)=(b6 d w)|||a5 d ws:=rfl
theorem y5 (d:Bool) (l1 l2:List H):a5 d (l1++l2)=a5 d l1|||a5 d l2:=by
 induction l1 with
 | nil=>simp [t7]
 | cons x xs ih=>simp [k8,ih,Nat.or_assoc]
theorem n2 (d:Bool) (ws:List H) (r:ℕ) :
  (a5 d ws).testBit r=ws.any (fun w=>(b6 d w).testBit r):=by
 induction ws with
 | nil=>simp [t7]
 | cons w ws ih=>simp [k8,ih]
def t5 (m60:ℕ) (ws:List H):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b5 sA=>Nat.beq (Nat.lor b5 sA) m60)
  (fun w tl ih =>
   t1 (Nat.land w.hi w.s1) (fun wA =>
   t1 (a5 true tl) (fun suf =>
   fun b5 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d4 (Nat.lor b5 w.s0) (fun r1 =>
      d4 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e0
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b5 s1) (Nat.beq (Nat.lor (Nat.lor b5 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b5 s1) (Nat.beq (Nat.lor (Nat.lor b5 s1) suf) m60))
        (Nat.beq r1 b5))))
     true (Nat.beq (Nat.lor b5 sA) m60))))
  ws
def n4 (m60:ℕ) (ws:List H):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t5 m60 ws 0 0) true (Nat.beq (a5 false ws) m60)
def D4 (z:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Hg (z:ℕ) (ws:List H):D4 z ws=(ws.map H.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (D4 z xs) true (Nat.beq z x.tt)=_
  rw [g8,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def l4 (cell z:ℕ) (ws:List H):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (D4 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem J8 {cell z:ℕ} {ws:List H} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map H.tt) :
  l4 cell z ws=true:=by
 unfold l4;simp only [g8,Hg]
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
def r7 (xs acc:List H) (k:List H->Bool):Bool :=
 List.rec (motive:=fun _=>List H->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem M1 (xs:List H):∀ acc k,r7 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change r7 xs (x::acc) k=_;rw [ih];simp
def p6 (target:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem K6 (target:ℕ) (ws:List H):p6 target ws=(ws.map H.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [p6];rfl
  | cons _ _=>simp [p6]
def m5 (nb:Bool) (target ngoal:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e0 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e0 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def p8 (nb:Bool) (cell target ngoal:ℕ) (ws:List H):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e0 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d4 (Nat.land a.tt b.tt) fun ab =>
     d4 (Nat.lor a.tt b.tt) fun aob =>
      e0 (Nat.beq a.tt target)
      (e0 (Nat.beq b.tt target)
      (e0 (Nat.beq ab target)
      (e0 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (e0 (Nat.beq ab ngoal)
        (e0 (Nat.beq aob ngoal)
         (d4 (Nat.xor cell a.tt) fun na =>
         d4 (Nat.xor cell b.tt) fun nbw =>
          e0 (Nat.beq (Nat.land na b.tt) target)
          (e0 (Nat.beq (Nat.lor na b.tt) target)
          (e0 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d4 (Nat.land a.tt b.tt) fun ab =>
      d4 (Nat.lor a.tt b.tt) fun aob =>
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
def n0 (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem He (ws:List H):n0 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change n0 _+1=_+1;rw [ih]
def q9 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List H->Bool) (ls z:ℕ) (c:List H):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (n4 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a5 false c) m60))
  chkT
def h8 (d:Bool):List H->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=h8 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,e6::_=>Nat.lor (b6 d w2) e6::rest
  | _,[]=>[0]
def M6 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (a b:H) (sa sb pmCut sufPost:ℕ) (pre mid post:List H) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 d4 (Nat.xor zlo zhi) fun zs1 =>
 d4 (Nat.land zlo zs1) fun zs0 =>
 d4 (Nat.lor (Nat.lor pmCut sufPost) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (r7 mid post fun m=>r7 pre m fun r =>
     q9 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
    (Nat.beq baseZ m60))
   (Nat.ble (Nat.sub sz 1) maxNext))
  (d4 (Nat.sub pz0 a.c) fun pza =>
   d4 (Nat.sub pz0 b.c) fun pzb =>
   d4 (Nat.sub pza b.c) fun pzab =>
   (fun (ok0 okA okB okAB:Bool) =>
    Bool.rec (motive:=fun _=>Bool) false
     (r7 mid post fun m=>r7 pre m fun r =>
     (fun (nw:H) =>
      e0 (Bool.rec (motive:=fun _=>Bool) false (q9 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (nw::r)) ok0)
      (e0 (Bool.rec (motive:=fun _=>Bool) false (q9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (nw::a::r)) okA)
      (e0 (Bool.rec (motive:=fun _=>Bool) false (q9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (nw::b::r)) okB)
        (Bool.rec (motive:=fun _=>Bool) false (q9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (nw::a::b::r)) okAB))))
      ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩)
     (e0 ok0 (e0 okA (e0 okB okAB))))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq baseZ m60) (Nat.ble (Nat.sub sz 1) maxNext))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.lor baseZ sa) m60) (Nat.beq (Nat.land pza guard) guard))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.lor baseZ sb) m60) (Nat.beq (Nat.land pzb guard) guard))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land pzab guard) guard) (Nat.ble (Nat.succ sz) maxNext)))
  (Nat.ble sz maxNext)
def M7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (sa sb pmCut sufPost:ℕ) (pre mid post:List H) (isOr:Bool) (tt:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
   d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
   d4 (Nat.lor x y) fun zc =>
   d4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:=fun _=>Bool) false
     (M6 m60 guard d maxNext sz next a b sa sb pmCut sufPost pre mid post isOr tt x y zc pz0)
     (Nat.beq (Nat.land pz0 guard) guard))
  (l4 cell tt ws)
def u4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a b:H) (sa sb pmCut sufPost:ℕ) (pre mid post:List H) (isOr:Bool):Bool :=
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (M7 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut sufPost pre mid post isOr tt)
   (q0 ls a.tt b.tt tt)
def z4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (sa:ℕ) (pre:List H) (rem:List H) (sufs:List ℕ) (mid:List H) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List ℕ->List H->ℕ->Bool) (fun _ _ _=>false)
  (fun b post ih sufs mid pmCut =>
   List.rec (motive:=fun _=>Bool) false
    (fun sufPost sufsTl _ =>
     d4 (b6 d b) fun sb =>
      Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) (ih sufsTl (b::mid) (Nat.lor pmCut sb)) true
        (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post true))
       true
       (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post false))
    sufs)
  rem sufs mid pmCut
def w7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem:List H) (sufs:List ℕ) (pre:List H) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List ℕ->List H->ℕ->Bool) (fun _ _ _=>false)
  (fun a rest ih sufs pre preCut =>
   List.rec (motive:=fun _=>Bool) false
    (fun _ sufsTl _ =>
     d4 (b6 d a) fun sa =>
      Bool.rec (motive:=fun _=>Bool) (ih sufsTl (a::pre) (Nat.lor preCut sa)) true
       (z4 cell m60 guard d maxNext sz ls pz next ws a sa pre rest sufsTl [] preCut))
    sufs)
  rem sufs pre preCut
def M4 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List H->Bool)
  (a:H) (preCut0 sufPost0:ℕ) (pre post:List H) (tt pz0:ℕ):Bool :=
 d4 (Nat.xor m60 a.lo) fun zlo =>
 d4 (Nat.xor m60 a.hi) fun zhi =>
 d4 (Nat.land a.hi a.s1) fun zs0 =>
 d4 (Nat.lor (Nat.lor preCut0 sufPost0) zs0) fun baseZ0 =>
 d4 (Nat.sub pz0 a.c) fun pza =>
 (fun (ok0 okA:Bool) =>
  Bool.rec (motive:=fun _=>Bool) false
   (r7 pre post fun r =>
    (fun (nw:H) =>
     e0 (Bool.rec (motive:=fun _=>Bool) false (next0 tt pz0 (nw::r)) ok0)
       (Bool.rec (motive:=fun _=>Bool) false (next0 tt pza (nw::a::r)) okA))
     ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩)
   (e0 ok0 okA))
  (Bool.rec (motive:=fun _=>Bool) false (Nat.beq baseZ0 m60) (Nat.ble sz maxNext))
  (Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.lor baseZ0 a.s0) m60) (Nat.beq (Nat.land pza guard) guard))
   (Nat.ble (Nat.succ sz) maxNext))
def M5 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (preCut0 sufPost0:ℕ) (pre post:List H) (tt:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (d4 (Nat.sub pz a.c) fun pz0 =>
   Bool.rec (motive:=fun _=>Bool) false
    (M4 m60 guard maxNext sz next0 a preCut0 sufPost0 pre post tt pz0)
    (Nat.beq (Nat.land pz0 guard) guard))
  (l4 cell tt ws)
def z8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H)
  (a:H) (preCut0 sufPost0:ℕ) (pre post:List H):Bool :=
 d4 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (M5 cell m60 guard maxNext sz pz next0 ws a preCut0 sufPost0 pre post tt)
   (r6 ls a.tt tt)
def D3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool) (ws:List H)
  (rem:List H) (sufs:List ℕ) (pre:List H) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List ℕ->List H->ℕ->Bool) (fun _ _ _=>false)
  (fun a post ih sufs pre preCut0 =>
   List.rec (motive:=fun _=>Bool) false
    (fun sufPost0 sufsTl _ =>
     Bool.rec (motive:=fun _=>Bool) (ih sufsTl (a::pre) (Nat.lor preCut0 a.s0)) true
      (z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 sufPost0 pre post))
    sufs)
  rem sufs pre preCut0
def w8 (cell target m60 guard:ℕ) (nk:ℕ) (next0 next1:ℕ->ℕ->List H->Bool) (nb:Bool) (ls pz:ℕ) (ws:List H):Bool :=
 d4 (n0 ws) fun sz =>
  d4 (Nat.succ nk) fun maxNext =>
   e0 (p6 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) false
      (w7 cell m60 guard false maxNext sz ls pz next0 ws ws (h8 false ws) [] 0)
      (Nat.beq (a5 false ws) m60))
     (Bool.rec (motive:=fun _=>Bool)
      (e0 (w7 cell m60 guard true maxNext sz ls pz next1 ws ws (h8 true ws) [] 0)
         (D3 cell m60 guard maxNext sz ls pz next0 ws ws (h8 false ws) [] 0))
      (Bool.rec (motive:=fun _=>Bool) false
       (w7 cell m60 guard false maxNext sz ls pz next0 ws ws (h8 false ws) [] 0)
       (Nat.beq (a5 false ws) m60))
      (Nat.beq sz (Nat.succ maxNext)))
     nb)
def U (cell target ngoal m60 guard:ℕ):ℕ->Bool->ℕ->ℕ->List H->Bool :=
 Nat.rec (motive:=fun _=>Bool->ℕ->ℕ->List H->Bool)
  (fun _ _ _ ws=>p6 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>Bool->ℕ->ℕ->List H->Bool)
    (fun nb _ _ ws=>m5 nb target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>Bool->ℕ->ℕ->List H->Bool)
      (fun nb _ _ ws=>p8 nb cell target ngoal ws)
      (fun k2 _=>w8 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih false) (ih true))
      k1)
    k)
def m8 (pre mid post:List H):List H:=pre.reverse++(mid.reverse++post)
def p7 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List H):List I :=
 if chkT then (if Nat.beq (a5 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if n4 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Fu (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List H->Bool) (ls pz:ℕ) (c:List H) :
  q9 m60 chkT chkS next ls pz c=(p7 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold q9 p7;simp only [g8]
 cases chkT <;> cases chkS <;> cases Nat.beq (a5 false c) m60 <;> cases n4 m60 c <;> simp
def l8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H)
  (a b:H) (sa sb pmCut:ℕ) (r post:List H) (isOr:Bool):List I :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !q0 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !l4 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:H:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a5 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then p7 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then p7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then p7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then p7 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def p0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H) (a:H) (sa:ℕ) (pre:List H) :
  List H->List H->ℕ->List I
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=b6 d b
  let r:=m8 pre mid post
  l8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  l8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  p0 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def j1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List H):List H->List H->ℕ->List I
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=b6 d a
  p0 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  j1 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def q8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List H) (a:H) (preCut0:ℕ) (r post:List H):List I :=
 let tt:=Nat.xor cell a.tt
 if !r6 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !l4 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:H:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a5 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def m6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List H):List H->List H->ℕ->List I
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  m6 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma w3 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem y6 (d:Bool):∀ ws:List H,
  h8 d ws=match ws with | []=>[] | _::tl=>a5 d tl::h8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold h8
   simp only [ih];rfl
lemma K3 (c0 c1 c2 c3 b5 r1 r2 B4:Bool) :
  ((c0||(c1||(c2||c3)))&&((c0&&b5)||((c1&&r1)||((c2&&r2)||(c3&&B4))))) =
  ((c0&&b5)||((c1&&r1)||((c2&&r2)||(c3&&B4)))):=by
 cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp
lemma Fo (c0 c1 b5 r1:Bool) :
  ((c0||c1)&&((c0&&b5)||(c1&&r1)))=((c0&&b5)||(c1&&r1)):=by
 cases c0 <;> cases c1 <;> simp
lemma I4 {a b:ℕ} (h:Nat.ble a b=false):Nat.ble (Nat.succ a) b=false:=by
 cases h2:Nat.ble (Nat.succ a) b
 . rfl
 . exfalso
   have h1:=Nat.ble_eq.mp h2
   have h0:a<=b:=by omega
   rw [Nat.ble_eq.mpr h0] at h
   exact Bool.noConfusion h
theorem L7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a b:H) (sa sb pmCut:ℕ) (pre mid post:List H) (isOr:Bool) :
  u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (a5 d post) pre mid post isOr =
   (l8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (m8 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u4 M7 M6 l8 m8
 simp only [m7,g8,M1,j3,Fu]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases q0 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases l4 cell (Nat.land a.tt b.tt) ws
     . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard <;> simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
       . simp
       . cases hle:Nat.ble sz maxNext
         . have hle2:=I4 hle
           simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,hle2,List.any_append,List.any_nil,Bool.or_assoc,w3,hd,Bool.false_and,Bool.or_false,Bool.and_assoc]
         . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,w3,hd,Bool.true_and]
           rw [K3]
 . cases q0 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases l4 cell (Nat.lor a.tt b.tt) ws
     . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard <;> simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
       . simp
       . cases hle:Nat.ble sz maxNext
         . have hle2:=I4 hle
           simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,hle2,List.any_append,List.any_nil,Bool.or_assoc,w3,hd,Bool.false_and,Bool.or_false,Bool.and_assoc]
         . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,w3,hd,Bool.true_and]
           rw [K3]
theorem Gg (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (sa:ℕ) (pre:List H) :
  ∀ rem mid pmCut,
   z4 cell m60 guard d maxNext sz ls pz next ws a sa pre rem (h8 d rem) mid pmCut =
    (p0 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  rw [y6 d (b::post)]
  change d4 (b6 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (z4 cell m60 guard d maxNext sz ls pz next ws a sa pre post (h8 d post) (b::mid) (Nat.lor pmCut sb)) true
     (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (a5 d post) pre mid post true))
    true
    (u4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (a5 d post) pre mid post false))=_
  rw [m7,g8,g8,ih,L7,L7]
  simp only [p0,List.any_append]
  cases (l8 cell m60 guard d maxNext sz ls pz ws a b sa (b6 d b) pmCut (m8 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (l8 cell m60 guard d maxNext sz ls pz ws a b sa (b6 d b) pmCut (m8 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gh (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List H->Bool)
  (ws:List H) :
  ∀ rem pre preCut,
   w7 cell m60 guard d maxNext sz ls pz next ws rem (h8 d rem) pre preCut =
    (j1 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  rw [y6 d (a::rest)]
  change d4 (b6 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (w7 cell m60 guard d maxNext sz ls pz next ws rest (h8 d rest) (a::pre) (Nat.lor preCut sa)) true
    (z4 cell m60 guard d maxNext sz ls pz next ws a sa pre rest (h8 d rest) [] preCut))=_
  rw [m7,g8,ih,Gg]
  simp only [j1,List.any_append]
  cases (p0 cell m60 guard d maxNext sz ls pz ws a (b6 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gz (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool)
  (ws:List H) (a:H) (preCut0:ℕ) (pre post:List H) :
  z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (a5 false post) pre post =
   (q8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold z8 M5 M4 q8
 simp only [m7,g8,M1,j3]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases r6 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases l4 cell (Nat.xor cell a.tt) ws
   . cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard <;> simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,w3,hd,List.any_cons,List.any_nil,Bool.or_false]
       rw [Fo];simp only [Bool.and_assoc]
theorem Gy (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List H->Bool)
  (ws:List H) :
  ∀ rem pre preCut0,
   D3 cell m60 guard maxNext sz ls pz next0 ws rem (h8 false rem) pre preCut0 =
    (m6 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  rw [y6 false (a::post)]
  change Bool.rec (motive:=fun _=>Bool)
   (D3 cell m60 guard maxNext sz ls pz next0 ws post (h8 false post) (a::pre) (Nat.lor preCut0 a.s0)) true
   (z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (a5 false post) pre post)=_
  rw [g8,ih,Gz]
  simp only [m6,List.any_append]
  cases (q8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
theorem L2 (cell target m60 guard:ℕ) (nk:ℕ) (next0 next1:ℕ->ℕ->List H->Bool) (nb:Bool) (st0:I) :
  w8 cell target m60 guard nk next0 next1 nb st0.ls st0.pz st0.ws =
   (p6 target st0.ws ||
    if !nb||Nat.beq (n0 st0.ws) (Nat.succ (Nat.succ nk)) then
     if Nat.beq (a5 false st0.ws) m60 then
      (j1 cell m60 guard false (Nat.succ nk) (n0 st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s=>next0 s.ls s.pz s.ws)
     else false
    else
     (j1 cell m60 guard true (Nat.succ nk) (n0 st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s=>next1 s.ls s.pz s.ws) ||
     (m6 cell m60 guard (Nat.succ nk) (n0 st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s=>next0 s.ls s.pz s.ws)):=by
 unfold w8
 simp only [m7,j3,g8,Gh,Gy]
 congr 1
 cases nb
 . simp
 . cases Nat.beq (n0 st0.ws) (Nat.succ (Nat.succ nk))
   . simp
   . cases Nat.beq (a5 false st0.ws) m60 <;> simp
def l9 (cell m60 guard nk:ℕ) (p:Bool×I):List (Bool×I) :=
 let sz:=n0 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a5 false p.2.ws) m60 then
   (j1 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (j1 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (m6 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem H6 (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×I))
  (hgoal:ps.all (fun p=>!p6 target p.2.ws)=true)
  (hkids:(ps.flatMap (l9 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!U cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!U cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:=hgoal p hp
 simp only [Bool.not_eq_true'] at hg ⊢
 change w8 cell target m60 guard (Nat.succ (Nat.succ k2))
  (U cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) false)
  (U cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) true)
  p.1 p.2.ls p.2.pz p.2.ws=false
 rw [L2,hg,Bool.false_or]
 have hall:∀ q ∈ l9 cell m60 guard (Nat.succ (Nat.succ k2)) p,
   U cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws=false:=by
  intro q hq
  have h1:=hkids q (List.mem_flatMap.mpr ⟨p,hp,hq⟩)
  simpa [Bool.not_eq_true'] using h1
 unfold l9 at hall
 by_cases hc:(!p.1||Nat.beq (n0 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2)))))=true
 . simp only [hc,↓reduceIte] at hall ⊢
   by_cases hm:Nat.beq (a5 false p.2.ws) m60=true
   . simp only [hm,↓reduceIte] at hall ⊢
     rw [Bool.eq_false_iff];intro hany
     obtain ⟨s,hs,htrue⟩:=List.any_eq_true.mp hany
     exact absurd (hall (false,s) (List.mem_map.mpr ⟨s,hs,rfl⟩)) (by rw [htrue];decide)
   . simp [hm]
 . simp only [hc,Bool.false_eq_true,↓reduceIte] at hall ⊢
   rw [Bool.or_eq_false_iff]
   constructor
   . rw [Bool.eq_false_iff];intro hany
     obtain ⟨s,hs,htrue⟩:=List.any_eq_true.mp hany
     exact absurd (hall (true,s) (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩))) (by rw [htrue];decide)
   . rw [Bool.eq_false_iff];intro hany
     obtain ⟨s,hs,htrue⟩:=List.any_eq_true.mp hany
     exact absurd (hall (false,s) (List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩))) (by rw [htrue];decide)
theorem q4 (cell target ngoal m60 guard k2:ℕ) (rs:List I)
  (hgoal:rs.all (fun s=>!p6 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>l9 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!U cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!U cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=H6 cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d1 (ws:List H):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def r4 (m60 guard binit k:ℕ) (l:List H):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d1 l)) guard) guard &&
 Nat.beq (a5 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then n4 m60 l else true)
end FastEval
section Soundness
def w5 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure b2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=g5 pairs w.tt
 hhi:w.hi=g9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:w5 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w5 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma n1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:b2 M pairs lanes w) :
  w5 w.c lanes.length (fun l=>c5 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w4]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=C9 ha1 hb1
 refine ⟨h1,fun he=>(l6 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma o4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:b2 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k6,k5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:b2 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k6,k5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:b2 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,k6,k5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Hb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:H}
  (ha:b2 M pairs lanes a) (hb:b2 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b2 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [j8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gv]
 . rw [ha.hhi,hb.hhi,Gt]
 . refine ⟨q6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w4]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j8]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨v4 ha.hb.1,fun l hl=>?_⟩
   rw [o6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j8,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Hh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:H}
  (ha:b2 M pairs lanes a) (hb:b2 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b2 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [k7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Hf]
 . rw [ha.hhi,hb.hhi,Hd]
 . refine ⟨v4 ha.ha.1,fun l hl=>?_⟩
   rw [o6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w4]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,o7 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Hc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:H}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b2 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b2 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Gw (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Gu (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k6,k5]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w1 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w1 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Ea {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:H}
  (ha:b2 M pairs lanes a) (hb:b2 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l<=a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,o6,w4]
 . exact Eo h1 h2 h3 h4
 . exact Ex h1 h2 h3 h4
lemma Gp (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ha (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ c8 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [c8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma t8 (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Gj (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma y1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List H} (hwf:∀ w ∈ ws,b2 M pairs lanes w)
  (h:d6 (b4 M) (c8 M) target nu zs (ws.map H.tt).toFinset) :
  a5 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Dr (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Gp M pairs[r].1 pairs[r].2) (Ha M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [v6 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(b6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [v6 (hwf w hw)] at hwr;simp [hr] at hwr
lemma C0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List H} (hwf:∀ w ∈ ws,b2 M pairs lanes w)
  (h:d6 (b4 M) (c8 M) target 0 zs (ws.map H.tt).toFinset) :
  a5 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Dt (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t8 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [o4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(b6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [o4 (hwf w hw)] at hwr;simp [hr] at hwr
lemma y0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List H} (hnd:(ws.map H.tt).Nodup)
  (hwf:∀ w ∈ ws,b2 M pairs lanes w)
  (h:d6 (b4 M) (c8 M) target nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a5 false ws=2^pairs.length - 1:=by
 have hcard_le:=k4 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [n2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=B9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t8 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [o4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(b6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [o4 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Dm {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),d6 (b4 M) (c8 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=k4 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
    have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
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
      obtain ⟨w,hw,hd⟩:=B9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (t8 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases t8 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases t8 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Gj M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=k4 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=B9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (t8 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List H) (hwf:∀ w ∈ rest,b2 M pairs lanes w)
  (R S:Finset ℕ) (b5 sA:ℕ)
  (hR:R ⊆ (rest.map H.tt).toFinset) (hS:S ⊆ (rest.map H.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b5.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b5.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b5 sA) (a5 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d7,d7]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,n2,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v6 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v6 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(b6 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(b6 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [v6 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Dv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List H),(ws.map H.tt).Nodup->(∀ w ∈ ws,b2 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b5 sA:ℕ),
   R ⊆ (ws.map H.tt).toFinset->S ⊆ (ws.map H.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b5.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b5.testBit r=false/\sA.testBit r=false) ->
   t5 (2^pairs.length - 1) ws b5 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b5 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b5 sA) (2^pairs.length - 1)=true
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
  intro hnd hwf R S b5 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map H.tt/\(rest.map H.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b2 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (t1 (Nat.land w.hi w.s1) (fun wA=>t1 (a5 true rest) (fun suf =>
   fun b5 sA=>Bool.rec (d4 (Nat.lor b5 w.s0) (fun r1=>d4 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e0
     (Bool.rec false (t5 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t5 (2^pairs.length - 1) rest b5 s1) (Nat.beq (Nat.lor (Nat.lor b5 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t5 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t5 (2^pairs.length - 1) rest b5 s1) (Nat.beq (Nat.lor (Nat.lor b5 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b5))))
    true (Nat.beq (Nat.lor b5 sA) (2^pairs.length - 1))))) b5 sA=true
  simp only [M3,m7,g8]
  by_cases hdone:Nat.beq (Nat.lor b5 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map H.tt).toFinset->A.erase w.tt ⊆ (rest.map H.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b5 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,o4 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b5.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,f7,y2 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b5 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d7,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d7,Nat.testBit_lor,o4 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b5.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d7,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d7,Nat.testBit_lor,f7,y2 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b5 w.s0) b5=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b5 w.s0=b5:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b5.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d7,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d7,Nat.testBit_lor,o4 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d7,Nat.testBit_lor,f7,y2 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) b5 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b5 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b5 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d7,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d7,Nat.testBit_lor,o4 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d7,Nat.testBit_lor,f7,y2 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b5 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b5 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,j3,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map H.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y8 rest hwf_r R (S.erase w.tt) b5 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b5 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map H.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y8 rest hwf_r (R.erase w.tt) S (Nat.lor b5 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b5 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma I6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List H} (hnd:(ws.map H.tt).Nodup)
  (hwf:∀ w ∈ ws,b2 M pairs lanes w)
  (h:d6 (b4 M) (c8 M) target nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  n4 (2^pairs.length - 1) ws=true:=by
 unfold n4;rw [g8]
 by_cases h0:Nat.beq (a5 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=y0 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Dm hp zs nu (ws.map H.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Dv ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma J2 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup)
  (h:d6 (b4 M) (c8 M) target nb.toNat zs (ws.map H.tt).toFinset) (hle:zs.length<=1) :
  m5 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=x9 hnd h
  simp [m5,j3,ha]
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
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [m5,j3,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [m5,j3,Bool.or_eq_true,Nat.beq_eq,f7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [m5,j3,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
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
     obtain ⟨x,rfl,hx⟩:=x9 hnd hs'
     simp only [c8,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [m5,j3,hx,hae]
lemma Et {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:d6 (b4 M) (c8 M) target nb.toNat zs (ws.map H.tt).toFinset) (hle:zs.length<=2) :
  p8 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=J2 hnd h h1
   cases ws with
   | nil=>simp [m5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [p8,m5] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [m5,j3,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [p8,m7,j3,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [m5] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 e6,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      j2 (b4 M) (c8 M) isU1 (ws.map H.tt).toFinset z1 s1 /\
      j2 (b4 M) (c8 M) isU2 s1 z2 e6/\e6={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨e6,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨e6,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,e6,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,e6,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,e6,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,e6,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,e6,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
       simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
       simp only [p8,m7,j3,Bool.or_eq_true,Nat.beq_eq,f7,d7]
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
        simp only [p8,m7,j3,Bool.or_eq_true,Nat.beq_eq,f7,d7,n7]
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
        simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [p8,m7,j3,Bool.or_eq_true,Nat.beq_eq,f7,d7,n7]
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
      have hrcard:rest1.card<=1:=by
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
       simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [p8,m7,j3,Bool.or_eq_true,Nat.beq_eq,f7,d7]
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
def c9 (ws:List H) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Eg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List H} (hnd:(ws.map H.tt).Nodup) (hwf:∀ w ∈ ws,b2 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  c9 ws l<=((ws.map H.tt).toFinset.filter (fun t=>c5 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [c9]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b2 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(n1 hwf_w).2 l hl
  simp only [c9,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map H.tt).toFinset.filter (fun t=>c5 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c5 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold c9 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def k0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List H):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   g3 (b4 M_l) (c8 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f6 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+c9 ws l=32+u+k
lemma Ep {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List H}
  (h:k0 avM_fn lanes k nu2 pz ws) (hle:nu1<=nu2) :
  k0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma y3 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ f9 (b4 p.1) (c8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup) (hwf:∀ w ∈ ws,b2 M pairs lanes w)
  (hinv:k0 avM_fn lanes k nu pz ws)
  (htr:d6 (b4 M) (c8 M) target nu zs (ws.map H.tt).toFinset) (hle:zs.length<=k) :
  pz&&&e2 lanes.length=e2 lanes.length:=by
 rw [o2 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map H.tt).toFinset,f6 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=H4 hsub_l ht0_l ht1_l zs nu (ws.map H.tt).toFinset av htr hav_fs
 have hb_all:=J5 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (C3 hb_all (by omega) hun)
 have hfc:=Eg hnd hwf hl
 omega
lemma Ec {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List H} {a b:H} :
  ∀ (l1 acc:List H) (accCut:ℕ) (post:List H) (c:I),
   (c ∈ l8 cell m60 guard d maxNext sz ls pz ws a b (b6 d a) (b6 d b)
      (Nat.lor accCut (a5 d l1)) (m8 pre (l1.reverse++acc) post) post false \/
    c ∈ l8 cell m60 guard d maxNext sz ls pz ws a b (b6 d a) (b6 d b)
      (Nat.lor accCut (a5 d l1)) (m8 pre (l1.reverse++acc) post) post true) ->
   c ∈ p0 cell m60 guard d maxNext sz ls pz ws a (b6 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,p0,List.mem_append,List.reverse_nil,t7,d7,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,p0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (b6 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k8,d7,Nat.or_assoc] using hc
lemma Ed {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List H} {a b:H} :
  ∀ (l0 acc:List H) (accCut:ℕ) (l1 post:List H) (c:I),
   (c ∈ l8 cell m60 guard d maxNext sz ls pz ws a b (b6 d a) (b6 d b)
      (Nat.lor (Nat.lor accCut (a5 d l0)) (a5 d l1)) (m8 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ l8 cell m60 guard d maxNext sz ls pz ws a b (b6 d a) (b6 d b)
      (Nat.lor (Nat.lor accCut (a5 d l0)) (a5 d l1)) (m8 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ j1 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,j1,List.mem_append,List.reverse_nil,t7,d7,Nat.or_zero] at hc ⊢
  left;exact Ec l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,j1,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (b6 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,k8,d7,Nat.or_assoc] using hc
lemma Ff {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List H} {a:H} :
  ∀ (l0 acc:List H) (accCut:ℕ) (post:List H) (c:I),
   c ∈ q8 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (a5 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ m6 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m6,List.mem_append,List.reverse_nil,t7,d7,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,k8,b6,d7,Nat.or_assoc] using hc
lemma J9 {l1 l2:List H} (hp:l1.Perm l2) (l:ℕ):c9 l1 l=c9 l2 l :=
 (hp.map _).sum_eq
lemma Dq {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List H} {a b nw:H} (isOr:Bool)
  (hwf_a:b2 M pairs lanes a) (hwf_b:b2 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b4 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:k0 avM_fn lanes (k+1) nu pz ws)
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
  k0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=n1 hwf_a
 have hbc_bl:=n1 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=v4 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q6 (q6 hwf_a.ha.1 hwf_b.ha.1) (v4 hwf_a.hb.1)
  . exact q6 (v4 hwf_a.ha.1) (q6 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,o6,w4]
  . exact Fi h1 h2 h3 h4
  . exact Fj h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [o6]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (C6 h1 h2).1
 have hadd:=H8 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h9 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Ea hwf_a hwf_b isOr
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
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    g3 (b4 M_l) (c8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f6 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+c9 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:c9 ws l=a7 a.c l+a7 b.c l+c9 r l:=by
   rw [J9 hperm l];simp only [c9,List.map_cons,List.sum_cons];omega
  have hsum_nwr:c9 (nw::r) l=a7 nw.c l+c9 r l:=by
   simp only [c9,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases J0 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,I2 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [o6,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,I7 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [o6,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:f6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (l6 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j8,h0];left;simp
         . rw [k7,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [k7,h1,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (l6 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j8,h0];left;simp
         . rw [k7,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j8,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [k7,h1,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Fh hca1 hcb1).2 hone
      rw [o6] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:c9 (nw::b::r) l=a7 b.c l+c9 (nw::r) l:=by
    simp only [c9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:c9 (nw::a::r) l=a7 a.c l+c9 (nw::r) l:=by
    simp only [c9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:c9 (nw::a::b::r) l=a7 a.c l+a7 b.c l+c9 (nw::r) l:=by
    simp only [c9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Dw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List H} {a nw:H}
  (hwf_a:b2 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ c8 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:k0 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  k0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=n1 hwf_a
 have hsub0:=h9 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    g3 (b4 M_l) (c8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f6 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+c9 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:c9 ws l=a7 a.c l+c9 r l:=by
   rw [J9 hperm l];simp only [c9,List.map_cons,List.sum_cons]
  have hsum_nwr:c9 (nw::r) l=a7 a.c l+c9 r l:=by
   simp only [c9,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases J1 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,I2 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,I9 hr_av ha' hz',?_,by omega⟩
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
    have hz_in:f6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w1 (hL_sub _ hmem)]
     rcases (l6 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=h9 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:c9 (nw::a::r) l=a7 a.c l+c9 (nw::r) l:=by
    simp only [c9,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Fr {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ f9 (b4 p.1) (c8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List H}
  (hnd:(ws.map H.tt).Nodup) (hwf:∀ w ∈ ws,b2 M pairs lanes w)
  (hinv:k0 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:g7 (b4 M) (c8 M) target nb.toNat ls zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map H.tt≠[target]) :
  ∃ (c:I) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     a5 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ j1 M (2^pairs.length - 1) (e2 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ j1 M (2^pairs.length - 1) (e2 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ m6 M (2^pairs.length - 1) (e2 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,b2 M pairs lanes w) /\
    k0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    g7 (b4 M) (c8 M) target nb'.toNat c.ls zs' (c.ws.map H.tt).toFinset:=by
 have htr:=l5 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=x9 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=e2 lanes.length
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (o2 lanes.length pz hinv.1).mp (y3 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:d6 (b4 M) (c8 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List H),
    (cws.map H.tt).Nodup->(∀ w ∈ cws,b2 M pairs lanes w) ->
    (cws.map H.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ p7 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold p7;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=I6 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=y0 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=l5 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=k4 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map H.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map H.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg H.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:H} {l0 l1 post:List H},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map H.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      g7 (b4 M) (c8 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List H,(cws.map H.tt).Nodup->(∀ w ∈ cws,b2 M pairs lanes w) ->
       (cws.map H.tt).toFinset=insert z rest->a5 d cws=m60) ->
      ∃ c ∈ j1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,b2 M pairs lanes w) /\
        k0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        g7 (b4 M) (c8 M) target nu_out c.ls zs' (c.ws.map H.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=l5 htl_por_out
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
     have hwf_a:b2 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b2 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b2 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:l4 M z ws=true :=
      J8 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:q0 ls a.tt b.tt z=true:=Gx ls a.tt b.tt z hpor_ab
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
     have hwf_nw:b2 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Hb hwf_a hwf_b
      . subst hz_eq;exact Hh hwf_a hwf_b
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
     have hli:=Dq (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Ep hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map H.tt).Nodup/\(∀ w ∈ cws,b2 M pairs lanes w) /\
       (cws.map H.tt).toFinset=insert z rest/\cws.length<=k+3:=by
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
        have hlen_c:(nw::r).length<=k+3:=by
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
        have hlen_c:(nw::b::r).length<=k+3:=by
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
        have hlen_c:(nw::a::r).length<=k+3:=by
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
        have hlen_c:(nw::a::b::r).length<=k+3:=by
         rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':k0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=y3 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [o2 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(o2 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a7 cpz l<=a7 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=n1 hwf_a;have hbc_bl:=n1 hwf_b
       have h31:∀ j < lanes.length,31<=a7 pz0 j:=by
        intro j hj
        have hq:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(n1 hwf_nw).2 j hj |>.1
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
     have hcut:a5 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a5 d l0)) (a5 d l1)) (a5 d post)=a5 d r:=by
      simp [r,y5,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ l8 M m60 gd d (k+3) ws.length ls pz ws a b (b6 d a) (b6 d b)
       (Nat.lor (Nat.lor 0 (a5 d l0)) (a5 d l1)) r post isOr:=by
      unfold l8
      have hpor':q0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f7,d7,← hz_eq] using hpor_b
      have hfr':l4 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f7,d7,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a5 d l0)) (a5 d l1)) (a5 d post)) (if d then zs1 else zs0) =
        b6 d nw|||a5 d r:=by
       rw [hbase_cut,d7,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:H)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a5 d l0)) (a5 d l1)) (a5 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        b6 d nw|||a5 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f7,d7,n7] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (b6 d nw|||a5 d r) m60=true:=by simpa [Nat.beq_eq,k8] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (b6 d nw|||a5 d r) (b6 d b)) m60=true:=by
         rw [Nat.beq_eq,d7,← hcut,k8,k8]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (b6 d nw).testBit i <;> cases (a5 d r).testBit i <;> cases (b6 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (b6 d nw|||a5 d r) (b6 d a)) m60=true:=by
         rw [Nat.beq_eq,d7,← hcut,k8,k8]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (b6 d nw).testBit i <;> cases (a5 d r).testBit i <;> cases (b6 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Ed l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:m8 (l0.reverse++[]) l1.reverse post=r:=by simp [m8,r]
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
    . have hcut_ws:a5 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact C0 hp hwf htr
         | true=>simp at hnb0
       . exact y0 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:g7 (b4 M) (c8 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact Dy htl_por hclen
      have hcut_child:∀ (cws:List H),(cws.map H.tt).Nodup->(∀ w ∈ cws,b2 M pairs lanes w) ->
        (cws.map H.tt).toFinset=insert z rest->a5 false cws=m60:=fun cws _ hwfc hfc =>
       C0 hp hwfc (hfc ▸ l5 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=L1 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (K8 M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=L1 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>y1 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (K8 M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>y1 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:g7 (b4 M) (c8 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=l5 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=k4 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map H.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length<=k+3:=by
      rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:l4 M z ws=true :=
      J8 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:r6 ls a.tt z=true:=Gm ls a.tt z (by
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
     have hwf_a:b2 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,b2 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:H:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:b2 M pairs lanes nw:=by
      subst hzeq
      exact Hc (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
     have hli:=Dw (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
     have hwfc:∀ w ∈ cws,b2 M pairs lanes w:=by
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
     have hlen_c:cws.length<=k+3:=by
      rw [← List.length_map H.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
     have hcpz_gd:cpz&&&gd=gd:=y3 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [o2 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(o2 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=n1 hwf_a
        have hsa:=h9 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:a5 false cws=m60:=C0 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (a5 false l0)) (a5 false post)=a5 false r:=by
      simp [r,y5]
     have hun:⟨z,cpz,cws⟩ ∈ q8 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a5 false l0)) r post:=by
      unfold q8
      have hpor':r6 ls a.tt (Nat.xor M a.tt)=true:=by simpa [n7,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':l4 M (Nat.xor M a.tt) ws=true:=by simpa [n7,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:H)=nw:=by
       simp [nw,hzeq]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a5 false l0)) (a5 false post)) (Nat.land a.hi a.s1) =
        b6 false nw|||a5 false r:=by
       rw [hbase_cut,d7,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (b6 false nw|||a5 false r) m60=true:=by simpa [Nat.beq_eq,k8] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (b6 false nw|||a5 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,d7,← hcut0,k8,k8]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((b6 false nw).testBit i||(a5 false r).testBit i||(b6 false a).testBit i) =
             ((b6 false nw).testBit i||((b6 false a).testBit i||(a5 false r).testBit i))
         cases (b6 false nw).testBit i <;> cases (a5 false r).testBit i <;> cases (b6 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ m6 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ m6 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Ff l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Ez {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ f9 (b4 p.1) (c8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List H),
   (ws.map H.tt).Nodup->(∀ w ∈ ws,b2 M pairs lanes w) ->
   k0 avM_fn lanes k nb.toNat pz ws ->
   g7 (b4 M) (c8 M) target nb.toNat ls zs (ws.map H.tt).toFinset ->
   zs.length<=k ->
   U M target (M^^^target) (2^pairs.length - 1) (e2 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=x9 hnd hpor
  simp [U,K6,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   exact J2 hnd (l5 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    exact Et hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (l5 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    change w8 M target (2^pairs.length - 1) (e2 lanes.length) (k+2)
     (U M target (M^^^target) (2^pairs.length - 1) (e2 lanes.length) (k+2) false)
     (U M target (M^^^target) (2^pairs.length - 1) (e2 lanes.length) (k+2) true)
     nb ls pz ws=true
    have hst:=L2 M target (2^pairs.length - 1) (e2 lanes.length) (k+2)
     (U M target (M^^^target) (2^pairs.length - 1) (e2 lanes.length) (k+2) false)
     (U M target (M^^^target) (2^pairs.length - 1) (e2 lanes.length) (k+2) true)
     nb ⟨ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map H.tt=[target]
    . left;simp [K6,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Fr hp hL_ok hnd hwf hinv hpor hle hg
      simp only [He]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (a5 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def k9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*k9 tt rest
def l3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*l3 tt rest
lemma Ej (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w5 (k9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [k9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold k9
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*k9 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f7] using he
    | succ l =>
     rw [j6]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*k9 tt rest)/64 =
       k9 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ek (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w5 (l3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [l3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold l3
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l3 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f7] using he
    | succ l =>
     rw [j6]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*l3 tt rest)/64 =
       l3 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma y9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List H} (hwf:∀ w ∈ ws,b2 M pairs lanes w) (hlen:ws.length<=63) :
  d1 ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (d1 ws) l=c9 ws l/\c9 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d1,c9,y7],by simp [c9]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b2 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=n1 hwf_w
  have hadd:=H8 lanes.length w.c (d1 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+d1 rest) l=a7 w.c l+c9 rest l /\
   a7 w.c l+c9 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def f4:ℕ:=36
def a3:ℕ:=68719476735
def d0:ℕ:=15804829316
lemma Gk:a3=2^f4 - 1:=by decide +kernel
lemma t4 (r:ℕ):a3.testBit r=decide (r < f4):=by
 rw [Gk,Nat.testBit_two_pow_sub_one]
def L4:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Ig (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def n6:List (List Bool):=L4.map Ig
def T:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def G0 (M:ℕ):Finset ℕ:=(T.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a2 (M k:ℕ):Prop:=¬ f9 (b4 M) (c8 M) (d0&&&M) k 1 (G0 M)
def u0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:H):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (g5 pairs w.tt)&&Nat.beq w.hi (g9 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (k9 w.tt lanes)&&Nat.beq w.b (l3 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def u7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=g5 pairs w
 let hi:=g9 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=k9 w lanes
 let b:=l3 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def l7:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then l7 xs acc else l7 xs (x::acc)
lemma C5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (h:u0 M pairs lanes w=true):b2 M pairs lanes w:=by
 unfold u0 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f7,d7,n7] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Ej w.tt lanes
 . rw [hb];exact Ek w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c7 (H:List (List Bool)) (i:ℕ):ℕ:=n8 (H.map fun w=>w.getD i false)
theorem Fk (H:List (List Bool)) (i r:ℕ) :
  (H.map fun w=>w.getD i false).getD r false=(H.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases H[r]? <;> simp
theorem m2 (H:List (List Bool)) (i r:ℕ) :
  (c7 H i).testBit r=(H.getD r []).getD i false:=by
 rw [c7,C4,Fk]
theorem C8 {H:List (List Bool)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem C7 {H:List (List Bool)} {r:ℕ} (h:H.length<=r):H.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Fm {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Fl {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem K4 (H:List (List Bool)) (g:Gate) (r:ℕ) :
  (H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < H.length
 . simp [h]
 . simp [h]
theorem D0 {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c7 (H.map (fun w=>step w g)) i=c7 H i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m2,m2,K4]
 by_cases h:r < H.length
 . simp only [h,↓reduceIte];rw [Fm (by rw [hl _ (C8 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [C7 (Nat.le_of_not_lt h)]
theorem Ft {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) {i:ℕ}
  (hi:L<=i):c7 H i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m2,Nat.zero_testBit]
 by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (C8 h)];exact hi)
 . rw [C7 (Nat.le_of_not_lt h)];rfl
theorem Go {H:List (List Bool)} (hN:H.length=f4) (i r:ℕ) (hr:f4<=r) :
  (c7 H i).testBit r=false:=by
 rw [m2,C7 (by omega)];rfl
lemma K9 {x:ℕ} (hx:∀ r,f4<=r->x.testBit r=false):x&&&a3=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,t4]
 by_cases h:r < f4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma L6 {x:ℕ} (hx:∀ r,f4<=r->x.testBit r=false):x|||a3=a3:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,t4]
 by_cases h:r < f4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def D1 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem n5 {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=f4) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < f4->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i false)) /\
   (f4<=r->z.testBit r=false)) :
  c7 (H.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m2,K4]
 by_cases h:r < H.length
 . simp only [h,↓reduceIte]
   have:=Fl (w:=H.getD r []) (g:=g)
   rw [hl _ (C8 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def M0:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def m3 (gs:List Gate):ℕ :=
 (gs.filter fun g=>M0 g.op).length
lemma Do (C:Circuit):m3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold m3 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Fw {H:List (List Bool)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=f4) (av:Finset ℕ) (hinv:∀ i,f6 a3 av (c7 H i))
  (g:Gate) (hg:D1 g) :
  ∃ z,(f6 a3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b4 a3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ c8 a3 a)) /\
   c7 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Go hN
 have hmk:∀ r,f4<=r->a3.testBit r=false:=fun r hr=>by rw [t4];simp;omega
 have hmk':∀ r,r < f4->a3.testBit r=true:=fun r hr=>by rw [t4];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a3,Or.inl (Or.inr (Or.inl rfl)),n5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),n5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a3,Or.inl (Or.inr (Or.inl rfl)),n5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c7 H i,Or.inl (hinv i),n5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m2,GateOp.eval],hi i r⟩
  . refine ⟨c7 H i,Or.inl (hinv i),n5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m2,GateOp.eval],hi i r⟩
  . refine ⟨a3^^^c7 H i,?_,n5 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a3^^^c7 H i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a3^^^c7 H i=a3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c7 H i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m2,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c7 H i&&&c7 H j,?_,n5 hl hN _ _ ?_⟩
    . by_cases hz0:c7 H i&&&c7 H j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c7 H i&&&c7 H j=a3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,K9 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,K9 (hi i)];exact hinv i
            . by_cases he:c7 H i=c7 H j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m2,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c7 H i|||c7 H j,?_,n5 hl hN _ _ ?_⟩
    . by_cases hz0:c7 H i|||c7 H j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c7 H i|||c7 H j=a3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,L6 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,L6 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c7 H i=c7 H j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m2,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a3^^^c7 H i,?_,n5 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a3^^^c7 H i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a3^^^c7 H i=a3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c7 H i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m2,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def w6 (gs:List Gate) (H:List (List Bool)):List (List Bool) :=
 gs.foldl (fun H g=>H.map (fun w=>step w g)) H
theorem Gc (gs:List Gate) :
  ∀ H,w6 gs H=H.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro H;simp [w6]
 | cons g gs ih=>intro H;show w6 gs (H.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Gd (gs:List Gate) (hg:∀ g ∈ gs,D1 g)
  (ht0:d0≠0) (ht1:d0≠a3) :
  ∀ (L:ℕ) (H:List (List Bool)) (av:Finset ℕ),(∀ w ∈ H,w.length=L)->H.length=f4 ->
   (∀ i,f6 a3 av (c7 H i))->∀ o,c7 (w6 gs H) o=d0 ->
   f9 (b4 a3) (c8 a3) d0 gs.length (m3 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Fw hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(H.map (fun w=>step w g)).length=f4:=by simp [hN]
  have hnc_le:m3 gs<=m3 (g::gs):=by
   unfold m3;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f6 a3 av (c7 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [D0 hl g hi];exact hinv i
    exact Or.inl (q5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f6 a3 (insert z av) (c7 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D0 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     q5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f6 a3 (insert z av) (c7 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [D0 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:m3 (g::gs)=m3 gs+1:=by
     unfold m3;rw [List.filter_cons,if_pos (by simp [M0,hnot])];simp
    have hsub:m3 (g::gs) - 1=m3 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Hi:n6.length=f4:=by decide +kernel
lemma L9:∀ w ∈ n6,w.length=12:=by decide +kernel
lemma v7:d0≠0/\d0≠a3/\d0&&&a3=d0:=by decide +kernel
lemma Gs:(List.range 12).all (fun i =>
  let x:=c7 n6 i
  Nat.beq x 0||Nat.beq x a3||(T.map (fun u=>Nat.land u a3)).contains x)=true:=by decide +kernel
lemma Gr:n8 (L4.map (fun p=>(15804829316:ℕ).testBit (6*p.1.val+p.2.val)))=d0:=by decide +kernel
def o9 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Eu (i j w k:Nat) :
  (o9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [o9]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [o9,if_pos h] using h
   . simp only [o9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [o9,if_pos h] using h.symm
   . simp only [o9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold o9
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def g2:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>o9 i j (g2 xs w)
def C2:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (C2 xs)
theorem v5 (xs:List (Nat×Nat)) (w k:Nat) :
  (g2 xs w).testBit k=w.testBit (C2 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Eu i j _ k).trans (ih _)
theorem Er (xs:List (Nat×Nat)):Function.Injective (g2 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(C2 xs).surjective k
 simpa only [v5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Eq (xs:List (Nat×Nat)) (a b:Nat) :
  g2 xs (a&&&b)=g2 xs a&&&g2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v5,Nat.testBit_land]
theorem Fa (xs:List (Nat×Nat)) (a b:Nat) :
  g2 xs (a|||b)=g2 xs a|||g2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v5,Nat.testBit_lor]
theorem Es (xs:List (Nat×Nat)) (a b:Nat) :
  g2 xs (a^^^b)=g2 xs a^^^g2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v5,Nat.testBit_xor]
theorem El (xs:List (Nat×Nat)):g2 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v5]
theorem Dz (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f9 (b4 m) (c8 m) g k nu s ->
  f9 (b4 (g2 xs m)) (c8 (g2 xs m))
   (g2 xs g) k nu (s.image (g2 xs)):=by
 let f:=g2 xs
 have fi:Function.Injective f:=Er xs
 have z0:f 0=0:=El xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Eq xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fa xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Es xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g4 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def J (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f9 (b4 M) (c8 M) (d0&&&M) k 1 (g4 M A)
def p4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::p4 xs (am/2) else p4 xs (am/2)
def F (am:ℕ):List ℕ:=p4 T am
theorem En {M k:ℕ} (h:a2 M k):J M T k:=h
theorem J3 {M k:ℕ} (h:J M T k):a2 M k:=h
theorem Gf {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g4 M A ⊆ g4 M A':=by
 intro x hx
 simp only [g4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem H7 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':J M A' k):J M A k :=
 fun hb=>h' (v8 hb (Gf h))
theorem Ee {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':J M A' k):J M A k :=
 H7 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem y4 (L:List ℕ):∀ (am a:ℕ),a ∈ p4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [p4] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [p4] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Dp (am:ℕ) {M k:ℕ} (h:a2 M k):J M (F am) k :=
 H7 (fun a ha=>y4 T am a ha) h
def a1 (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ g4 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g7 (b4 M) (c8 M) (d0&&&M) 1 0 zs S
theorem B5 {M K:ℕ} {A:List ℕ} (h:a1 M A K []) :
  J M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Ey hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Fg (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:a1 M A' K req) (h2:a1 M A K (w::req)):a1 M A K req:=by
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
   simp only [g4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def w9 (M:ℕ) (req:List ℕ) (l:List H):Bool :=
 req.all (fun r=>(l.map H.tt).contains (Nat.land r M))
def V (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List H :=
 let pairs:=m4 M target (List.range f4)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (l7 raw []).map (u7 pairs lanes)
def q7 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List H)
  (A:List ℕ):Bool :=
 let pairs:=m4 M target (List.range f4)
 Nat.beq (Nat.land M a3) M &&
 Nat.beq target (Nat.land d0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e2 lanes.length) &&
 Nat.beq binit (g1 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d0 p.1) 0&&!Nat.beq (Nat.land d0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map H.tt).Nodup &&
 inpw.all (u0 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map H.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Y (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=m4 M target (List.range f4)
 Nat.beq (Nat.land M a3) M &&
 Nat.beq target (Nat.land d0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e2 lanes.length) &&
 Nat.beq binit (g1 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d0 p.1) 0&&!Nat.beq (Nat.land d0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Fc (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List H)
  (A:List ℕ) :
  q7 M target ngoal m60 guard binit K lanes inpw A =
   (Y M target ngoal m60 guard binit K lanes &&
   decide (inpw.map H.tt).Nodup &&
   inpw.all (u0 M (m4 M target (List.range f4)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map H.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem K2:∀ (xs acc:List ℕ) (y:ℕ),y ∈ l7 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [l7]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [l7,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [l7,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Fd:∀ (xs acc:List ℕ),acc.Nodup->(l7 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [l7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [l7,if_pos hc];exact ih acc h
  . rw [l7,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem If (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(u7 pairs lanes w).tt=w:=rfl
theorem Gb (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (u7 pairs lanes)).map H.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,If]
theorem K7 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (V M target lanes A).map H.tt =
   l7 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Gb _ _ _
theorem Fv {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u0 M pairs lanes (u7 pairs lanes y)=true:=by
 have e:u0 M pairs lanes (u7 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (g5 pairs y) (g5 pairs y)&&Nat.beq (g9 pairs y) (g9 pairs y) &&
   Nat.beq (Nat.xor (g5 pairs y) (g9 pairs y)) (Nat.xor (g5 pairs y) (g9 pairs y)) &&
   Nat.beq (Nat.land (g5 pairs y) (Nat.xor (g5 pairs y) (g9 pairs y)))
    (Nat.land (g5 pairs y) (Nat.xor (g5 pairs y) (g9 pairs y))) &&
   Nat.beq (k9 y lanes) (k9 y lanes)&&Nat.beq (l3 y lanes) (l3 y lanes) &&
   Nat.beq (Nat.lor (k9 y lanes) (l3 y lanes))
    (Nat.lor (k9 y lanes) (l3 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem K5 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:H}
  (hw:w ∈ V M target lanes A) :
  ∃ x ∈ A,w=u7 (m4 M target (List.range f4)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [V,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(K2 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem J6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Y M target ngoal m60 guard binit K lanes=true) :
  q7 M target ngoal m60 guard binit K lanes (V M target lanes A) A=true:=by
 rw [Fc,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [K7];exact Fd _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=K5 hw
   exact Fv (by rw [f7,f7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((V M target lanes A).map H.tt).contains (Nat.land x M))=true
   rw [K7]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (K2 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=K5 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Gi ha hl
theorem Em {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:a1 M A K req'):a1 M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem K1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List H}
  {A req:List ℕ}
  (hchk:q7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>w9 M req l&&r4 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g7 (b4 M) (c8 M) target 1 0 zs (l.map H.tt).toFinset) :
  a1 M A K req:=by
 unfold q7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f7,n7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=m4 M target (List.range f4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K0 M target (List.range f4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ f9 (b4 p.1) (c8 p.1) (target&&&p.1) (p.2 - 1) 1 (g4 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d0&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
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
 have hwf_l:∀ w ∈ l,b2 M pairs lanes w:=fun w hw =>
  C5 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map H.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g7 (b4 M) (c8 M) target 1 0 zs (l.map H.tt).toFinset:=hl_fs ▸ hpor
 have htr':=l5 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=k4 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=B8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=y9 hwf_l (by omega)
 have hsub_bi:=h9 lanes.length (g1 K lanes) (d1 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k0 (fun M'=>g4 M' A) lanes K 1 (binit - d1 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g4 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
  exact y3 (avM_fn:=fun M'=>g4 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=y1 hpairs hwf_l htr'
    rw [hl,t7] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < f4,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < f4
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,t4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < f4,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < f4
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
         rw [Nat.testBit_land,t4] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,m4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:r4 m60 guard binit K l=true:=by
  unfold r4
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact y1 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact y0 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact I6 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:w9 M req l=true:=by
  simp only [w9,List.all_eq_true,f7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>w9 M req l&&r4 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Eb {K m:ℕ}
  (hprop:T.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (h:a1 a3 (F m) K (F m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ g7 (b4 a3) (c8 a3) d0 1 0 zs (F m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ F m):x&&&a3=x/\x≠0/\x≠a3:=by
  have hp:=List.all_eq_true.mp hprop x (y4 T m x hx)
  simpa [Bool.and_eq_true,f7,and_assoc] using hp
 have ht:d0&&&a3=d0:=v7.2.2
 rw [← ht]
 apply h zs (F m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem b3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':J M A' k):J M A k:=Ee h h'
theorem a6 (am:ℕ) {M k:ℕ} (h:a2 M k):J M (F am) k:=Dp am h
theorem a4 {M k:ℕ} (h:a2 M k):J M T k:=h
theorem a8 {M k:ℕ} (h:J M T k):a2 M k:=h
theorem f2 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a1 M A' K req) (h2:a1 M A K (w::req)):a1 M A K req:=Fg w hA h1 h2
theorem f1 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:a1 M A K req'):a1 M A K req:=Em hsub h
theorem x8 {M K:ℕ} {A:List ℕ} (h:a1 M A K []):J M A K:=B5 h
theorem B {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem E {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
def z3 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma H3 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ z3 M A<->x ∈ g4 M A:=by
 simp only [z3,g4,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f7]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (g2 xs M) M' &&
 Nat.beq (g2 xs (Nat.land d0 M)) (Nat.land d0 M') &&
 (z3 M A).all (fun x=>(z3 M' A').contains (g2 xs x))
theorem O {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:J M' A' k):J M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f7,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Dz xs M (d0&&&M) k 1 (g4 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply v8 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact H3.mp (h12 x (H3.mpr hx))
lemma C1:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(p4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold p4
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (y4 xs (m/2) x hmem),C1 xs (m/2) hnd.2⟩
  . exact C1 xs (m/2) hnd.2
def b7 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a3) M_sub &&
 !Nat.beq (Nat.land d0 M_sub) 0 &&
 !Nat.beq (Nat.land d0 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>c5 M_sub u)).length+K_sub)
theorem b9 {M_sub K_sub K m:ℕ}
  (hprop:T.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (hnd:T.Nodup)
  (hKill:b7 M_sub K_sub K (F m)=true)
  (hL:J M_sub (F m) K_sub) :
  a1 a3 (F m) K (F m):=by
 unfold b7 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f7] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:d0&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:d0&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:d0&&&a3=d0:=v7.2.2
 have valid {x:ℕ} (hx:x ∈ F m):x&&&a3=x/\x≠0/\x≠a3:=by
  have hp:=List.all_eq_true.mp hprop x (y4 T m x hx)
  simpa [Bool.and_eq_true,f7,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(F m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [g4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=l5 hpor
 have hav_fs:∀ t ∈ (F m).toFinset,f6 M_sub (g4 M_sub (F m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=H4 hM_sub ht0 ht1 zs 1 (F m).toFinset (g4 M_sub (F m)) htr hav_fs
 have hnd_m:(F m).Nodup:=C1 T m hnd
 have hflt_eq:((F m).toFinset.filter (fun w=>c5 M_sub w=true)) =
   ((F m).filter (fun w=>c5 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((F m).toFinset.filter (fun w=>c5 M_sub w=true)).card =
   ((F m).filter (fun w=>c5 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc<=K_sub:=by omega
 exact hL (C3 hbm hmc_le_k (le_refl 1))
def t6 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List H->List ℕ->ℕ->ℕ->ℕ->List H->List I
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List I) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List I) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (n4 m60 l) (Nat.beq len K))
       (Nat.beq (a5 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List I) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List I)
       (Bool.rec (motive:=fun _=>List I) []
        (t6 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List I) []
       (t1 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List I) []
         (t1 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List I) []
           (t6 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def X (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List H):List I :=
 t6 m60 guard K req M inpw (h8 true inpw) 0 binit 0 []
lemma Fs (l1 l2:List H):d1 (l1++l2)=d1 l1+d1 l2:=by
 induction l1 with
 | nil=>simp [d1]
 | cons w ws ih=>change w.c+d1 (ws++l2)=(w.c+d1 ws)+d1 l2;omega
lemma Ge {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:H}
  (hw:b2 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,k6,k5]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma B6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List H} (hwf:∀ w ∈ ws,b2 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) :
  (a5 d ws).testBit r=false:=by
 rw [n2]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Ge (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma H5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List H} (hwf:∀ w ∈ ws,b2 M pairs lanes w) (h:a5 false ws=2^pairs.length - 1) :
  a5 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,n2,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [n2,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length<=r:=by omega
   rw [B6 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma H1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List H} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,b2 M pairs lanes w) (hwfw:∀ w ∈ ws,b2 M pairs lanes w)
  (hfull:a5 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (a5 true l1) (a5 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((a5 true l1)|||(a5 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,y5,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [n2,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(a5 true ws).testBit r=true:=by
      rw [n2,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length<=r:=by omega
   rw [B6 hwf1 r hge,B6 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Ei {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K<=15) (hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=16+K)
  {p q:List H} (hwf_p:∀ w ∈ p,b2 M pairs lanes w) (hwf_q:∀ w ∈ q,b2 M pairs lanes w)
  (hlen:(p++q).length<=K+1)
  (hg:(g1 K lanes - d1 (p++q))&&&e2 lanes.length=e2 lanes.length) :
  (g1 K lanes - d1 p)&&&e2 lanes.length=e2 lanes.length:=by
 have hbi:=B8 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,b2 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=y9 hwf_pq (by omega)
 have hsc_p:=y9 hwf_p (by simp at hlen;omega)
 have hsub_pq:=h9 lanes.length (g1 K lanes) (d1 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=h9 lanes.length (g1 K lanes) (d1 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [o2 lanes.length _ hsub_pq.1] at hg
 rw [o2 lanes.length _ hsub_p.1]
 intro idx hidx
 have h1:=hg idx hidx
 rw [hsub_pq.2 idx hidx,(hsc_pq.2 idx hidx).1] at h1
 rw [hsub_p.2 idx hidx,(hsc_p.2 idx hidx).1]
 have hle_sl:c9 p idx<=c9 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
  induction p with
  | nil=>simp [c9]
  | cons w ws ih=>simp only [List.cons_append,c9];exact Nat.add_le_add_left ih _
 omega
lemma H2 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K<=15) (hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws acc l2:List H),
   l2.Sublist ws ->
   ((acc.reverse++ws).map H.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,b2 M pairs lanes w) ->
   w9 M req (acc.reverse++l2)=true ->
   r4 (2^pairs.length - 1) (e2 lanes.length) (g1 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g1 K lanes - d1 (acc.reverse++l2),acc.reverse++l2⟩:I) ∈
    t6 (2^pairs.length - 1) (e2 lanes.length) K req M ws (h8 true ws)
     acc.length (g1 K lanes - d1 acc.reverse) (a5 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold r4 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f7] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:a5 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact H5 hwf hnc
  unfold t6
  have hcond1:(!acc.isEmpty&&Nat.beq (a5 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (n4 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (a5 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [g8,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [g8,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [g8,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,g1 K lanes - d1 acc.reverse,acc.reverse⟩:I) ∈
   Bool.rec (motive:=fun _=>List I) [] [⟨0,g1 K lanes - d1 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (n4 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (a5 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,b2 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:b2 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,b2 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,b2 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold r4 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f7] at hok_u
  have hcut_full:a5 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact H5 hwf_l hnc
  rw [y6 true (w::ws)]
  unfold t6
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
   have hsuf_ok:Nat.lor (a5 true acc.reverse) (a5 true ws)=2^pairs.length - 1 :=
    H1 hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,g8,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map H.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map H.tt)
   have hwf':∀ x ∈ acc.reverse++ws,b2 M pairs lanes x:=fun x hx=>by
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
    rw [List.reverse_cons,Fs];change d1 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (g1 K lanes - d1 acc.reverse) w.c =
     g1 K lanes - d1 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,b2 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',b2 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(g1 K lanes - d1 (w::acc).reverse)&&&e2 lanes.length =
     e2 lanes.length:=by
    apply Ei hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (a5 true acc.reverse) w.s1=a5 true (w::acc).reverse:=by
    rw [List.reverse_cons,y5]
    change (a5 true acc.reverse)|||w.s1=(a5 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (a5 true (w::acc).reverse) (a5 true ws)=2^pairs.length - 1:=by
    apply H1 hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,g8,↓reduceIte,M3,hpz_eq,f7,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map H.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,b2 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Fb {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List H}
  {A req:List ℕ}
  (hchk:q7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:(X m60 guard binit K req M inpw).all
   (fun s=>!U M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K req:=by
 have hchk0:=hchk
 unfold q7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f7,n7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=m4 M target (List.range f4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K0 M target (List.range f4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ f9 (b4 p.1) (c8 p.1) (target&&&p.1) (p.2 - 1) 1 (g4 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d0&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,b2 M pairs lanes w:=fun w hw=>C5 (hwf_inpw w hw)
 apply K1 hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d1 l,l⟩:I) ∈ X m60 guard binit K req M inpw:=by
  unfold X
  rw [hm60,hguard,hbinit]
  have h1:=H2 hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d1,a5] using h1
 have hwf_l:∀ w ∈ l,b2 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map H.tt).Nodup:=hnd_inpw.sublist (hl_sub.map H.tt)
 have htr':=l5 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=k4 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=B8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=y9 hwf_l (by omega)
 have hsub_bi:=h9 lanes.length (g1 K lanes) (d1 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k0 (fun M'=>g4 M' A) lanes K 1 (binit - d1 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g4 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have h1:=Ez (avM_fn:=fun M'=>g4 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d1 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d1 l,l⟩ hmem_gen
 change !U M target ngoal m60 guard K true 0 (binit - d1 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem d2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:(X m60 guard binit K req M (V M target lanes A)).all
   (fun s=>!U M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K req :=
 Fb (J6 hchk) hL hRoots
theorem a9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:(X m60 guard binit K [] M (V M target lanes A)).all
   (fun s=>!U M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  J M A K :=
 B5 (d2 hchk hL hRoots)
theorem g0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a2 p.1 (p.2 - 1))
  (hRoots:(X m60 guard binit K [] M (V M target lanes T)).all
   (fun s=>!U M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a2 M K :=
 J3 (a9 hchk (fun p hp=>En (hL p hp)) hRoots)
theorem Fp {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:Y a3 d0 ngoal m60 0 0 K []=true)
  (hprop:T.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (hcov:(X m60 0 0 K [] a3 (V a3 d0 [] T)).all
   (fun s=>masks.any (fun m=>s.ws.map H.tt==F m))=true)
  (every:∀ m ∈ masks,a1 a3 (F m) K (F m)) :
  a2 a3 K:=by
 have hchkA:=J6 (A:=T) hchk
 have hchk0:=hchkA
 unfold q7 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f7,n7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=m4 a3 d0 (List.range f4)
 have hwf_all:∀ w ∈ V a3 d0 [] T,b2 a3 pairs [] w :=
  fun w hw=>C5 (hwf_inpw w hw)
 apply J3
 apply B5
 apply K1 hchk0 Z
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (V a3 d0 [] T):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d1 l,l⟩:I) ∈
   X m60 0 0 K [] a3 (V a3 d0 [] T):=by
  unfold X
  have h1:=H2 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (V a3 d0 [] T) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,e2,g1] using hok_l)
  rw [hm60]
  simpa [d1,a5,e2,g1] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d1 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Eb hprop (every m hm) zs hz hp
abbrev ac:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev ad:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ae:=0x7ffffffffffffffffffffffff
abbrev af:=66588503998
abbrev ag:=67645734912
abbrev ah:=34905131040
abbrev ai:=17452565520
abbrev aj:=0xffffffffffffffff
abbrev ak:=0x7fffffffffffffff
abbrev al:=15033077380
abbrev an:=0x7ffffffff
abbrev ao:=8726282760
abbrev ap:=0xfffffffffffffffffffffffff
abbrev aq:=68702961663
abbrev ar:=0xfffffffffffffff
abbrev au:=4363141380
abbrev aw:=32220243870
abbrev ax:=51555426618
abbrev ay:=40812308902
abbrev az:=0xffffffffffffffffffffffff
abbrev bc:=2181570690
abbrev bd:=0x820820820
abbrev be:=0x20820820820820820820
abbrev bf:=511305630
abbrev bg:=0xfffffffff
abbrev bh:=0x20820820
abbrev bi:=15804305028
abbrev bj:=369190294
abbrev bk:=0x20820820820820
abbrev bl:=0x7ffffffffffffffffffffff
abbrev bn:=369100182
abbrev bo:=0x820820820820820
abbrev bp:=255651855
abbrev bq:=251720655
abbrev br:=58902408576
abbrev bs:=369100160
abbrev bt:=1056964608
abbrev bu:=0xffffffffffffff
abbrev bv:=0x20820820820
abbrev bw:=52898656635
abbrev bx:=49404370990
abbrev bz:=15032944260
abbrev bL:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bR:=374957440
abbrev ca:=32220241950
abbrev cb:=0xffffffff
abbrev cc:=100663686
abbrev cd:=64424759100
abbrev ce:=47256354860
abbrev cf:=238608398
abbrev cg:=235439748
abbrev ch:=100664452
abbrev ci:=234939278
abbrev cj:=64440487740
abbrev ck:=64424755260
abbrev cl:=385877463
abbrev cm:=58902187392
abbrev cn:=51254587439
abbrev co:=17187299610
abbrev cp:=15033073668
abbrev cq:=12885069316
abbrev cr:=0x820820820820
abbrev cs:=0x7fffffffffffffffffffffffffffffffffff
abbrev ct:=503439390
abbrev cu:=235438084
abbrev cv:=234914436
abbrev cw:=0x20820820820820820
abbrev cx:=32220243840
abbrev cy:=511305600
abbrev cz:=374865942
abbrev da:=503441310
abbrev db:=66588500030
abbrev dc:=57797512512
abbrev dd:=41876093376
abbrev de:=40802191782
abbrev df:=32212379550
abbrev dg:=15036112910
abbrev dh:=275865882
abbrev di:=0x7fffffffffffff
abbrev dj:=51266908207
abbrev dk:=45097331370
abbrev dl:=41875933671
abbrev dm:=40812306432
abbrev dn:=30064772892
abbrev dp:=369190272
abbrev dq:=7080643712
abbrev dr:=6444023814
abbrev ds:=6443108484
abbrev dt:=62292467712
abbrev du:=55834791168
abbrev dv:=49392315310
abbrev dw:=42530245095
abbrev dx:=41439725990
abbrev dy:=40802347430
abbrev dz:=511303710
abbrev ea:=453097179
abbrev eb:=443131520
abbrev ec:=238609280
abbrev ed:=920350080
abbrev ee:=66521915261
abbrev ef:=62292471424
abbrev eg:=59978550775
abbrev eh:=58888031616
abbrev ei:=57982283190
abbrev ej:=56720624896
abbrev ek:=45108338730
abbrev el:=45108338688
abbrev em:=41876093415
abbrev en:=38654708004
abbrev eo:=374867328
abbrev ep:=32220120990
abbrev er:=30072112924
abbrev es:=234915460
abbrev et:=102236166
abbrev eu:=101188736
abbrev ev:=100664448
abbrev ew:=251719695
abbrev ex:=67612434494
abbrev ey:=65446874880
abbrev ez:=64440487680
abbrev fa:=62277267130
abbrev fb:=62277267072
abbrev fc:=60144455168
abbrev fd:=59978550720
abbrev fe:=59056029175
abbrev ff:=58902408630
abbrev fg:=58902405174
abbrev fh:=54761045184
abbrev fj:=51821764864
abbrev fk:=50478379055
abbrev fl:=50466061295
abbrev fm:=49404373934
abbrev fo:=49073541165
abbrev fp:=46182349547
abbrev fq:=46171077355
abbrev fr:=40349206848
abbrev fs:=34369200418
abbrev ft:=32220119070
abbrev fu:=32212377630
abbrev fv:=23622321536
abbrev fw:=16106189775
abbrev fx:=15804301316
abbrev fy:=15032942596
abbrev fz:=15032552068
abbrev f0:=10740080640
abbrev f3:=10737585792
abbrev f5:=10737584768
abbrev f8:=587348160
abbrev ga:=7080512640
abbrev gb:=7079988352
abbrev gc:=7079987332
abbrev gf:=6543114630
abbrev gg:=6442585220
abbrev gh:=6442584196
abbrev gi:=1022365440
lemma b8:T.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true:=by decide +kernel
lemma c4:T.Nodup:=by decide +kernel
abbrev Dg:List (ℕ×ℕ):=[]
abbrev Dh:List (ℕ×ℕ):=[]
abbrev Di:List (ℕ×ℕ):=[]
abbrev Dj:=[(3670926,7),(58254,7),(3727374,6),(1573254,4),(49932,4)]
abbrev Ba:List (ℕ×ℕ):=[]
abbrev Bb:List (ℕ×ℕ):=[]
abbrev Bc:=[(910,4)]
abbrev Bd:=[(910,4)]
abbrev Be:=[(10119590,9),(de,7),(dr,5),(dm,6),(en,4),(38664290340,5)]
abbrev Bf:=[(ay,10)]
abbrev Bg:List (ℕ×ℕ):=[]
abbrev Bh:=[(et,4)]
abbrev Bi:=[(47256354816,6)]
abbrev Bj:=[(5768598,7)]
abbrev Bk:=[(469876764,6)]
abbrev Bl:=[(ej,8)]
abbrev Bm:List (ℕ×ℕ):=[]
abbrev Bn:=[(ck,8),(55848422656,8),(ft,8),(fu,8),(ef,9),(21480080640,5)]
abbrev Bo:List (ℕ×ℕ):=[]
abbrev Bp:List (ℕ×ℕ):=[]
abbrev Bq:=[(374956032,4),(5858688,4)]
abbrev Br:List (ℕ×ℕ):=[]
abbrev Bs:=[(170434560,5),(bR,7),(503441280,6),(2663040,5),(374956032,4),(5858688,4)]
abbrev Bt:=[(201375756,5),(et,5),(3727374,6)]
abbrev Bu:=[(117469632,4)]
abbrev Bv:=[(469763840,5),(bs,5),(116508,6),(ct,7),(436315802,5)]
abbrev Bw:=[(1430,4)]
abbrev Bx:=[(58254,6)]
abbrev By:=[(bn,6),(369188886,4)]
abbrev Bz:=[(du,6),(47244820524,6),(47244643116,6),(dn,6),(216372,6),(116508,6),(64424759040,7),(ck,7),(38654855424,4),(en,4),(180268,4),(3380,4),(60129771576,4)]
abbrev Ca:=[(2663040,4)]
abbrev Cb:=[(58254,6),(ci,7),(218157069,5),(184594443,4),(117469632,4)]
abbrev Cc:=[(cd,9),(ck,7),(er,7),(ez,8)]
abbrev Cd:=[(3727374,6)]
abbrev Ce:=[(ej,7),(920128896,6)]
abbrev Cf:=[(cx,9),(ca,9),(ep,9),(cj,10),(5768598,6),(14377014,7),(ef,8)]
abbrev Cg:=[(bn,7)]
abbrev M8:=[(3670926,7),(58254,7),(3993615,7)]
abbrev M9:=[(ck,8),(dt,8),(57996435510,9),(ca,9),(14377014,7)]
abbrev N0:=[(db,11)]
abbrev N1:=[(bn,7)]
abbrev N2:=[(83220,5)]
abbrev N3:=[(bs,5)]
abbrev N4:=[(bs,5)]
abbrev N5:=[(340870400,6),(eo,6),(dp,6)]
abbrev N6:=[(ew,8)]
abbrev N7:=[(2663040,4)]
abbrev N8:=[(6923904,6),(2929344,5)]
abbrev N9:=[(6923904,6)]
abbrev O0:=[(3146508,5),(5768598,6),(116508,6),(58254,6),(7989120,7),(6923930,7)]
abbrev O1:List (ℕ×ℕ):=[]
abbrev O2:List (ℕ×ℕ):=[]
abbrev O3:List (ℕ×ℕ):=[]
abbrev O4:=[(fb,7),(53687299250,7),(27917395610,7),(27917289114,5),(233016,5)]
abbrev O5:=[(er,8),(ez,9),(14380470,9),(fa,9)]
abbrev O6:=[(5768598,7)]
abbrev O7:=[(216372,7),(30064887580,8),(83220,5),(dn,6),(ck,7),(60129771576,4)]
abbrev O8:=[(cd,10)]
abbrev O9:=[(cj,11)]
abbrev P0:=[(40802347392,6),(40802344998,6),(de,6),(158118,6)]
abbrev P1:=[(dy,8),(du,6),(23622321558,6),(216372,6),(23622411670,7),(3380,4)]
abbrev P2:=[(ei,9),(cx,9),(ep,9),(df,9),(cj,10),(du,6),(dn,6),(5768598,6),(ck,7),(dt,7),(ft,7),(fu,7),(ef,8)]
abbrev P3:=[(12884951052,5),(f0,5)]
abbrev P4:=[(dg,9)]
abbrev P5:=[(ca,10)]
abbrev P6:List (ℕ×ℕ):=[]
abbrev P7:=[(10117158,8)]
abbrev P8:=[(7987230,9)]
abbrev P9:=[(6923904,6)]
abbrev Q0:=[(cc,5)]
abbrev Q1:=[(886263040,8),(647653760,8),(bR,8),(905973120,6),(dp,6),(920346624,7)]
abbrev Q2:=[(cx,10)]
abbrev Q3:=[(dn,7),(32212379520,8),(116508,6),(58254,6)]
abbrev Q4:=[(df,10)]
abbrev Q5:=[(3727374,8)]
abbrev Q6:=[(170434560,5),(et,5),(2928640,5),(1835015,5)]
abbrev Q7:=[(cc,5),(58254,6),(bj,7),(503441280,6)]
abbrev Q8:=[(6922240,5),(3670030,5),(2663040,5),(5768598,6),(58254,6)]
abbrev Q9:=[(32212379520,8),(ca,9),(ep,9),(7989150,9),(12884951052,5),(30064887552,6)]
abbrev R0:=[(aw,11)]
abbrev R1:=[(ay,10)]
abbrev R2:List (ℕ×ℕ):=[]
abbrev R3:=[(el,7),(ek,8),(45097328640,5),(f0,5),(dr,5),(10117120,5),(9961510,5),(3727360,5),(3670030,5),(dm,6),(40802344998,6),(11182080,5)]
abbrev R4:=[(bx,10)]
abbrev R5:=[(56706993408,7),(40802191744,5),(fv,5),(bs,5)]
abbrev R6:=[(db,11),(49404185472,8),(45108341376,8),(dy,8),(14380470,9),(7989150,9)]
abbrev R7:=[(3146508,5),(24966,5),(58254,6)]
abbrev R8:=[(de,7),(10119590,8),(40802191744,5),(38664145152,5),(en,5),(6442451334,5),(9439524,5),(10119552,5)]
abbrev R9:=[(ay,10)]
abbrev S0:=[(47244820524,6),(el,6),(dm,6),(40802344998,6),(ce,7),(ek,7),(11182080,4),(180268,4),(40812150822,5)]
abbrev S1:=[(de,6)]
abbrev S2:=[(dy,8),(47244820524,6),(47244643116,6),(58254,6),(49392315264,7),(15032443790,7),(49932,4)]
abbrev S3:=[(bx,9),(dv,9)]
abbrev S4:=[(cx,9),(ca,9),(fm,10),(dr,5),(2663040,5),(1597446,5),(dm,6),(dt,7),(er,7)]
abbrev S5:=[(3670926,7),(58254,7),(3194892,5),(3146508,5),(1597446,5),(24966,5)]
abbrev S6:=[(10119590,9)]
abbrev S7:=[(ay,10)]
abbrev S8:=[(ay,10)]
abbrev S9:=[(10119590,9)]
abbrev T0:=[(ed,9),(fv,5),(du,6)]
abbrev T1:=[(920128896,8),(36507363456,5),(dm,6),(40812153216,6),(23628178816,7)]
abbrev T2:=[(du,6),(dm,6),(ej,7),(41439881600,7),(58902405120,8),(36516274176,4),(21810382080,4)]
abbrev T3:List (ℕ×ℕ):=[]
abbrev T4:=[(218157069,5),(187478016,5),(119275527,5)]
abbrev T5:=[(5768598,6),(3670926,6),(116508,6),(58254,6),(477103900,7),(bj,7),(238551950,7),(ci,7),(cy,8),(dz,8),(443129856,5)]
abbrev T6:=[(cd,9),(ei,9),(bx,9),(dv,9),(66588503936,10),(aw,10),(du,6),(el,6),(dm,6),(dn,6),(3670926,6),(58254,6),(dt,7)]
abbrev T7:=[(511303680,8),(511180830,8),(ct,8),(469876764,6),(443129856,6),(cz,6)]
abbrev T8:=[(dz,10)]
abbrev T9:=[(cf,9)]
abbrev U0:=[(cf,9)]
abbrev U1:=[(cf,9)]
abbrev U2:=[(238608384,6),(238551054,6),(234938382,6)]
abbrev U3:=[(11182080,4)]
abbrev U4:=[(234938382,6),(234881934,5)]
abbrev U5:=[(ec,8),(cf,8),(238551950,8),(ci,8),(469763840,5),(bn,6)]
abbrev U6:=[(920350134,11)]
abbrev U7:=[(58254,6)]
abbrev U8:=[(dd,8),(dl,8),(7516193223,6),(41876090919,7)]
abbrev U9:=[(em,10)]
abbrev V0:=[(fe,11)]
abbrev V1:List (ℕ×ℕ):=[]
abbrev V2:=[(47256177408,6),(477103872,6),(61083749888,6)]
abbrev V3:=[(dc,8),(486541149,8),(fo,9),(fr,6),(218104653,6)]
abbrev V4:=[(ee,12)]
abbrev V5:=[(58254,7)]
abbrev V6:=[(dp,6)]
abbrev V7:=[(ck,8),(58888249398,9),(62277263418,7),(ct,7)]
abbrev V8:=[(cn,11)]
abbrev V9:=[(eh,8),(dc,8)]
abbrev W0:=[(fh,8),(dd,8),(cl,8),(66521665344,9)]
abbrev W1:=[(dl,7),(dx,7),(fr,5),(117440967,5)]
abbrev W2:List (ℕ×ℕ):=[]
abbrev W3:=[(11184768,5),(2929344,5)]
abbrev W4:=[(184594443,4),(45771,4),(436315802,5),(318846144,4)]
abbrev W5:=[(dc,7),(dl,7),(24696063447,7),(889195893,7),(cl,7),(dw,8),(42530245056,6),(654313959,6),(55616474355,7)]
abbrev W6:=[(dk,6),(37581109440,5),(45771,4)]
abbrev W7:=[(16106188815,7),(ew,7),(fo,8),(42530402343,8),(49073541120,6),(46892494848,6),(42530402304,6),(46892494891,7),(44711280681,4),(38168309760,5)]
abbrev W8:=[(fw,9),(654473703,9),(bq,9),(66521665405,10),(cn,10)]
abbrev W9:=[(dv,9),(58254,6),(48318566445,7),(48318385005,7),(dd,7),(dl,7),(fw,8),(37581109440,5),(45097328682,5)]
abbrev X0:=[(486541149,7),(cl,7),(ew,7),(bq,8),(58254,6),(117440967,5),(ea,7),(117469632,4),(318846144,4),(184594443,4),(104025,4)]
abbrev X1:=[(66521665405,10),(eg,10),(cn,10),(fl,10),(520222687,10),(dc,7),(fh,7),(dd,7),(dl,7),(ew,7)]
abbrev X2:=[(920346678,9)]
abbrev X3:=[(cl,7)]
abbrev X4:List (ℕ×ℕ):=[]
abbrev X5:=[(255651840,7),(2929344,5),(187478720,6)]
abbrev X6:=[(ek,7),(46182349504,8),(9320640,5),(44023417449,4),(37580966115,4),(11811205131,4),(2884299,4)]
abbrev X7:=[(16110120975,9),(bp,9),(42540625959,10),(51266908160,10),(255651840,7),(46182346795,8),(42540466215,8),(49085337645,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e3:((((((N [(31,33),(30,33),(29,34),(25,27),(24,27),(23,30),(22,24),(18,19),(17,33),(16,27),(15,19),(14,20),(13,21),(12,15),(11,31),(10,25),(9,19),(8,20),(7,19),(6,13),(5,32),(4,26),(3,8),(1,20),(0,14)] 3670926 58254 (F 3839) (F 4094))&&(N [(29,34),(23,30),(22,24),(17,31),(16,25),(12,19),(11,33),(10,27),(7,15),(6,21),(5,32),(4,26),(3,8),(1,14),(0,20)] 58254 58254 (F 3839) (F 4094)))&&((N [(29,34),(23,33),(22,27),(17,31),(16,25),(15,19),(11,30),(10,24),(9,18),(7,12),(5,32),(4,26),(3,20),(1,14),(0,8)] 3727374 3727374 (F 3839) (F 4094))&&(N [(29,34),(23,33),(22,27),(17,30),(16,24),(15,18),(11,31),(10,25),(9,19),(6,13),(5,32),(4,26),(3,20),(1,8),(0,14)] 1573254 910 T T)))&&(((N [(31,33),(30,31),(29,34),(25,27),(24,25),(23,31),(22,25),(18,19),(17,30),(16,24),(15,18),(14,20),(13,21),(12,18),(11,33),(10,27),(9,15),(8,14),(7,9),(6,21),(5,32),(4,26),(3,14),(1,8),(0,20)] 49932 910 T T)&&(N [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 10119590 3728270 (F 3839) (F 3839)))&&((N [(31,34),(29,31),(28,35),(27,33),(26,32),(25,31),(24,30),(23,27),(22,23),(19,33),(17,24),(16,17),(15,18),(13,30),(11,26),(10,11),(9,20),(7,32),(6,14),(5,29),(4,5),(3,23),(2,11),(1,35),(0,17)] de bn (F 3839) (F 4093))&&(N [(32,34),(31,35),(30,34),(29,31),(28,30),(27,33),(26,34),(25,31),(24,32),(23,28),(20,22),(19,34),(17,27),(16,21),(14,21),(13,33),(12,14),(11,26),(10,18),(9,14),(8,20),(7,32),(6,8),(5,24),(4,6),(3,12),(2,18),(1,30),(0,6)] dr bs (F 3839) (F 4093)))))&&((((N [(34,35),(33,35),(32,33),(31,34),(29,33),(28,31),(27,32),(26,34),(25,35),(24,30),(22,23),(21,23),(20,21),(19,22),(17,22),(16,21),(15,19),(14,23),(13,20),(12,18),(11,34),(10,33),(9,31),(8,35),(7,32),(6,30),(5,16),(4,15),(3,13),(2,17),(1,14),(0,12)] dm 58254 T T)&&(N [(33,34),(31,35),(29,33),(28,31),(27,33),(26,32),(25,35),(24,30),(23,25),(22,29),(21,31),(20,26),(19,29),(18,24),(17,24),(16,18),(15,30),(13,17),(11,26),(10,20),(9,32),(7,11),(6,14),(5,29),(4,23),(3,35),(2,11),(1,5),(0,17)] en 910 T T))&&((N [(33,34),(32,35),(30,31),(29,33),(28,32),(27,33),(26,30),(25,35),(24,31),(23,25),(22,24),(21,31),(20,23),(19,29),(18,19),(17,24),(16,20),(15,30),(14,18),(13,23),(12,18),(11,26),(10,14),(9,32),(8,14),(7,17),(6,20),(5,29),(4,11),(3,35),(2,17),(1,5),(0,23)] 38664290340 975 (F 3839) (F 4093))&&(N [(26,29),(20,23),(11,32),(10,34),(9,33),(8,35),(7,31),(6,30),(5,14),(4,16),(3,15),(2,17),(1,13),(0,12)] ay ay (F 2047) (F 3839))))&&(((N [(32,33),(20,21),(17,29),(16,28),(15,26),(14,27),(13,25),(12,24),(11,29),(10,28),(9,26),(8,27),(7,25),(6,24),(5,11),(4,10),(3,8),(2,9),(1,7),(0,6)] et 2663040 T T)&&(N [(32,34),(30,35),(29,32),(28,30),(27,32),(26,33),(25,31),(24,30),(23,29),(22,23),(21,24),(20,35),(19,25),(18,26),(17,25),(16,19),(15,31),(14,31),(12,14),(11,24),(10,18),(9,32),(8,30),(7,12),(6,32),(5,26),(4,20),(3,8),(2,32),(1,14),(0,2)] 47256354816 cz (F 3575) (F 3055)))&&((N [(31,34),(27,31),(25,28),(23,29),(22,28),(21,34),(20,26),(19,22),(18,24),(16,26),(15,32),(13,20),(10,24),(9,30),(8,12),(7,18),(4,29),(3,35),(2,17),(1,23),(0,11)] ck ce (F 3039) (F 3575))&&(N [(33,34),(31,34),(27,28),(25,28),(21,22),(19,21),(17,23),(16,21),(15,19),(14,20),(13,22),(12,18),(9,10),(7,10),(3,4),(1,4)] 5768598 58254 (F 4094) (F 4094))))))&&(((((N [(29,31),(28,34),(27,35),(26,32),(25,33),(24,30),(21,23),(19,21),(17,21),(16,22),(15,19),(14,20),(13,23),(12,18),(9,11),(7,11),(5,33),(4,34),(3,31),(2,32),(1,35),(0,30)] 55848422656 5858710 (F 4063) (F 4094))&&(N [(32,33),(31,32),(26,27),(25,26),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(8,9),(7,8),(5,17),(4,16),(3,13),(2,15),(1,14),(0,12)] 469876764 cz (F 3055) (F 3055)))&&((N [(32,33),(31,32),(29,35),(28,34),(27,32),(26,31),(25,33),(24,30),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(8,9),(7,9),(5,23),(4,22),(3,20),(2,19),(1,21),(0,18)] ft ct (F 3039) (F 3055))&&(N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] fu ct (F 3039) (F 3055))))&&(((N [(34,35),(33,34),(29,34),(28,33),(27,35),(26,32),(25,31),(24,30),(22,23),(21,23),(17,35),(16,34),(15,33),(14,32),(13,31),(12,30),(11,33),(10,35),(9,34),(8,32),(7,31),(6,30),(5,34),(4,33),(3,35),(2,32),(1,31),(0,30)] ej ce (F 2039) (F 3575))&&(N [(29,33),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] ef cm (F 3039) (F 2039)))&&((N [(33,34),(31,33),(29,35),(28,33),(27,31),(26,32),(25,34),(24,30),(23,35),(22,31),(21,34),(20,32),(19,33),(18,30),(17,23),(16,21),(15,19),(14,20),(13,22),(12,18),(9,10),(7,10),(5,35),(4,33),(3,31),(2,32),(1,34),(0,30)] 21480080640 24966 (F 4063) (F 4094))&&((F 3039).all (fun a=>(F 4063).contains a)))))&&((((N [(32,33),(26,27),(11,23),(10,22),(9,20),(8,21),(7,19),(6,18),(5,17),(4,16),(3,14),(2,15),(1,13),(0,12)] 170434560 cc (F 4091) (F 4094))&&(N [(33,34),(32,34),(31,32),(30,34),(27,28),(26,28),(25,27),(24,27),(21,22),(20,21),(19,22),(18,19),(17,23),(16,21),(15,19),(14,18),(13,20),(12,22),(11,29),(10,27),(9,25),(8,24),(7,26),(6,28),(5,17),(4,15),(3,13),(2,12),(1,14),(0,16)] 374956032 45771 T T))&&((N [(33,34),(31,34),(30,32),(27,28),(25,28),(24,26),(18,20),(17,23),(16,21),(15,19),(14,18),(13,22),(12,20),(9,10),(7,10),(6,8),(5,17),(4,15),(3,13),(2,12),(1,16),(0,14)] 5858688 45771 T T)&&(N [(29,33),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] 503441280 ec T T)))&&(((N [(32,33),(26,27),(23,29),(22,28),(21,26),(20,27),(19,25),(18,24),(11,23),(10,22),(9,20),(8,21),(7,19),(6,18),(5,17),(4,16),(3,14),(2,15),(1,13),(0,12)] 2663040 cc (F 4091) (F 4094))&&(N [(32,34),(31,35),(29,31),(28,34),(27,31),(26,32),(25,33),(24,30),(23,26),(21,34),(20,22),(19,32),(17,28),(16,22),(15,19),(14,16),(13,34),(12,18),(11,25),(10,19),(9,31),(8,13),(7,31),(6,30),(5,24),(4,18),(3,6),(2,12),(1,30)] cx cy (F 3071) (F 4091)))&&((N [(31,33),(25,27),(19,21),(11,17),(10,16),(9,13),(8,14),(7,15),(6,12),(1,3)] 201375756 cc (F 4094) (F 4094))&&(N [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18)] et cc (F 4094) (F 4094)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d8:((((((N [(29,35),(28,30),(27,33),(26,31),(25,32),(24,34),(13,14),(12,16),(7,8),(6,10),(5,23),(4,18),(3,21),(2,19),(1,20),(0,22)] ca bp (F 4087) (F 4094))&&(N [(33,34),(31,33),(30,34),(29,33),(25,27),(24,28),(23,31),(22,25),(21,24),(20,26),(19,25),(18,28),(17,30),(16,18),(15,22),(14,20),(13,24),(12,22),(11,32),(10,20),(9,14),(7,26),(6,10),(5,34),(4,22),(3,16),(2,10),(1,28),(0,4)] 469763840 cc (F 3071) (F 4094)))&&((N [(33,34),(30,34),(29,31),(27,28),(24,28),(23,33),(21,22),(19,27),(17,30),(16,18),(15,22),(14,20),(13,24),(12,22),(11,32),(10,20),(9,14),(7,26),(6,10),(5,34),(4,22),(3,16),(2,10),(1,28),(0,4)] bs cc (F 3071) (F 4094))&&(N [(31,34),(25,28),(19,22),(13,16),(7,10),(1,4)] 116508 58254 T T)))&&(((N [(32,34),(31,33),(30,32),(29,33),(26,28),(25,27),(24,28),(23,31),(22,24),(21,25),(20,28),(19,25),(18,26),(17,34),(15,22),(14,16),(13,28),(11,32),(10,12),(9,20),(8,14),(7,26),(6,8),(5,30),(4,6),(3,18),(2,12),(1,24),(0,6)] ct bR (F 3071) (F 4091))&&(N [(32,33),(31,32),(26,27),(25,27),(23,29),(22,28),(21,25),(20,27),(19,26),(18,24),(17,29),(16,28),(15,26),(14,25),(13,27),(12,24),(11,29),(10,28),(9,25),(8,27),(7,26),(6,24),(5,17),(4,16),(3,13),(2,15),(1,14),(0,12)] 117469632 45771 T T))&&((N [(32,34),(31,33),(29,33),(25,27),(23,32),(21,28),(20,22),(19,26),(17,34),(16,22),(15,19),(14,16),(13,28),(12,18),(11,31),(10,19),(9,25),(8,13),(7,25),(6,24),(5,30),(4,18),(3,6),(2,12),(1,24)] 436315802 251720640 T T)&&(N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] ep da (F 3071) (F 3071)))))&&((((N [(29,33),(28,31),(27,35),(26,32),(25,34),(24,30),(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(15,17),(13,16),(9,11),(7,10),(5,33),(4,31),(3,35),(2,32),(1,34),(0,30)] du 58254 T T)&&(N [(33,34),(27,28),(21,22),(15,16),(9,10),(3,4)] 1430 910 T T))&&((N [(29,34),(28,35),(27,31),(26,32),(25,33),(24,30),(22,23),(19,21),(11,16),(10,17),(9,13),(8,14),(7,15),(6,12),(4,5),(1,3)] 47244820524 bn T T)&&(N [(29,34),(28,35),(27,31),(26,32),(25,33),(24,30),(22,23),(19,21),(16,17),(13,15),(10,11),(7,9),(4,5),(1,3)] 47244643116 bn T T)))&&(((N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(19,21),(13,15),(7,9),(1,3)] dn bn T T)&&(N [(33,35),(31,34),(27,29),(25,28),(21,23),(19,22),(15,17),(13,16),(9,11),(7,10),(3,5),(1,4)] 216372 58254 T T))&&((N [(31,32),(30,34),(28,33),(27,29),(26,33),(25,35),(24,35),(23,24),(22,32),(21,26),(20,30),(19,20),(18,32),(17,28),(16,22),(15,23),(14,34),(13,16),(12,20),(11,29),(10,23),(9,11),(8,35),(7,17),(6,26),(5,26),(4,20),(3,8),(2,32),(1,14),(0,2)] 64424759040 ci T T)&&(N [(33,34),(32,34),(30,34),(27,28),(26,27),(24,26),(23,29),(22,26),(21,24),(20,28),(19,25),(18,27),(14,16),(12,15),(11,29),(10,27),(9,26),(8,24),(7,25),(6,28),(5,17),(4,15),(3,14),(2,12),(1,13),(0,16)] 369188886 45771 T T)))))&&(((((N [(34,35),(33,34),(32,34),(30,32),(27,29),(25,33),(24,28),(23,24),(22,26),(21,29),(20,28),(19,30),(18,29),(17,28),(16,29),(15,22),(14,16),(13,34),(12,17),(11,26),(10,17),(9,20),(8,14),(7,32),(6,8),(5,29),(4,5),(3,23),(2,17),(1,35),(0,11)] ck bj T T)&&(N [(33,35),(32,34),(30,31),(29,32),(28,33),(27,32),(26,33),(25,30),(24,30),(23,25),(22,29),(21,26),(20,31),(19,29),(18,35),(17,24),(16,18),(15,32),(14,30),(13,26),(12,32),(11,29),(10,23),(9,17),(8,35),(7,11),(6,26),(5,26),(4,20),(3,14),(2,32),(1,8),(0,2)] 38654855424 910 T T))&&((N [(34,35),(33,35),(31,33),(28,29),(27,29),(25,27),(22,23),(21,23),(19,21),(15,16),(13,17),(11,16),(10,13),(9,17),(8,14),(7,15),(6,12),(4,5),(3,5),(1,3)] 180268 910 T T)&&(N [(33,35),(31,34),(27,29),(25,28),(21,23),(19,22),(15,17),(13,16),(9,11),(7,10),(3,5),(1,4)] 3380 910 T T)))&&(((N [(29,31),(28,30),(27,33),(26,35),(25,34),(24,32),(23,34),(22,32),(21,33),(20,31),(19,30),(18,35),(17,32),(16,31),(15,33),(14,30),(13,35),(12,34),(11,14),(10,13),(9,15),(8,12),(7,17),(6,16),(4,5),(2,4),(1,5),(0,4)] 60129771576 45771 T T)&&(N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] er bj T T))&&((N [(31,32),(23,29),(22,28),(21,27),(20,25),(19,26),(18,24),(13,14),(11,29),(10,28),(9,27),(8,25),(7,26),(6,24),(5,11),(4,10),(3,9),(2,7),(1,8),(0,6)] 218157069 2929344 T T)&&(N [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(11,29),(10,28),(9,27),(8,26),(7,25),(6,24)] 184594443 45771 T T))))&&((((N [(33,35),(31,32),(28,35),(27,29),(26,33),(25,26),(23,24),(22,30),(21,23),(20,30),(19,22),(17,28),(16,32),(15,26),(14,34),(13,16),(12,22),(11,29),(10,26),(9,11),(8,35),(7,17),(6,23),(5,26),(4,32),(3,8),(2,32),(1,14),(0,20)] ez bq T T)&&(N [(33,34),(31,34),(27,28),(25,28),(21,22),(19,21),(17,23),(16,21),(15,19),(14,20),(13,22),(12,18),(9,10),(7,10),(3,4),(1,4)] 5768598 58254 T T))&&((N [(33,35),(31,32),(30,34),(27,29),(25,26),(24,28),(15,17),(13,14),(12,16),(9,11),(7,8),(6,10),(5,21),(4,18),(3,23),(2,19),(1,20),(0,22)] 14377014 3993615 (F 4087) (F 4094))&&(N [(33,35),(31,35),(27,29),(25,29),(23,31),(22,34),(21,35),(20,32),(19,33),(18,30),(17,21),(16,22),(15,19),(14,20),(13,23),(12,18),(9,11),(7,11),(5,33),(4,34),(3,31),(2,32),(1,35),(0,30)] ej bj T T)))&&(((N [(33,35),(32,34),(29,31),(28,34),(27,35),(26,32),(25,35),(24,30),(23,34),(21,28),(20,22),(19,32),(17,32),(16,20),(15,26),(14,20),(13,23),(12,18),(11,35),(10,17),(9,29),(8,23),(7,11),(6,30),(5,30),(4,12),(3,24),(2,18),(1,6)] 920128896 ec T T)&&(N [(29,33),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] ef cm T T))&&(((F 3063).all (fun a=>(F 3071).contains a))&&((F 3063).all (fun a=>(F 4087).contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6:((((((N [(34,35),(33,34),(31,35),(30,35),(29,31),(28,35),(27,30),(26,32),(25,33),(24,34),(22,23),(21,22),(19,21),(18,22),(16,17),(15,16),(13,17),(12,17),(11,13),(10,17),(9,12),(8,14),(7,15),(6,16),(4,5),(3,4),(1,3),(0,4)] ck cl (F 4091) (F 4093))&&(N [(33,34),(32,33),(31,35),(30,35),(29,32),(28,35),(27,30),(26,31),(25,33),(24,34),(21,22),(20,22),(19,23),(18,19),(17,19),(16,20),(15,22),(14,21),(13,18),(12,23),(11,14),(10,17),(9,12),(8,13),(7,15),(6,16),(5,20),(4,23),(3,18),(2,19),(1,21),(0,22)] dt cl (F 4091) (F 4093)))&&((N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 3670926 58254 (F 4094) (F 4094))&&(N [(30,34),(29,32),(28,34),(27,35),(26,33),(25,31),(24,30),(21,23),(20,23),(18,22),(15,17),(14,15),(11,33),(10,30),(9,32),(8,35),(7,31),(6,34),(5,15),(4,12),(3,14),(2,17),(1,13),(0,16)] 57996435510 3994575 (F 4091) (F 4094))))&&(((N [(29,35),(28,30),(27,32),(26,33),(25,31),(24,34),(20,21),(18,22),(8,9),(6,10),(5,17),(4,12),(3,14),(2,15),(1,13),(0,16)] ca bp (F 4091) (F 4094))&&(N [(33,35),(32,35),(30,34),(27,29),(26,29),(24,28),(21,23),(20,23),(18,22),(15,17),(14,15),(9,11),(8,11),(6,10),(5,15),(4,12),(3,14),(2,17),(1,13),(0,16)] 14377014 3993615 (F 4091) (F 4094)))&&(((F 3067).all (fun a=>(F 4091).contains a))&&(N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] er bj (F 4093) (F 4093)))))&&((((N [(33,34),(31,34),(27,28),(25,28),(21,22),(19,22),(15,16),(13,16),(9,10),(7,10),(3,4),(1,4)] 83220 24966 (F 4094) (F 4094))&&(N [(5,29),(4,28),(3,27),(2,26),(1,25),(0,24)] 340870400 5326100 (F 4079) (F 4094)))&&((N [(32,34),(20,22),(14,16),(11,29),(10,26),(9,27),(8,28),(7,25),(6,24),(2,4)] eo eo (F 4079) (F 4093))&&(N [(32,34),(20,22),(14,16),(11,29),(10,26),(9,27),(8,28),(7,25),(6,24),(2,4)] dp dp (F 4079) (F 4093))))&&((((F 3823).all (fun a=>(F 4079).contains a))&&(N [(31,33),(30,32),(29,33),(25,27),(23,31),(22,28),(21,25),(20,24),(19,25),(18,26),(17,30),(15,18),(13,24),(12,14),(11,32),(10,16),(9,20),(8,14),(7,26),(6,8),(5,34),(3,22),(2,16),(1,28),(0,10)] ew bR (F 3579) (F 3823)))&&((N [(33,35),(31,32),(28,35),(27,29),(26,33),(25,26),(23,24),(22,30),(21,23),(20,30),(19,22),(17,28),(16,32),(15,26),(14,34),(13,16),(12,22),(11,29),(10,26),(9,11),(8,35),(7,17),(6,23),(5,26),(4,32),(3,8),(2,32),(1,14),(0,20)] ez bq (F 3069) (F 3579))&&(N [(32,33),(31,32),(26,27),(25,26),(20,21),(19,21),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(8,9),(7,9),(5,11),(4,10),(3,7),(2,9),(1,8),(0,6)] 3146508 24966 (F 4093) (F 4094))))))&&(((((N [(30,32),(24,26),(18,20),(12,14),(6,8),(0,2)] 7989120 7190208 (F 4093) (F 4093))&&(N [(33,35),(27,29),(21,23),(15,17),(9,11),(3,5)] 14380470 7989150 (F 4093) (F 4093)))&&((N [(33,35),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,33),(22,34),(21,35),(20,32),(19,31),(18,30),(15,17),(9,11),(3,5)] 53687299250 6923930 (F 4093) (F 4093))&&(N [(33,34),(32,33),(31,35),(29,32),(27,28),(25,33),(23,34),(22,26),(21,28),(20,28),(19,32),(18,24),(17,25),(16,28),(15,22),(14,16),(13,34),(12,24),(11,31),(10,25),(9,19),(8,13),(7,31),(6,30),(5,6),(4,24),(3,18),(2,12),(1,30)] 27917395610 654473664 (F 3069) (F 2043))))&&(((N [(33,34),(32,33),(31,35),(29,32),(27,28),(25,33),(23,34),(22,26),(21,28),(20,28),(19,32),(18,24),(17,25),(16,28),(15,22),(14,16),(13,34),(12,24),(11,31),(10,25),(9,19),(8,13),(7,31),(6,30),(5,6),(4,24),(3,18),(2,12),(1,30)] 27917289114 f8 (F 3069) (F 2043))&&(N [(33,35),(32,34),(28,35),(27,29),(26,28),(25,33),(23,28),(22,31),(21,25),(20,34),(19,34),(18,30),(17,33),(16,34),(15,28),(14,22),(13,16),(12,30),(11,27),(10,33),(9,27),(8,21),(7,15),(6,24),(5,6),(4,30),(3,24),(2,18),(1,12)] 233016 f8 (F 3069) (F 2043)))&&(((F 3069).all (fun a=>(F 4093).contains a))&&(N [(33,35),(31,34),(27,29),(25,28),(21,23),(19,22),(15,17),(13,16),(9,11),(7,10),(3,5),(1,4)] 216372 58254 (F 4094) (F 4094)))))&&((((N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 30064887580 374867350 (F 4094) (F 4094))&&((F 3070).all (fun a=>(F 4094).contains a)))&&((N [(29,32),(28,35),(27,33),(26,34),(25,31),(24,30),(22,23),(20,23),(16,17),(14,16),(11,34),(10,32),(9,33),(8,35),(7,31),(6,30),(5,16),(4,14),(3,15),(2,17),(1,13),(0,12)] 40802347392 bn T T)&&(N [(29,32),(28,35),(27,34),(26,33),(25,31),(24,30),(23,33),(22,32),(21,35),(20,34),(19,31),(18,30),(15,17),(14,16),(11,34),(10,33),(9,32),(8,35),(7,31),(6,30),(5,16),(4,15),(3,14),(2,17),(1,13),(0,12)] 40802344998 58254 T T)))&&(((N [(29,34),(28,35),(27,33),(26,32),(25,31),(24,30),(22,23),(16,17),(10,11),(4,5)] de bn T T)&&(N [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 158118 58254 T T))&&((N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] 23622321558 bn T T)&&(N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] 23622411670 bj T T))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e4:((((((N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] df da (F 3071) (F 3071))&&(N [(33,34),(31,32),(30,35),(29,31),(28,35),(27,31),(26,30),(25,33),(24,25),(23,24),(22,29),(21,35),(20,23),(19,30),(18,29),(17,28),(16,22),(15,19),(14,16),(13,34),(12,23),(11,25),(10,19),(9,31),(8,13),(7,31),(6,35),(5,29),(4,23),(3,11),(2,17),(1,35),(0,5)] dt bj T T))&&((N [(31,35),(30,32),(29,31),(28,33),(27,34),(26,31),(25,32),(24,30),(23,27),(21,22),(20,33),(19,33),(18,34),(17,28),(16,22),(15,16),(14,18),(13,34),(12,19),(11,25),(10,19),(9,13),(8,30),(7,31),(6,7),(5,24),(4,18),(3,12),(2,6),(1,30),(0,6)] ft bR (F 3071) (F 4091))&&(N [(31,35),(29,31),(28,32),(27,31),(26,30),(25,33),(24,34),(23,25),(22,30),(21,31),(20,34),(19,31),(18,32),(17,28),(15,22),(14,16),(13,34),(11,26),(10,12),(9,20),(8,14),(7,32),(6,8),(5,24),(4,6),(3,18),(2,12),(1,30),(0,6)] fu bR (F 3071) (F 4091))))&&((((F 3071).all (fun a=>a==63||(F 3070).contains a))&&([63,4032,258048,16515072,ag,ah].all (fun r=>(63::[4032,258048,16515072,ag,ah]).contains r)))&&(((F 3071).all (fun a=>a==4032||(F 3069).contains a))&&([4032,258048,16515072,ag,ah].all (fun r=>(4032::[258048,16515072,ag,ah]).contains r)))))&&(((((F 3071).all (fun a=>a==258048||(F 3067).contains a))&&([258048,16515072,ag,ah].all (fun r=>(258048::[16515072,ag,ah]).contains r)))&&(((F 3071).all (fun a=>a==16515072||(F 3063).contains a))&&([16515072,ag,ah].all (fun r=>(16515072::[ag,ah]).contains r))))&&((((F 3071).all (fun a=>a==ag||(F 3039).contains a))&&([ag,ah].all (fun r=>(ag::[ah]).contains r)))&&((N [(32,34),(31,35),(30,33),(29,31),(28,30),(27,33),(26,31),(25,32),(24,34),(23,28),(22,31),(21,22),(20,33),(19,34),(18,19),(17,25),(16,31),(15,19),(14,30),(13,31),(12,33),(11,27),(10,15),(9,21),(8,18),(7,33),(6,9),(5,24),(4,12),(3,18),(2,6),(1,30),(0,6)] 12884951052 bs (F 3583) (F 4093))&&(N [(31,35),(29,31),(28,32),(27,33),(26,34),(25,31),(24,30),(23,28),(20,22),(19,34),(17,26),(16,20),(15,21),(14,20),(13,32),(12,18),(11,27),(10,15),(8,21),(7,33),(5,24),(4,12),(3,6),(2,18),(1,30)] f0 bs (F 3583) (F 4093))))))&&((((((F 3551).all (fun a=>(F 3583).contains a))&&(N [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 10117158 3727374 (F 2039) (F 3575)))&&((N [(34,35),(33,34),(30,34),(28,29),(27,28),(24,28),(22,23),(21,22),(18,22),(16,17),(15,16),(12,16),(10,11),(9,10),(6,10),(4,5),(3,4),(0,4)] 7987230 10383399 (F 3575) (F 2039))&&(N [(33,35),(31,35),(27,29),(25,29),(21,23),(19,21),(17,21),(16,22),(15,19),(14,20),(13,23),(12,18),(9,11),(7,11),(3,5),(1,5)] 886263040 bR (F 3823) (F 3823))))&&(((N [(34,35),(33,35),(32,33),(27,28),(26,29),(22,23),(21,23),(20,21),(16,17),(15,17),(14,15),(11,28),(10,26),(9,29),(8,27),(7,25),(6,24),(4,5),(3,5),(2,3)] 647653760 eb (F 4079) (F 4093))&&(N [(33,34),(32,34),(31,34),(30,32),(29,31),(25,26),(24,28),(23,33),(22,26),(21,26),(20,27),(19,24),(18,24),(17,30),(16,18),(15,26),(14,24),(13,20),(12,26),(11,34),(10,22),(9,16),(8,28),(7,10),(6,20),(5,32),(4,20),(3,14),(2,26),(1,8),(0,2)] 905973120 gf (F 3839) (F 4094)))&&((N [(33,35),(32,34),(30,34),(26,28),(24,26),(21,23),(20,22),(18,22),(15,17),(14,16),(12,16),(11,27),(10,26),(9,29),(8,24),(7,25),(6,28),(3,5),(2,4),(0,4)] 920346624 7190208 (F 4079) (F 4093))&&((F 3823).all (fun a=>(F 3839).contains a)))))&&((((N [(29,33),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] cx ed (F 3579) (F 3823))&&(N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(19,21),(13,15),(7,9),(1,3)] dn bn (F 4093) (F 4093)))&&((N [(33,35),(32,34),(29,33),(28,34),(27,31),(26,32),(25,33),(24,30),(23,28),(21,34),(20,22),(19,32),(17,26),(16,20),(15,32),(14,20),(13,21),(12,18),(11,27),(10,15),(9,33),(8,21),(7,9),(6,30),(5,24),(4,12),(3,30),(2,18),(1,6)] 32212379520 eb (F 3583) (F 4093))&&((F 3581).all (fun a=>(F 4093).contains a))))&&((((F 3581).all (fun a=>(F 3583).contains a))&&(N [(31,32),(25,26),(13,14),(7,8),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] 3727374 3727374 (F 3582) (F 3575)))&&((N [(31,33),(29,33),(25,27),(23,34),(21,28),(19,28),(17,32),(16,20),(15,26),(13,26),(11,31),(10,19),(9,25),(8,13),(7,25),(6,24),(5,30),(4,18),(3,6),(2,12),(1,24)] 170434560 bs (F 3967) (F 4093))&&(N [(31,32),(30,31),(29,32),(25,26),(23,34),(20,28),(19,28),(18,19),(17,33),(16,21),(14,27),(13,27),(12,13),(11,31),(10,19),(9,13),(8,24),(7,25),(6,7),(5,30),(4,18),(3,12),(2,6),(1,24),(0,6)] et bs (F 3967) (F 4093)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e5:((((((N [(30,31),(29,34),(24,25),(23,32),(22,26),(18,19),(17,30),(16,24),(14,18),(12,13),(11,33),(10,27),(8,21),(7,15),(6,7),(5,31),(4,25),(3,7),(2,19),(1,13),(0,1)] 2928640 24966 (F 3967) (F 4094))&&(N [(32,33),(30,32),(29,34),(26,27),(24,26),(23,33),(22,27),(20,21),(17,30),(16,24),(15,20),(14,18),(13,19),(12,20),(11,32),(10,26),(9,14),(8,20),(7,19),(6,8),(5,31),(4,25),(3,13),(2,19),(0,7)] 1835015 24966 (F 3967) (F 4094)))&&((N [(32,33),(31,32),(29,35),(28,30),(27,32),(26,31),(25,33),(24,34),(18,22),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(8,9),(7,9),(6,10),(5,23),(4,18),(3,20),(2,19),(1,21),(0,22)] ca bp (F 3583) (F 3967))&&(N [(33,34),(32,33),(31,32),(30,33),(29,32),(25,26),(24,28),(23,34),(22,25),(21,22),(20,27),(19,28),(18,19),(17,33),(16,19),(15,21),(14,18),(13,27),(12,15),(11,31),(10,25),(9,19),(8,24),(7,25),(6,13),(5,30),(4,6),(3,18),(2,12),(1,24),(0,12)] cc bs (F 3967) (F 4093))))&&(((N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] ep da (F 3583) (F 3967))&&(N [(32,34),(31,34),(30,31),(29,32),(26,28),(24,25),(23,30),(22,24),(21,27),(20,28),(19,25),(18,28),(17,34),(16,28),(15,27),(14,22),(13,16),(12,25),(11,33),(10,27),(8,21),(7,15),(6,7),(5,31),(4,25),(3,7),(2,19),(1,13),(0,1)] 6922240 24966 (F 3967) (F 4094)))&&((N [(30,32),(29,34),(24,26),(23,30),(22,24),(18,20),(17,33),(16,27),(14,21),(12,14),(11,32),(10,26),(9,14),(8,20),(7,19),(6,8),(5,31),(4,25),(3,13),(2,19),(0,7)] 3670030 24966 (F 3967) (F 4094))&&(N [(29,33),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] 2663040 bs (F 3967) (F 4093)))))&&((((N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 7989150 7989150 (F 3583) (F 3967))&&(N [(33,35),(32,34),(29,33),(28,34),(27,31),(26,32),(25,33),(24,30),(23,28),(21,34),(20,22),(19,32),(17,26),(16,20),(15,32),(14,20),(13,21),(12,18),(11,27),(10,15),(9,33),(8,21),(7,9),(6,30),(5,24),(4,12),(3,30),(2,18),(1,6)] 30064887552 6923904 (F 3583) (F 4093)))&&(((F 3583).all (fun a=>a==63||(F 3582).contains a))&&([63,4032,258048,16515072,ag].all (fun r=>(63::[4032,258048,16515072,ag]).contains r))))&&((((F 3583).all (fun a=>a==4032||(F 3581).contains a))&&([4032,258048,16515072,ag].all (fun r=>(4032::[258048,16515072,ag]).contains r)))&&(((F 3583).all (fun a=>a==258048||(F 3579).contains a))&&([258048,16515072,ag].all (fun r=>(258048::[16515072,ag]).contains r))))))&&((((((F 3583).all (fun a=>a==16515072||(F 3575).contains a))&&([16515072,ag].all (fun r=>(16515072::[ag]).contains r)))&&(((F 3583).all (fun a=>a==ag||(F 3551).contains a))&&([ag].all (fun r=>(ag::[]).contains r))))&&(((N [(32,33),(31,34),(30,35),(29,31),(28,30),(27,31),(26,35),(25,33),(24,25),(23,26),(22,29),(21,30),(20,29),(19,32),(18,24),(17,24),(16,18),(15,35),(14,29),(13,30),(12,29),(11,25),(10,19),(9,31),(8,13),(7,31),(6,35),(5,29),(4,23),(3,11),(2,17),(1,35),(0,5)] el bn (F 3967) (F 4093))&&(N [(32,33),(31,34),(30,35),(29,31),(28,30),(27,31),(26,35),(25,33),(24,25),(23,26),(22,29),(21,30),(20,29),(19,32),(18,24),(17,24),(16,18),(15,35),(14,29),(13,30),(12,29),(11,25),(10,19),(9,31),(8,13),(7,31),(6,35),(5,29),(4,23),(3,11),(2,17),(1,35),(0,5)] ek cl (F 3967) (F 4093)))&&((N [(32,34),(28,35),(27,29),(26,33),(23,26),(22,32),(21,35),(20,32),(19,30),(18,31),(17,24),(16,18),(15,25),(14,30),(12,13),(11,29),(10,23),(9,11),(8,35),(7,17),(6,25),(5,25),(4,19),(3,7),(2,31),(1,13),(0,1)] 45097328640 cc (F 3967) (F 4094))&&(N [(31,35),(29,31),(28,34),(27,31),(26,32),(25,33),(24,30),(23,28),(21,34),(19,34),(17,26),(16,20),(15,32),(13,32),(11,25),(10,19),(9,31),(8,13),(7,31),(6,30),(5,24),(4,18),(3,6),(2,12),(1,30)] f0 bs (F 3967) (F 4093)))))&&((((N [(31,35),(30,32),(29,31),(28,34),(27,33),(26,31),(25,32),(24,30),(23,28),(20,34),(19,34),(18,19),(17,27),(16,21),(14,33),(13,33),(12,13),(11,25),(10,19),(9,13),(8,30),(7,31),(6,7),(5,24),(4,18),(3,12),(2,6),(1,30),(0,6)] dr bs (F 3967) (F 4093))&&(N [(34,35),(29,33),(28,35),(27,35),(26,31),(25,30),(24,32),(23,30),(22,24),(21,31),(18,20),(17,32),(16,26),(15,23),(14,20),(13,14),(12,19),(11,35),(10,29),(9,11),(8,23),(7,17),(6,31),(5,31),(4,25),(3,7),(2,19),(1,13),(0,1)] 10117120 24966 (F 3967) (F 4094)))&&((N [(34,35),(30,32),(29,33),(28,35),(27,35),(26,32),(25,31),(24,30),(23,30),(22,24),(21,32),(18,20),(17,35),(16,29),(15,17),(14,23),(13,31),(12,32),(11,32),(10,26),(9,14),(8,20),(7,19),(6,8),(5,31),(4,25),(3,13),(2,19),(0,7)] 9961510 24966 (F 3967) (F 4094))&&(N [(31,32),(30,31),(29,34),(25,26),(24,25),(23,30),(22,24),(18,20),(17,32),(16,26),(15,21),(14,20),(13,14),(12,19),(11,33),(10,27),(8,21),(7,15),(6,7),(5,31),(4,25),(3,7),(2,19),(1,13),(0,1)] 3727360 24966 (F 3967) (F 4094))))&&(((N [(34,35),(32,33),(30,31),(29,32),(28,35),(27,30),(26,35),(25,31),(24,33),(23,30),(22,24),(21,31),(20,35),(19,33),(18,35),(17,35),(16,29),(15,17),(14,23),(13,33),(12,31),(11,33),(10,27),(9,15),(8,21),(7,9),(6,13),(5,31),(4,25),(3,13),(2,19),(1,7),(0,1)] 11182080 49932 (F 3967) (F 4094))&&(N [(31,32),(25,26),(13,14),(7,8),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] bx bx (F 3839) (F 3967)))&&((N [(31,32),(30,34),(25,26),(24,28),(13,14),(12,16),(7,8),(6,10),(5,23),(4,18),(3,21),(2,19),(1,20),(0,22)] db fk (F 3967) (F 3839))&&(N [(33,34),(29,33),(28,35),(27,33),(26,32),(25,31),(24,30),(23,29),(22,23),(21,35),(20,26),(19,25),(18,24),(17,26),(16,20),(15,32),(11,25),(10,19),(9,31),(8,13),(5,24),(4,18),(3,30),(2,12),(1,6)] 49404185472 eb (F 3967) (F 4093)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e8:((((((N [(33,35),(31,35),(27,29),(25,29),(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(17,31),(16,34),(15,35),(14,32),(13,33),(12,30),(9,11),(7,11),(5,33),(4,34),(3,31),(2,32),(1,35),(0,30)] 56706993408 bn (F 4093) (F 4093))&&(N [(29,34),(28,35),(27,33),(26,32),(25,31),(24,30),(22,23),(16,17),(10,11),(4,5)] 40802191744 bs (F 4093) (F 4093)))&&((N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] fv bs (F 4093) (F 4093))&&(N [(29,33),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] 45108341376 eh (F 3967) (F 4093))))&&(((N [(33,35),(27,29),(21,23),(15,17),(9,11),(3,5)] 14380470 7989150 (F 3967) (F 3967))&&(N [(29,34),(28,35),(27,33),(26,32),(25,31),(24,30),(22,23),(16,17),(10,11),(4,5)] de bn (F 4093) (F 4093)))&&((N [(31,32),(25,26),(19,20),(13,14),(5,11),(4,10),(3,9),(2,7),(1,8),(0,6)] 24966 24966 (F 4093) (F 4094))&&(N [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 10119590 3728270 (F 4093) (F 4093)))))&&((((N [(34,35),(33,35),(32,35),(31,32),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,31),(22,32),(21,35),(20,33),(19,34),(18,30),(17,22),(16,21),(15,19),(14,23),(13,20),(12,18),(11,34),(10,33),(9,31),(8,35),(7,32),(6,30),(5,10),(4,9),(3,7),(2,11),(1,8),(0,6)] 38664145152 24966 (F 4093) (F 4094))&&(N [(29,32),(28,35),(27,34),(26,33),(25,31),(24,30),(23,33),(22,32),(21,35),(20,34),(19,31),(18,30),(17,34),(16,33),(15,32),(14,35),(13,31),(12,30),(9,11),(8,10),(5,10),(4,9),(3,8),(2,11),(1,7),(0,6)] en 49932 (F 4093) (F 4094)))&&((N [(29,35),(28,34),(27,33),(26,31),(25,32),(24,30),(19,20),(13,14),(5,11),(4,10),(3,9),(2,7),(1,8),(0,6)] 6442451334 cc (F 4093) (F 4094))&&(N [(34,35),(33,35),(32,35),(31,32),(28,29),(27,29),(26,29),(25,26),(22,23),(21,22),(20,22),(19,23),(17,22),(16,21),(15,19),(14,23),(13,20),(12,18),(10,11),(9,10),(8,10),(7,11),(5,10),(4,9),(3,7),(2,11),(1,8),(0,6)] 9439524 24966 (F 4093) (F 4094))))&&(((N [(34,35),(33,35),(30,32),(28,29),(27,29),(24,26),(22,23),(21,23),(18,20),(16,17),(15,17),(12,14),(10,11),(9,11),(6,8),(4,5),(3,5),(0,2)] 10119552 2929344 T T)&&(N [(26,29),(20,23),(11,32),(10,34),(9,33),(8,35),(7,31),(6,30),(5,14),(4,16),(3,15),(2,17),(1,13),(0,12)] ay ay (F 4063) (F 4093)))&&((N [(29,35),(28,34),(27,31),(26,32),(25,33),(24,30),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] cx cy (F 4087) (F 4091))&&(N [(32,33),(31,32),(29,34),(28,35),(27,32),(26,31),(25,33),(24,30),(20,21),(19,21),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(11,16),(10,17),(9,14),(8,13),(7,15),(6,12),(5,22),(4,23),(3,20),(2,19),(1,21),(0,18)] el bn T T)))))&&(((((N [(29,34),(28,35),(27,31),(26,32),(25,33),(24,30),(22,23),(19,21),(17,22),(16,23),(15,19),(14,20),(13,21),(12,18),(11,16),(10,17),(9,13),(8,14),(7,15),(6,12),(4,5),(1,3)] ce bj T T)&&(N [(32,33),(31,32),(29,34),(28,35),(27,32),(26,31),(25,33),(24,30),(20,21),(19,21),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(11,16),(10,17),(9,14),(8,13),(7,15),(6,12),(5,22),(4,23),(3,20),(2,19),(1,21),(0,18)] ek bj T T))&&((N [(34,35),(33,35),(32,33),(31,33),(28,29),(27,29),(26,27),(25,27),(22,23),(21,22),(20,22),(19,20),(17,20),(16,19),(15,22),(14,21),(13,23),(12,18),(11,16),(10,14),(9,17),(8,13),(7,15),(6,12),(5,22),(4,20),(3,23),(2,19),(1,21),(0,18)] 11182080 910 T T)&&(N [(29,30),(28,35),(27,34),(26,33),(25,31),(24,32),(22,23),(21,23),(20,23),(18,23),(17,32),(16,30),(15,35),(14,34),(13,31),(12,33),(11,34),(10,33),(9,32),(8,30),(7,31),(6,35),(5,10),(4,9),(3,8),(2,6),(1,7),(0,11)] 40812150822 2929344 T T)))&&(((N [(31,32),(30,35),(29,33),(27,28),(26,33),(25,34),(24,34),(23,24),(22,28),(21,22),(20,34),(19,29),(18,26),(17,32),(16,24),(15,18),(14,30),(13,14),(12,32),(11,17),(10,29),(9,23),(8,35),(7,11),(6,14),(5,14),(4,26),(3,20),(2,32),(1,8),(0,2)] 49392315264 dx T T)&&(N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] 15032443790 ci T T))&&((N [(29,35),(28,34),(27,33),(26,31),(25,32),(24,30),(17,23),(16,22),(15,21),(14,19),(13,20),(12,18),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] dr cc (F 4087) (F 4094))&&(N [(32,33),(31,33),(26,27),(25,26),(23,29),(22,28),(21,26),(20,25),(19,27),(18,24),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(11,17),(10,16),(9,14),(8,13),(7,15),(6,12),(5,23),(4,22),(3,20),(2,19),(1,21),(0,18)] 2663040 cc (F 4087) (F 4094)))))&&((((N [(31,32),(25,26),(19,20),(13,14),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] 1597446 24966 (F 4087) (F 4094))&&(N [(31,33),(25,27),(19,21),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(11,17),(10,16),(9,13),(8,14),(7,15),(6,12),(1,3)] 3194892 24966 (F 4094) (F 4094)))&&((N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 3146508 24966 (F 4094) (F 4094))&&(N [(11,23),(10,22),(9,21),(8,20),(7,19),(6,18)] 1597446 24966 (F 4094) (F 4094))))&&(((N [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 10119590 3728270 (F 4094) (F 4094))&&(N [(26,29),(20,23),(11,32),(10,34),(9,33),(8,35),(7,31),(6,30),(5,14),(4,16),(3,15),(2,17),(1,13),(0,12)] ay ay (F 4091) (F 4094)))&&((N [(33,35),(32,34),(29,35),(28,32),(27,31),(26,34),(25,29),(24,30),(23,32),(21,28),(20,22),(19,26),(17,34),(16,22),(15,19),(14,16),(13,28),(12,18),(11,31),(10,19),(9,25),(8,13),(7,25),(6,24),(5,30),(4,18),(3,6),(2,12),(1,24)] ed cy (F 3071) (F 4091))&&(N [(33,34),(31,35),(30,33),(29,31),(28,33),(27,30),(26,32),(25,31),(24,34),(23,27),(21,22),(19,33),(17,24),(16,18),(15,22),(14,20),(13,30),(12,22),(11,26),(10,20),(9,14),(7,32),(6,10),(5,28),(4,22),(3,16),(2,10),(1,34),(0,4)] fv cc (F 3071) (F 4094)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d9:((((((N [(33,35),(29,35),(28,34),(27,29),(26,32),(25,31),(24,30),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] 920128896 eb (F 3967) (F 4093))&&(N [(28,35),(23,27),(22,33),(17,26),(16,32),(15,20),(11,25),(10,31),(9,19),(8,13),(5,24),(4,30),(3,18),(2,12),(1,6)] 36507363456 bs (F 3967) (F 4093)))&&((N [(33,34),(29,33),(28,35),(27,33),(26,32),(25,31),(24,30),(23,29),(22,23),(21,35),(20,26),(19,25),(18,24),(17,26),(16,20),(15,32),(11,25),(10,19),(9,31),(8,13),(5,24),(4,18),(3,30),(2,12),(1,6)] 40812153216 6923904 (F 3967) (F 4093))&&(N [(33,35),(29,33),(28,34),(27,33),(26,30),(25,31),(24,32),(23,28),(21,34),(18,20),(17,26),(16,20),(15,32),(12,14),(11,25),(10,19),(9,31),(8,13),(6,13),(5,24),(4,18),(3,30),(2,12),(1,6),(0,12)] 23628178816 7190208 (F 3967) (F 4093))))&&(((N [(26,29),(20,23),(11,32),(10,34),(9,33),(8,35),(7,31),(6,30),(5,14),(4,16),(3,15),(2,17),(1,13),(0,12)] 41439881600 dx T T)&&(N [(32,33),(31,35),(27,29),(26,29),(25,26),(24,28),(21,23),(20,21),(19,21),(18,22),(17,21),(16,18),(15,19),(14,23),(13,20),(12,22),(11,33),(10,30),(9,31),(8,35),(7,32),(6,34),(5,15),(4,12),(3,13),(2,17),(1,14),(0,16)] 58902405120 bq T T))&&((N [(33,34),(31,35),(30,32),(29,33),(28,31),(27,33),(26,30),(25,32),(24,35),(23,26),(22,24),(21,32),(20,29),(19,20),(18,24),(17,24),(16,23),(15,30),(14,29),(13,18),(12,29),(11,25),(10,19),(9,31),(8,13),(7,19),(6,23),(5,29),(4,11),(3,35),(2,17),(1,23),(0,5)] 36516274176 910 T T)&&(N [(33,35),(30,34),(29,31),(28,30),(27,33),(26,32),(25,27),(24,34),(23,25),(22,24),(21,31),(20,26),(19,25),(18,28),(17,18),(15,30),(13,24),(12,16),(11,20),(10,14),(9,32),(7,26),(6,10),(5,22),(4,16),(3,34),(2,10),(1,28),(0,4)] 21810382080 910 T T))))&&((((T.all (fun a=>a==bc||(F 3967).contains a))&&([bc,ai].all (fun r=>(bc::[ai]).contains r)))&&((T.all (fun a=>a==ai||(F 3071).contains a))&&([ai].all (fun r=>(ai::[]).contains r))))&&(((N [(29,33),(23,34),(21,28),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] 66588503936 br T T)&&(N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 3670926 58254 T T))&&((N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 477103900 bj T T)&&(N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 238551950 ci T T)))))&&(((((N [(11,29),(10,28),(9,27),(8,26),(7,25),(6,24)] 187478016 2929344 T T)&&(N [(32,33),(20,21),(17,29),(16,28),(15,26),(14,27),(13,25),(12,24),(11,29),(10,28),(9,26),(8,27),(7,25),(6,24),(5,11),(4,10),(3,8),(2,9),(1,7),(0,6)] 119275527 2929344 T T))&&((N [(30,34),(24,28),(18,22),(12,16),(6,10),(0,4)] dz bp T T)&&(N [(32,34),(30,34),(26,28),(24,26),(20,22),(18,22),(14,16),(12,16),(11,29),(10,26),(9,27),(8,24),(7,25),(6,28),(2,4),(0,4)] 443129856 2929344 T T)))&&(((N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] aw bf T T)&&(T.all (fun a=>a==63||(F 4094).contains a)))&&(([63,4032,258048,16515072,ag,bc,au,ao,ai,ah].all (fun r=>(63::[4032,258048,16515072,ag,bc,au,ao,ai,ah]).contains r))&&(T.all (fun a=>a==4032||(F 4093).contains a)))))&&(((([4032,258048,16515072,ag,bc,au,ao,ai,ah].all (fun r=>(4032::[258048,16515072,ag,bc,au,ao,ai,ah]).contains r))&&(T.all (fun a=>a==258048||(F 4091).contains a)))&&(([258048,16515072,ag,bc,au,ao,ai,ah].all (fun r=>(258048::[16515072,ag,bc,au,ao,ai,ah]).contains r))&&(T.all (fun a=>a==16515072||(F 4087).contains a))))&&((([16515072,ag,bc,au,ao,ai,ah].all (fun r=>(16515072::[ag,bc,au,ao,ai,ah]).contains r))&&(T.all (fun a=>a==ag||(F 4063).contains a)))&&(([ag,bc,au,ao,ai,ah].all (fun r=>(ag::[bc,au,ao,ai,ah]).contains r))&&([bc,au,ao,ai,ah].all (fun r=>(bc::[au,ao,ai,ah]).contains r)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e9:((((((T.all (fun a=>a==au||(F 3839).contains a))&&([au,ao,ai,ah].all (fun r=>(au::[ao,ai,ah]).contains r)))&&((T.all (fun a=>a==ao||(F 3583).contains a))&&([ao,ai,ah].all (fun r=>(ao::[ai,ah]).contains r))))&&((([ai,ah].all (fun r=>(ai::[ah]).contains r))&&(T.all (fun a=>a==ah||(F 2047).contains a)))&&(([ah].all (fun r=>(ah::[]).contains r))&&(b7 af 11 13 (F 4095)))))&&((((b7 3728270 8 13 (F 4094))&&(b7 ay 9 13 (F 4093)))&&((b7 ay 9 13 (F 4091))&&(b7 af 11 13 (F 4087))))&&(((N [(31,32),(25,26),(19,20),(13,14),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] 511303680 ct (F 3055) (F 3055))&&(N [(32,33),(31,33),(26,27),(25,27),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(8,9),(7,9),(5,23),(4,22),(3,20),(2,19),(1,21),(0,18)] 511180830 ct (F 3055) (F 3055)))&&((N [(32,33),(26,27),(20,21),(14,15),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,17),(4,16),(3,14),(2,15),(1,13),(0,12)] 443129856 cz (F 3055) (F 3055))&&(N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] cf dg (F 3567) (F 3551))))))&&(((((N [(29,35),(28,34),(27,32),(26,33),(25,31),(24,30),(20,21),(8,9),(5,17),(4,16),(3,14),(2,15),(1,13),(0,12)] cf dg (F 3823) (F 3551))&&(N [(32,33),(31,33),(29,35),(28,34),(27,31),(26,33),(25,32),(24,30),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(8,9),(7,8),(5,17),(4,16),(3,13),(2,15),(1,14),(0,12)] cf dg (F 3951) (F 3551)))&&((N [(32,34),(20,22),(14,16),(11,29),(10,26),(9,27),(8,28),(7,25),(6,24),(2,4)] ec eb (F 4079) (F 4093))&&(N [(32,34),(20,22),(14,16),(11,29),(10,26),(9,27),(8,28),(7,25),(6,24),(2,4)] 238608384 6923904 (F 4079) (F 4093))))&&(((N [(33,34),(32,34),(27,28),(26,28),(21,22),(20,22),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(11,29),(10,27),(9,26),(8,28),(7,25),(6,24),(5,11),(4,9),(3,8),(2,10),(1,7),(0,6)] 238551054 6923904 (F 4079) (F 4093))&&(N [(32,34),(31,32),(26,28),(25,26),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(14,16),(13,14),(11,29),(10,25),(9,27),(8,28),(7,26),(6,24),(5,11),(4,7),(3,9),(2,10),(1,8),(0,6)] 234938382 6923904 (F 4079) (F 4093)))&&((N [(34,35),(33,34),(32,34),(31,32),(23,28),(22,26),(21,29),(20,25),(19,27),(18,24),(17,25),(16,27),(15,26),(14,29),(13,28),(12,24),(11,27),(10,29),(9,25),(8,28),(7,26),(6,24),(5,15),(4,17),(3,13),(2,16),(1,14),(0,12)] 234881934 11184768 T T)&&(N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 238551950 ci (F 4079) (F 4079)))))&&((((N [(32,34),(31,33),(20,22),(19,21),(14,16),(13,15),(11,29),(10,26),(9,25),(8,28),(7,27),(6,24),(2,4),(1,3)] 469763840 bs (F 4079) (F 4093))&&((F 4079).all (fun a=>a==bc||(F 3951).contains a)))&&(([bc,au,ao,ai].all (fun r=>(bc::[au,ao,ai]).contains r))&&((F 4079).all (fun a=>a==au||(F 3823).contains a))))&&((([au,ao,ai].all (fun r=>(au::[ao,ai]).contains r))&&((F 4079).all (fun a=>a==ao||(F 3567).contains a)))&&(([ao,ai].all (fun r=>(ao::[ai]).contains r))&&((F 4079).all (fun a=>a==ai||(F 3055).contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e1:((((((N [(33,35),(27,29),(21,23),(15,17),(9,11),(3,5)] 920350134 bf (F 4079) (F 4079))&&(b7 ff 11 13 (F 4079)))&&((b7 ay 9 13 (F 4063))&&(N [(29,32),(28,35),(27,33),(26,34),(25,31),(24,30),(22,23),(20,23),(16,17),(14,16),(11,34),(10,32),(9,33),(8,35),(7,31),(6,30),(5,16),(4,14),(3,15),(2,17),(1,13),(0,12)] dd cl (F 4063) (F 4093))))&&(((N [(31,33),(30,32),(27,34),(26,27),(25,26),(24,26),(23,35),(22,24),(21,30),(20,32),(19,33),(18,33),(17,35),(16,26),(15,32),(14,33),(13,20),(12,14),(11,35),(10,27),(9,33),(8,9),(7,21),(6,15),(4,29),(3,35),(2,11),(1,23),(0,17)] dl ce (F 3999) (F 3575))&&(N [(33,34),(30,34),(29,35),(28,30),(27,34),(26,32),(25,31),(24,33),(17,23),(16,18),(15,22),(14,20),(13,19),(12,21),(11,17),(10,12),(9,16),(8,14),(7,13),(6,15),(3,4),(0,3)] 7516193223 cz (F 3999) (F 3055)))&&((N [(29,32),(28,35),(27,34),(26,33),(25,31),(24,30),(23,33),(22,32),(21,35),(20,34),(19,31),(18,30),(15,17),(14,16),(11,34),(10,33),(9,32),(8,35),(7,31),(6,30),(5,16),(4,15),(3,14),(2,17),(1,13),(0,12)] 41876090919 62415 (F 4063) (F 4093))&&((F 3999).all (fun a=>(F 4063).contains a)))))&&((((N [(31,32),(30,34),(29,33),(25,26),(24,28),(23,30),(21,24),(18,22),(17,32),(16,20),(15,26),(13,14),(12,19),(11,31),(10,19),(9,25),(8,13),(7,13),(6,16),(5,34),(4,22),(3,28),(2,10),(1,16),(0,4)] dc ce (F 4015) (F 3575))&&(N [(33,34),(29,34),(28,35),(27,29),(26,30),(25,32),(24,31),(23,32),(22,30),(21,24),(18,19),(17,31),(16,32),(15,26),(14,19),(13,20),(12,14),(11,22),(10,31),(9,25),(8,19),(7,19),(6,13),(5,34),(4,34),(3,28),(2,10),(1,22),(0,16)] 486541149 ce (F 4015) (F 3575)))&&((N [(32,34),(31,33),(30,35),(29,32),(28,30),(27,32),(26,33),(25,30),(24,31),(23,29),(22,23),(21,25),(20,35),(19,24),(18,26),(17,25),(16,19),(15,32),(14,31),(13,32),(12,30),(11,24),(10,18),(9,12),(8,30),(7,32),(6,32),(5,26),(4,20),(3,14),(2,32),(1,8),(0,2)] 47256177408 cz (F 3575) (F 3055))&&(N [(32,33),(31,32),(30,32),(29,33),(26,27),(24,25),(23,34),(21,28),(20,28),(19,20),(18,20),(17,31),(16,19),(15,26),(14,25),(13,26),(12,24),(11,30),(10,18),(9,12),(8,24),(7,26),(6,26),(5,32),(4,20),(3,14),(2,26),(1,8),(0,2)] 477103872 cz (F 3575) (F 3055))))&&(((N [(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 61083749888 fc (F 3575) (F 3575))&&(N [(32,34),(31,32),(30,32),(29,33),(26,28),(25,26),(24,26),(23,30),(21,24),(20,22),(18,19),(17,34),(16,19),(15,28),(14,16),(13,22),(12,13),(11,32),(10,13),(9,26),(8,14),(7,20),(6,8),(5,31),(4,19),(3,25),(2,13),(1,19),(0,7)] fo ey (F 4015) (F 3575)))&&((N [(34,35),(32,34),(31,35),(30,32),(28,29),(26,29),(25,26),(24,25),(23,34),(22,30),(21,33),(20,35),(19,32),(18,31),(16,17),(14,17),(13,14),(12,13),(10,11),(8,10),(7,11),(6,8),(5,10),(4,6),(3,9),(2,11),(1,8),(0,7)] fr cz (F 4015) (F 3055))&&(N [(33,34),(32,33),(31,32),(30,31),(27,28),(26,27),(25,26),(24,25),(21,22),(20,22),(19,22),(18,22),(17,23),(16,18),(15,22),(14,21),(13,20),(12,19),(11,17),(10,12),(9,16),(8,15),(7,14),(6,13),(5,11),(4,6),(3,10),(2,9),(1,8),(0,7)] 218104653 cz (F 4015) (F 3055))))))&&(((((N [(30,34),(27,29),(26,29),(24,28),(23,32),(22,34),(21,35),(20,33),(19,31),(18,30),(15,17),(14,15),(11,33),(10,30),(9,32),(8,35),(7,31),(6,34),(5,15),(4,12),(3,14),(2,17),(1,13),(0,16)] 58888249398 bq (F 4091) (F 4094))&&(N [(33,34),(32,33),(31,35),(30,35),(29,32),(28,35),(27,30),(26,31),(25,33),(24,34),(22,23),(21,22),(20,21),(19,21),(18,22),(15,17),(13,16),(12,14),(11,14),(10,17),(9,12),(8,13),(7,15),(6,16),(5,8),(4,11),(3,6),(2,7),(1,9),(0,10)] 62277263418 385971648 (F 4091) (F 4093)))&&(((F 3067).all (fun a=>(F 3071).contains a))&&(N [(30,34),(24,28),(18,22),(12,16),(6,10),(0,4)] cn ex (F 4027) (F 3067))))&&(((N [(29,33),(28,31),(27,35),(26,30),(25,32),(24,34),(21,23),(20,22),(19,22),(18,20),(15,17),(14,16),(13,16),(12,14),(11,35),(10,32),(9,33),(8,34),(7,30),(6,31),(5,33),(4,30),(3,35),(2,31),(1,34),(0,32)] fh ct (F 4029) (F 3055))&&(N [(31,32),(26,34),(25,26),(24,26),(23,35),(22,24),(21,33),(20,30),(19,32),(18,32),(16,29),(14,35),(13,23),(12,14),(11,15),(10,27),(8,33),(7,21),(6,8),(5,14),(4,26),(3,8),(2,32),(1,20),(0,2)] dd ce (F 4029) (F 3575)))&&((N [(33,35),(31,35),(27,29),(25,29),(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(17,31),(16,34),(15,35),(14,32),(13,33),(12,30),(9,11),(7,11),(5,33),(4,34),(3,31),(2,32),(1,35),(0,30)] dc cl (F 4093) (F 4093))&&(N [(31,33),(25,27),(19,21),(13,15),(7,9),(1,3)] 66521665344 fd (F 4093) (F 4093)))))&&(((((F 4029).all (fun a=>(F 4093).contains a))&&(N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] fw bq (F 4094) (F 4094)))&&((N [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 654473703 bq (F 4094) (F 4094))&&(N [(33,34),(31,35),(28,35),(27,28),(25,29),(24,31),(23,25),(22,31),(21,24),(20,26),(19,25),(18,28),(17,18),(16,30),(15,34),(14,32),(13,24),(12,34),(11,20),(10,32),(9,14),(7,26),(6,10),(5,22),(4,34),(3,16),(2,10),(1,28),(0,4)] dc bj T T)))&&(((N [(31,34),(29,31),(28,35),(27,33),(26,32),(25,31),(24,30),(23,27),(22,23),(19,33),(17,24),(16,17),(15,18),(13,30),(11,26),(10,11),(9,20),(7,32),(6,14),(5,29),(4,5),(3,23),(2,11),(1,35),(0,17)] dl bj T T)&&(N [(31,35),(29,31),(28,34),(27,33),(26,32),(25,31),(24,30),(23,27),(19,33),(17,24),(15,18),(13,30),(11,26),(9,20),(7,32),(6,14),(5,28),(3,22),(2,10),(1,34),(0,16)] 24696063447 bj T T))&&((N [(33,35),(29,35),(28,34),(27,31),(26,32),(25,29),(24,30),(23,31),(22,28),(21,25),(20,26),(19,25),(18,24),(17,30),(15,18),(13,24),(11,32),(9,20),(7,26),(6,14),(5,34),(3,22),(2,10),(1,28),(0,16)] 889195893 bj T T)&&(N [(29,31),(23,33),(19,27),(17,30),(15,18),(13,24),(11,32),(9,20),(7,26),(6,14),(5,34),(3,22),(2,10),(1,28),(0,16)] cl bj T T))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d5:((((((N [(34,35),(33,34),(25,26),(23,34),(22,33),(21,35),(20,31),(19,32),(18,30),(17,27),(16,29),(15,28),(14,26),(13,25),(12,24),(11,28),(10,27),(9,29),(8,25),(7,26),(6,24),(4,5),(3,5),(1,2)] fr 2929344 T T)&&(N [(32,33),(26,27),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(11,29),(10,28),(9,26),(8,27),(7,25),(6,24),(5,17),(4,16),(3,14),(2,15),(1,13),(0,12)] 117440967 2929344 T T))&&((N [(33,34),(29,34),(27,28),(23,33),(22,27),(21,27),(20,26),(19,25),(18,24),(17,32),(16,20),(15,26),(11,31),(10,19),(9,25),(8,13),(5,30),(4,18),(3,24),(2,12),(1,6)] 42530245056 dk (F 4031) (F 4094))&&(N [(32,33),(31,32),(26,27),(25,27),(23,29),(22,28),(21,25),(20,27),(19,26),(18,24),(17,29),(16,28),(15,26),(14,25),(13,27),(12,24),(11,29),(10,28),(9,25),(8,27),(7,26),(6,24),(5,17),(4,16),(3,13),(2,15),(1,14),(0,12)] 654313959 11451072 T T)))&&(((N [(33,34),(31,34),(27,28),(25,28),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,27),(15,25),(14,26),(13,28),(12,24),(9,10),(7,10),(5,17),(4,15),(3,13),(2,14),(1,16),(0,12)] 318846144 45771 T T)&&(N [(33,34),(31,32),(29,34),(28,35),(27,32),(26,32),(25,29),(24,30),(23,34),(22,32),(21,28),(20,34),(19,26),(18,30),(17,22),(16,34),(15,31),(14,16),(13,28),(12,30),(11,19),(10,31),(9,25),(8,13),(7,25),(6,24),(5,18),(4,30),(3,6),(2,12),(1,24)] 55616474355 ea (F 4031) (F 4094)))&&((N [(31,33),(25,27),(19,21),(13,15),(7,9),(1,3)] 66521665405 eg (F 4031) (F 4031))&&(N [(31,35),(30,32),(29,31),(28,34),(27,31),(26,32),(25,33),(24,30),(23,25),(22,34),(21,31),(20,30),(19,31),(18,32),(17,24),(15,18),(13,30),(12,14),(11,26),(10,16),(9,20),(8,14),(7,32),(6,8),(5,28),(3,22),(2,16),(1,34),(0,10)] 16106188815 bR (F 4031) (F 4091)))))&&((((N [(31,33),(30,32),(29,33),(25,27),(23,31),(22,28),(21,25),(20,24),(19,25),(18,26),(17,30),(15,18),(13,24),(12,14),(11,32),(10,16),(9,20),(8,14),(7,26),(6,8),(5,34),(3,22),(2,16),(1,28),(0,10)] ew bR (F 4031) (F 4091))&&(N [(31,33),(25,27),(19,21),(11,17),(10,16),(9,13),(8,14),(7,15),(6,12),(1,3)] fo dw T T))&&((N [(34,35),(33,34),(32,33),(28,29),(27,29),(26,29),(23,33),(22,32),(21,35),(20,34),(19,31),(18,30),(15,17),(14,16),(11,34),(10,33),(9,32),(8,35),(7,31),(6,30),(5,16),(4,15),(3,14),(2,17),(1,13),(0,12)] 42530402343 bq T T)&&(N [(33,34),(32,33),(31,32),(29,34),(27,28),(25,26),(23,31),(22,27),(21,25),(20,26),(19,27),(18,24),(17,32),(16,20),(15,26),(14,27),(13,14),(12,24),(11,33),(10,21),(9,27),(8,9),(7,15),(6,24),(5,30),(4,18),(3,24),(2,6),(1,12)] 49073541120 dk (F 4031) (F 4094))))&&(((N [(33,34),(32,33),(29,34),(27,28),(23,32),(22,27),(21,26),(20,27),(19,25),(18,24),(17,31),(16,19),(15,25),(14,15),(11,33),(10,21),(9,27),(8,9),(7,15),(6,24),(5,30),(4,18),(3,24),(2,6),(1,12)] 46892494848 dk (F 4031) (F 4094))&&(N [(33,35),(32,35),(31,33),(27,29),(25,26),(23,33),(22,34),(21,35),(20,31),(19,32),(18,30),(17,32),(16,34),(15,31),(14,33),(13,35),(12,30),(11,26),(10,28),(9,25),(8,27),(7,29),(6,24),(3,5),(2,3),(1,5)] 42530402304 11451072 T T))&&((N [(29,33),(28,35),(27,34),(26,32),(25,31),(24,30),(23,34),(22,33),(21,35),(20,32),(19,31),(18,30),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 37581109440 2929344 T T)&&(N [(33,34),(32,33),(29,34),(27,28),(23,32),(22,27),(21,26),(20,27),(19,25),(18,24),(17,31),(16,19),(15,25),(14,15),(11,33),(10,21),(9,27),(8,9),(7,15),(6,24),(5,30),(4,18),(3,24),(2,6),(1,12)] 46892494891 fq (F 4031) (F 4094))))))&&(((((N [(34,35),(32,35),(31,35),(29,32),(28,31),(27,33),(26,35),(25,34),(24,30),(23,26),(22,25),(21,27),(20,29),(19,28),(18,24),(17,34),(16,32),(15,33),(14,31),(13,35),(12,30),(11,28),(10,26),(9,27),(8,25),(7,29),(6,24),(4,5),(2,5),(1,5)] 44711280681 45771 T T)&&(N [(34,35),(33,34),(28,29),(27,28),(23,34),(22,33),(21,35),(20,32),(19,31),(18,30),(16,17),(15,17),(11,28),(10,27),(9,29),(8,26),(7,25),(6,24),(4,5),(3,5)] 38168309760 2929344 T T))&&(((F 4030).all (fun a=>(F 4094).contains a))&&((F 4030).all (fun a=>(F 4031).contains a))))&&(((N [(33,35),(31,34),(29,31),(28,33),(27,31),(26,32),(25,33),(24,30),(23,25),(22,35),(21,31),(20,30),(19,31),(18,32),(17,24),(16,26),(15,18),(13,30),(12,14),(11,26),(10,17),(9,20),(8,14),(7,32),(6,8),(5,29),(4,5),(3,23),(2,17),(1,35),(0,11)] 48318566445 bj T T)&&(N [(33,35),(31,34),(29,31),(28,33),(27,31),(26,32),(25,33),(24,30),(23,25),(22,35),(21,31),(20,32),(19,31),(18,30),(17,24),(16,17),(15,18),(13,30),(11,26),(10,11),(9,20),(7,32),(6,14),(5,29),(4,5),(3,23),(2,11),(1,35),(0,17)] 48318385005 bj T T))&&((N [(32,34),(31,35),(28,31),(26,31),(25,29),(24,35),(23,27),(22,33),(20,33),(19,23),(18,20),(17,24),(16,32),(15,18),(14,30),(13,26),(12,32),(11,29),(10,17),(9,23),(8,35),(7,11),(6,26),(5,26),(4,14),(3,20),(2,32),(1,8),(0,2)] dd bj T T)&&(N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] fw bq T T))))&&((((N [(33,34),(32,35),(29,33),(28,32),(27,32),(26,33),(25,31),(24,30),(23,29),(22,23),(21,35),(20,27),(19,25),(18,24),(17,25),(16,19),(15,31),(14,15),(11,27),(10,21),(9,33),(8,9),(7,15),(6,30),(5,24),(4,18),(3,30),(2,6),(1,12)] 45097328682 2929344 T T)&&(N [(31,33),(29,33),(25,27),(23,31),(22,28),(21,25),(20,26),(19,25),(18,24),(17,30),(15,18),(13,24),(11,32),(9,20),(7,26),(6,14),(5,34),(3,22),(2,10),(1,28),(0,16)] 486541149 bj T T))&&((N [(29,31),(23,32),(19,26),(17,34),(14,22),(13,28),(11,33),(10,15),(8,21),(7,27),(5,30),(4,12),(3,6),(2,18),(1,24)] ea ea (F 4031) (F 4094))&&(N [(32,34),(31,34),(26,28),(25,28),(20,22),(19,22),(14,16),(13,16),(8,10),(7,10),(2,4),(1,4)] 104025 45771 T T)))&&(((N [(33,34),(28,35),(27,28),(24,26),(23,28),(22,34),(21,22),(20,30),(19,31),(18,32),(17,24),(16,30),(15,18),(12,14),(11,25),(10,31),(9,19),(8,13),(6,8),(5,26),(4,32),(3,20),(2,14),(1,8),(0,2)] fh bR (F 4031) (F 4091))&&((F 4031).all (fun a=>a==63||(F 4030).contains a)))&&(([63,4032,258048,bt,ag].all (fun r=>(63::[4032,258048,bt,ag]).contains r))&&((F 4031).all (fun a=>a==4032||(F 4029).contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e7:(((((([4032,258048,bt,ag].all (fun r=>(4032::[258048,bt,ag]).contains r))&&((F 4031).all (fun a=>a==258048||(F 4027).contains a)))&&(([258048,bt,ag].all (fun r=>(258048::[bt,ag]).contains r))&&((F 4031).all (fun a=>a==bt||(F 4015).contains a))))&&((([bt,ag].all (fun r=>(bt::[ag]).contains r))&&((F 4031).all (fun a=>a==ag||(F 3999).contains a)))&&((b7 aq 12 13 (F 4031))&&(b7 bx 9 13 (F 3967)))))&&((((b7 3728270 8 13 (F 3839))&&(b7 aw 10 13 (F 3583)))&&((b7 af 11 13 (F 3071))&&(b7 ay 9 13 (F 2047))))&&(((b7 aq 12 13 (F 4030))&&(b7 aq 12 13 (F 4029)))&&(((F 4029).all (fun a=>(F 4031).contains a))&&(b7 cn 10 13 (F 4027))))))&&(((((N [(29,35),(28,34),(27,33),(26,31),(25,32),(24,30),(13,14),(7,8),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] 16110120975 bp (F 4087) (F 4094))&&(N [(31,32),(25,26),(13,14),(7,8),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] bp bp (F 4087) (F 4094)))&&((N [(33,35),(31,32),(30,34),(27,29),(25,26),(24,28),(15,17),(13,14),(12,16),(9,11),(7,8),(6,10),(5,21),(4,18),(3,23),(2,19),(1,20),(0,22)] 920346678 bp (F 4087) (F 4094))&&(N [(33,34),(30,33),(27,28),(24,27),(21,22),(18,21),(15,16),(12,15),(9,10),(6,9),(3,4),(0,3)] 42540625959 fg (F 4087) (F 4087))))&&(((N [(31,32),(25,26),(19,20),(13,14),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] 51266908160 cn (F 4031) (F 4031))&&(N [(32,34),(31,33),(30,34),(29,33),(26,28),(25,27),(24,26),(23,32),(21,24),(20,22),(19,26),(17,30),(16,18),(15,28),(14,22),(13,24),(12,22),(11,31),(10,19),(9,25),(8,13),(7,25),(6,28),(5,34),(4,22),(3,10),(2,16),(1,28),(0,4)] 255651840 bR (F 4031) (F 4091)))&&((N [(32,33),(31,32),(29,34),(28,35),(27,32),(26,31),(25,33),(24,30),(20,21),(19,21),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(11,16),(10,17),(9,14),(8,13),(7,15),(6,12),(5,22),(4,23),(3,20),(2,19),(1,21),(0,18)] 46182346795 385971671 (F 4087) (F 4094))&&(N [(31,35),(29,31),(28,32),(27,31),(26,30),(25,33),(24,34),(23,24),(21,32),(19,30),(18,22),(17,28),(16,22),(15,19),(14,16),(13,34),(12,20),(11,25),(10,19),(9,31),(8,13),(7,31),(6,32),(5,26),(4,20),(3,8),(2,14),(1,32),(0,2)] 187478720 gi (F 4031) (F 4087)))))&&((((N [(28,29),(27,29),(26,29),(22,23),(21,23),(20,23),(17,32),(16,35),(15,34),(14,33),(13,31),(12,30),(11,34),(10,33),(9,32),(8,35),(7,31),(6,30),(5,10),(4,9),(3,8),(2,11),(1,7),(0,6)] 42540466215 255652800 (F 4031) (F 4031))&&(N [(32,33),(31,33),(26,27),(25,26),(23,29),(22,28),(21,26),(20,25),(19,27),(18,24),(17,23),(16,22),(15,19),(14,21),(13,20),(12,18),(11,17),(10,16),(9,14),(8,13),(7,15),(6,12),(5,23),(4,22),(3,20),(2,19),(1,21),(0,18)] 46182349504 dw T T))&&((N [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(16,17),(15,17),(10,11),(9,11),(4,5),(3,5)] 9320640 2929344 T T)&&(N [(29,31),(28,35),(27,33),(26,34),(25,32),(24,30),(23,32),(22,31),(21,33),(20,35),(19,34),(18,30),(17,34),(16,32),(15,33),(14,31),(13,35),(12,30),(10,11),(8,11),(7,11),(4,5),(2,5),(1,5)] 44023417449 45771 T T)))&&(((N [(29,31),(28,35),(27,34),(26,32),(25,33),(24,30),(23,33),(22,31),(21,35),(20,32),(19,34),(18,30),(17,34),(16,33),(15,31),(14,32),(13,35),(12,30),(10,11),(9,11),(7,11),(4,5),(3,5),(1,5)] 37580966115 45771 T T)&&(N [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 11811205131 45771 T T))&&((N [(31,33),(25,27),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 2884299 45771 T T)&&(N [(31,32),(13,14),(11,29),(10,28),(9,27),(8,25),(7,26),(6,24),(5,23),(4,22),(3,21),(2,19),(1,20),(0,18)] 49085337645 fp T T))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d3:(((((((F 4023).all (fun a=>(F 4087).contains a))&&((F 4023).all (fun a=>(F 4031).contains a)))&&((b7 dj 11 13 (F 4023))&&(b7 ee 11 13 (F 4015))))&&(((b7 em 9 13 (F 3999))&&(b7 3728270 8 13 (F 3966)))&&(((F 3966).all (fun a=>(F 4094).contains a))&&(b7 ay 9 13 (F 3965)))))&&(((((F 3965).all (fun a=>(F 4093).contains a))&&(b7 ay 9 13 (F 3963)))&&(((F 3963).all (fun a=>(F 4091).contains a))&&(b7 bx 9 13 (F 3959))))&&((((F 3959).all (fun a=>(F 3967).contains a))&&(b7 cf 8 13 (F 3951)))&&((b7 ay 9 13 (F 3935))&&((F 3935).all (fun a=>(F 4063).contains a))))))&&(((((b7 3728270 8 13 (F 3838))&&((F 3838).all (fun a=>(F 3839).contains a)))&&((b7 3728270 8 13 (F 3837))&&((F 3837).all (fun a=>(F 3839).contains a))))&&(((b7 3728270 8 13 (F 3835))&&((F 3835).all (fun a=>(F 3839).contains a)))&&((b7 3728270 8 13 (F 3831))&&((F 3831).all (fun a=>(F 3839).contains a)))))&&((((b7 cf 8 13 (F 3823))&&(b7 ay 9 13 (F 3807)))&&(((F 3807).all (fun a=>(F 3839).contains a))&&(b7 3727374 7 13 (F 3582))))&&(((b7 df 9 13 (F 3581))&&(b7 cx 9 13 (F 3579)))&&((b7 3727374 7 13 (F 3575))&&(b7 cf 8 13 (F 3567)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h6:(((((b7 dg 8 13 (F 3551))&&(b7 cd 9 13 (F 3070)))&&((b7 af 11 13 (F 3069))&&(b7 db 10 13 (F 3067))))&&(((b7 af 11 13 (F 3063))&&(b7 dz 9 13 (F 3055)))&&((b7 af 11 13 (F 3039))&&((b7 10119590 8 13 (F 2046))&&((F 2046).all (fun a=>(F 4094).contains a))))))&&((((b7 ay 9 13 (F 2045))&&((F 2045).all (fun a=>(F 2047).contains a)))&&((b7 ay 9 13 (F 2043))&&((F 2043).all (fun a=>(F 2047).contains a))))&&(((b7 10117158 7 13 (F 2039))&&(b7 920350134 10 13 (F 2031)))&&(((F 2031).all (fun a=>(F 4079).contains a))&&((b7 ay 9 13 (F 2015))&&((F 2015).all (fun a=>(F 2047).contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1:(((((Y 58254 33412 24842 0xfffff 0 0 6 Dg)&&(Y 3727374 557060 3170314 0x3ffff 0 0 5 Dh))&&((Y 910 644 266 511 0 0 3 Di)&&(Y 3728270 557700 3170570 an bh 0x24922861 8 Dj)))&&(((Y bn ch 268435730 0xfffff 0 0 6 Ba)&&(Y bs ev 268435712 255 0 0 4 Bb))&&((Y 58254 33412 24842 0xfffff 32 33 5 Bc)&&(Y 975 644 331 32767 32 32 4 Bd))))&&((((Y ay ds fs bu bd 0x9258e48a0 9 Be)&&(Y af al ax ac 32 33 11 Bf))&&((Y 2663040 557696 2105344 255 0 0 3 Bg)&&(Y cz 101187588 273678354 0xfffff 32 33 5 Bh)))&&(((Y ce 12885065732 34371289128 an 32 33 7 Bi)&&(Y 5858710 525444 5333266 cb 32 32 7 Bj))&&((Y ct 234913796 268525594 an 32 33 7 Bk)&&(Y cm ga 51821674752 ak 32 32 8 Bl)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2:(((((Y 24966 132 24834 255 0 0 4 Bm)&&(Y af al ax ac bd 0x9a28e38e3 11 Bn))&&((Y cc 100663428 258 255 0 0 4 Bo)&&(Y 45771 33408 12363 0x3ffff 0 0 3 Bp)))&&(((Y bR eu 273768704 an 2080 2210 6 Bq)&&(Y ec 235438720 3170560 an 0 0 5 Br))&&((Y cy 235439744 275865856 aj bd 0x9248e2863 8 Bs)&&(Y bp cu 20213771 ar 0x20820 0x228e3 8 Bt))))&&((((Y 251720640 234914432 16806208 bg 32 32 4 Bu)&&(Y da es 268525850 aj bh 0x238628e3 8 Bv))&&((Y bn ch 268435730 0xfffff 32 33 5 Bw)&&(Y ci cv 24842 an 32 32 6 Bx)))&&(((Y bj ch 268525842 an 2080 2208 6 By)&&(Y cd cq 51539689784 aj be 0x249249248618a28a28a2 8 Bz))&&((Y 2929344 557696 2371648 0xfffff 32 32 4 Ca)&&(Y bq cv 16806219 ak bh 0x238e2821 7 Cb)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i3:(((((Y cj cq 51555418424 az 0x820820 0x8628a0 9 Cc)&&(Y 3993615 557060 3436555 0x7ffffff 32 32 6 Cd))&&((Y cm ga 51821674752 ak 2080 2144 7 Ce)&&(Y af al ax ac bv 0x239258628a2 11 Cf)))&&(((Y cl ch 285213011 an 32 32 7 Cg)&&(Y 3994575 557700 3436875 di 0x20820 0x21861 8 M8))&&((Y db cp 51555426362 bl bh 0x238618a2 10 M9)&&(Y af al ax ac 32 32 11 N0))))&&((((Y bj ch 268525842 an 32 32 7 N1)&&(Y 5326100 1028 5325072 4095 32 32 5 N2))&&((Y eo eu 273678592 0xfffff 32 32 5 N3)&&(Y dp ev 268525824 0xfffff 32 32 5 N4)))&&(((Y bR eu 273768704 an 0x20820 0x21861 7 N5)&&(Y bq cv 16806219 ak 32 32 8 N6))&&((Y 6923904 558720 6365184 0xfffff 32 33 5 N7)&&(Y 7190208 558720 6631488 an 2080 2144 6 N8)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i4:(((((Y 6923930 558720 6365210 an 32 32 6 N9)&&(Y 7989150 558724 7430426 ar bd 0x8618a28a3 8 O0))&&((Y fb f3 51539681280 cb 0 0 6 O1)&&(Y 654473664 637667456 16806208 bg 0 0 6 O2)))&&(((Y f8 570558592 16789568 0xfffff 0 0 4 O3)&&(Y fa f3 51539681338 aj bh 0x238e1861 8 O4))&&((Y af al ax ac 0x820820 0x8a28a3 11 O5)&&(Y 374867350 101188740 273678610 bg 32 32 7 O6))))&&((((Y cd cq 51539689784 aj bd 0x9628e4862 9 O7)&&(Y cj cq 51555418424 az 32 32 10 O8))&&((Y af al ax ac 32 32 11 O9)&&(Y dy gh 34359763234 bg 0x820820 0x861861 7 P0)))&&(((Y ei gg 51539697970 ak bd 0x9218a28a0 8 P1)&&(Y af al ax ac be 0x239249249659618a28a2 11 P2))&&((Y dg fy 3170314 bg 2080 2275 8 P3)&&(Y ca fy 17187299354 ar 32 32 9 P4)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i5:(((((Y aw bz co ae 32 32 10 P5)&&(Y 3727374 557060 3170314 0x3ffff 0 0 7 P6))&&((Y 10383399 655364 9728035 0x7ffffff 32 32 8 P7)&&(Y aw bz co ae 32 33 10 P8)))&&(((Y eb 168330880 274800640 an 32 33 7 P9)&&(Y gf 6543114372 258 4095 32 32 5 Q0))&&((Y ed 638192768 282157312 aj bd 0x8a38e1861 9 Q1)&&(Y aw bz co ae 32 32 10 Q2))))&&((((Y df 15032419972 17179959578 aj 0x820820 0x8e3862 9 Q3)&&(Y aw bz co ae 32 32 10 Q4))&&((Y aw bz co ae 32 34 10 Q5)&&(Y bp cu 20213771 ar 0x820820 0x8e38e3 8 Q6)))&&(((Y da es 268525850 aj 0x820820 0x8a18a3 8 Q7)&&(Y 7989150 558724 7430426 ar bh 0x228a38e3 8 Q8))&&((Y aw bz co ae bd 0x925861862 10 Q9)&&(Y af al ax ac 32 32 11 R0)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i6:(((((Y af al ax ac 32 33 11 R1)&&(Y 49932 33284 16648 511 0 0 4 R2))&&((Y bx cp 34371297322 ak 0x820820820820820820 0x9238e4924924924862 9 R3)&&(Y fk cp 35445305387 bl 32 32 10 R4)))&&(((Y eh gb 51808043264 cb 0x820820 0x8a28a0 7 R5)&&(Y af al ax ac bd 0x8a28e38e0 11 R6))&&((Y 3728270 557700 3170570 an 0x20820 0x218a2 7 R7)&&(Y ay ds fs bu cr 0x924924924862 9 R8))))&&((((Y af al ax ac 32 33 11 R9)&&(Y bx cp 34371297322 ak bk 0x239248618a28a2 8 S0))&&((Y dx gc 34359738658 cb 32 32 6 S1)&&(Y dv fz 34359763242 ak bv 0x248618a28a0 8 S2)))&&(((Y fm 15033076356 34371297578 ap 2080 2080 9 S3)&&(Y af al ax ac bk 0x249259a69a18a2 11 S4))&&((Y 3728270 557700 3170570 an bd 0x8e38e3861 8 S5)&&(Y ay ds fs bu 32 32 9 S6)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i7:(((((Y af al ax ac 32 33 11 S7)&&(Y af al ax ac 32 33 11 S8))&&((Y af al ax ac 32 34 11 S9)&&(Y br dq fj ap 0x20820 0x23920 9 T0)))&&(((Y br dq fj ap bh 0x228e3921 9 T1)&&(Y br dq fj ap bv 0x259618a28e3 9 T2))&&((Y cy 235439744 275865856 aj 0 0 7 T3)&&(Y bp cu 20213771 ar 0x20820 0x228a2 7 T4))))&&((((Y bf cg dh ae cw 0x248618a28a28e38e3 9 T5)&&(Y af al ax ac be 0x249659659658618a28a2 11 T6))&&((Y dz cu 275865626 ar bd 0x8e38e1861 9 T7)&&(Y bf cg dh ae 32 32 10 T8)))&&(((Y bf cg dh ae 32 33 10 T9)&&(Y bf cg dh ae 32 33 10 U0))&&((Y bf cg dh ae 32 33 10 U1)&&(Y cf cu 3170314 bg 0x20820 0x21861 7 U2)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i8:(((((Y 11184768 690816 10493952 0x3ffff 32 32 4 U3)&&(Y ci cv 24842 an 2080 2209 7 U4))&&((Y bf cg dh ae bd 0x9258a28a2 10 U5)&&(Y ff 7080643716 51821764914 cs 32 32 11 U6)))&&(((Y 62415 33412 29003 cb 32 32 6 U7)&&(Y em gh 35433509219 ar 0x820820 0x8a3861 9 U8))&&((Y fe gg 52613443955 bl 32 32 10 U9)&&(Y aq bi bw ad 32 33 12 V0))))&&((((Y fc 8590102016 51554353152 bg 0 0 5 V1)&&(Y ey 13623102976 51823771904 aj 0x20820 0x228a2 8 V2))&&((Y ee 13623266820 52898648441 ac bh 0x259628e3 11 V3)&&(Y aq bi bw ad 32 32 12 V4)))&&(((Y bq cv 16806219 ak 32 33 8 V5)&&(Y 385971648 ev 285307200 cb 32 32 6 V6))&&((Y ex fx 51808133178 ap 0x820820 0x8e3862 10 V7)&&(Y aq bi bw ad 32 33 12 V8)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i9:(((((Y fd gb 52898562368 bu 2080 2080 8 V9)&&(Y aq bi bw ad 0x820820 0x8e4924 12 W0))&&((Y dw gc 35450257763 aj 0x820820 0x8a2820 7 W1)&&(Y dk f5 34359746602 an 0 0 5 W2)))&&(((Y 11451072 690816 10760256 bg 2080 2080 5 W3)&&(Y ea 167806592 285290587 ar 0x820820 0x8a18a2 6 W4))&&((Y eg 7079988356 52898562419 ae bk 0x228e38628a28a2 9 W5)&&(Y fq f5 35433492587 ak 0x20820 0x22860 6 W6))))&&((((Y cn fx 35450286123 ap bo 0x9258a38e38618a2 9 W7)&&(Y aq bi bw ad bh 0x228a38e3 12 W8))&&((Y fl fz 35433509227 ae bk 0x249218a28a28e0 9 W9)&&(Y 520222687 es 285307227 az cw 0x259659629238628a2 9 X0)))&&(((Y aq bi bw ad bo 0x9659659628a28a2 12 X1)&&(Y fg 7080640516 51821764658 az 32 32 9 X2))&&((Y 385971671 ch 285307219 di 32 32 7 X3)&&(Y gi 738201088 284164352 bg 0 0 5 X4)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G1:((Y 255652800 235438720 20214080 ak 0x20820 0x218a0 7 X5)&&((Y fp 10738109056 35444240491 az bv 0x24924923821 8 X6)&&(Y dj 15804825604 35462082603 ac cr 0x8a38e48618a2 11 X7)))=true:=by decide +kernel
abbrev sO:=V 58254 33412 Dg (F 4094)
abbrev sS (k:ℕ) (s:I):=!U 58254 33412 24842 0xfffff 0 k true s.ls s.pz s.ws
abbrev b5:List I:=X 0xfffff 0 0 6 [] 58254 sO
lemma sW:b5.all (sS 6)=true:=by decide +kernel
lemma s0:J 58254 (F 4094) 6:=a9 (B (B (B (B i1)))) Z sW
lemma s1:J 3670926 (F 3839) 6:=O (B (B (B (B (B e3))))) s0
lemma e6:J 58254 (F 3839) 6:=O (E (B (B (B (B e3))))) s0
abbrev sP:=V 3727374 557060 Dh (F 4094)
abbrev sT (k:ℕ) (s:I):=!U 3727374 557060 3170314 0x3ffff 0 k true s.ls s.pz s.ws
abbrev B4:List I:=X 0x3ffff 0 0 5 [] 3727374 sP
lemma sX:B4.all (sT 5)=true:=by decide +kernel
lemma H0:J 3727374 (F 4094) 5:=a9 (E (B (B (B i1)))) Z sX
lemma tC:J 3727374 (F 3839) 5:=O (B (E (B (B (B e3))))) H0
abbrev sQ:=V 910 644 Di T
abbrev sU (k:ℕ) (s:I):=!U 910 644 266 511 0 k true s.ls s.pz s.ws
abbrev tA:List I:=X 511 0 0 3 [] 910 sQ
lemma sY:tA.all (sU 3)=true:=by decide +kernel
lemma m1:a2 910 3:=g0 (B (E (B (B i1)))) Z sY
lemma tD:a2 1573254 3:=a8 (O (E (E (B (B (B e3))))) (a4 m1))
lemma Dk:a2 49932 3:=a8 (O (B (B (E (B (B e3))))) (a4 m1))
abbrev sR:=V 3728270 557700 Dj (F 3839)
abbrev sV (k:ℕ) (s:I):=!U 3728270 557700 3170570 an bh k true s.ls s.pz s.ws
abbrev tB:List I:=X an bh 0x24922861 8 [] 3728270 sR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sZ:tB.all (sV 8)=true:=by decide +kernel
lemma v3:J 3728270 (F 3839) 8:=a9 (E (E (B (B i1)))) (G s1 (G e6 (G tC (G (a6 3839 tD) (G (a6 3839 Dk) Z))))) sZ
lemma tE:J 10119590 (F 3839) 8:=O (E (B (E (B (B e3))))) v3
abbrev mE:=V bn ch Ba (F 4093)
abbrev nL (k:ℕ) (s:I):=!U bn ch 268435730 0xfffff 0 k true s.ls s.pz s.ws
abbrev pZ:List I:=X 0xfffff 0 0 6 [] bn mE
lemma oS:pZ.all (nL 6)=true:=by decide +kernel
lemma r9:J bn (F 4093) 6:=a9 (B (B (E (B i1)))) Z oS
lemma rF:J de (F 3839) 6:=O (B (E (E (B (B e3))))) r9
abbrev mF:=V bs ev Bb (F 4093)
abbrev nM (k:ℕ) (s:I):=!U bs ev 268435712 255 0 k true s.ls s.pz s.ws
abbrev qA:List I:=X 255 0 0 4 [] bs mF
lemma oT:qA.all (nM 4)=true:=by decide +kernel
lemma j0:J bs (F 4093) 4:=a9 (E (B (E (B i1)))) Z oT
lemma rG:J dr (F 3839) 4:=O (E (E (E (B (B e3))))) j0
abbrev mG:=V 58254 33412 Bc T
abbrev nN (k:ℕ) (s:I):=!U 58254 33412 24842 0xfffff 32 k true s.ls s.pz s.ws
abbrev qB:List I:=X 0xfffff 32 33 5 [] 58254 mG
lemma oU:qB.all (nN 5)=true:=by decide +kernel
lemma g6:a2 58254 5:=g0 (B (E (E (B i1)))) (G m1 Z) oU
lemma t0:a2 dm 5:=a8 (O (B (B (B (E (B e3))))) (a4 g6))
lemma Ch:a2 en 3:=a8 (O (E (B (B (E (B e3))))) (a4 m1))
abbrev mH:=V 975 644 Bd (F 4093)
abbrev nO (k:ℕ) (s:I):=!U 975 644 331 32767 32 k true s.ls s.pz s.ws
abbrev qC:List I:=X 32767 32 32 4 [] 975 mH
lemma oV:qC.all (nO 4)=true:=by decide +kernel
lemma rH:J 975 (F 4093) 4:=a9 (E (E (E (B i1)))) (G (a6 4093 m1) Z) oV
lemma rI:J 38664290340 (F 3839) 4:=O (B (E (B (E (B e3))))) rH
abbrev mI:=V ay ds Be (F 3839)
abbrev nP (k:ℕ) (s:I):=!U ay ds fs bu bd k true s.ls s.pz s.ws
abbrev qD:List I:=X bu bd 0x9258e48a0 9 [] ay mI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oW:qD.all (nP 9)=true:=by decide +kernel
lemma G3:J ay (F 3839) 9:=a9 (B (B (B (E i1)))) (G tE (G rF (G rG (G (a6 3839 t0) (G (a6 3839 Ch) (G rI Z)))))) oW
lemma x2:J ay (F 2047) 9:=O (E (E (B (E (B e3))))) G3
abbrev mJ:=V af al Bf (F 2047)
abbrev nQ (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev qE:List I:=X ac 32 33 11 [] af mJ
lemma oX:qE.all (nQ 11)=true:=by decide +kernel
lemma rJ:a1 af (F 2047) 11 []:=d2 (E (B (B (E i1)))) (G x2 Z) oX
abbrev mK:=V 2663040 557696 Bg T
abbrev nR (k:ℕ) (s:I):=!U 2663040 557696 2105344 255 0 k true s.ls s.pz s.ws
abbrev qF:List I:=X 255 0 0 3 [] 2663040 mK
lemma oY:qF.all (nR 3)=true:=by decide +kernel
lemma G4:a2 2663040 3:=g0 (B (E (B (E i1)))) Z oY
lemma rK:a2 et 3:=a8 (O (B (B (E (E (B e3))))) (a4 G4))
abbrev mL:=V cz 101187588 Bh (F 3055)
abbrev nS (k:ℕ) (s:I):=!U cz 101187588 273678354 0xfffff 32 k true s.ls s.pz s.ws
abbrev qG:List I:=X 0xfffff 32 33 5 [] cz mL
lemma oZ:qG.all (nS 5)=true:=by decide +kernel
lemma n9:J cz (F 3055) 5:=a9 (E (E (B (E i1)))) (G (a6 3055 rK) Z) oZ
lemma rL:J 47256354816 (F 3575) 5:=O (E (B (E (E (B e3))))) n9
abbrev mM:=V ce 12885065732 Bi (F 3575)
abbrev nT (k:ℕ) (s:I):=!U ce 12885065732 34371289128 an 32 k true s.ls s.pz s.ws
abbrev qH:List I:=X an 32 33 7 [] ce mM
lemma pA:qH.all (nT 7)=true:=by decide +kernel
lemma u8:J ce (F 3575) 7:=a9 (B (B (E (E i1)))) (G rL Z) pA
lemma rM:J ck (F 3039) 7:=O (B (E (E (E (B e3))))) u8
lemma Ci:J 5768598 (F 4094) 6:=O (E (E (E (E (B e3))))) s0
abbrev mN:=V 5858710 525444 Bj (F 4094)
abbrev nU (k:ℕ) (s:I):=!U 5858710 525444 5333266 cb 32 k true s.ls s.pz s.ws
abbrev qI:List I:=X cb 32 32 7 [] 5858710 mN
lemma pB:qI.all (nU 7)=true:=by decide +kernel
lemma rN:J 5858710 (F 4094) 7:=a9 (E (B (E (E i1)))) (G Ci Z) pB
lemma rO:J 55848422656 (F 4063) 7:=O (B (B (B (B (E e3))))) rN
lemma Cj:J 469876764 (F 3055) 5:=O (E (B (B (B (E e3))))) n9
abbrev mO:=V ct 234913796 Bk (F 3055)
abbrev nV (k:ℕ) (s:I):=!U ct 234913796 268525594 an 32 k true s.ls s.pz s.ws
abbrev qJ:List I:=X an 32 33 7 [] ct mO
lemma pC:qJ.all (nV 7)=true:=by decide +kernel
lemma u9:J ct (F 3055) 7:=a9 (B (E (E (E i1)))) (G Cj Z) pC
lemma rP:J ft (F 3039) 7:=O (B (E (B (B (E e3))))) u9
lemma rQ:J fu (F 3039) 7:=O (E (E (B (B (E e3))))) u9
lemma rR:J ej (F 2039) 7:=O (B (B (E (B (E e3))))) u8
abbrev mP:=V cm ga Bl (F 2039)
abbrev nW (k:ℕ) (s:I):=!U cm ga 51821674752 ak 32 k true s.ls s.pz s.ws
abbrev qK:List I:=X ak 32 32 8 [] cm mP
lemma pD:qK.all (nW 8)=true:=by decide +kernel
lemma rS:J cm (F 2039) 8:=a9 (E (E (E (E i1)))) (G rR Z) pD
lemma rT:J ef (F 3039) 8:=O (E (B (E (B (E e3))))) rS
abbrev mQ:=V 24966 132 Bm (F 4094)
abbrev nX (k:ℕ) (s:I):=!U 24966 132 24834 255 0 k true s.ls s.pz s.ws
abbrev qL:List I:=X 255 0 0 4 [] 24966 mQ
lemma pE:qL.all (nX 4)=true:=by decide +kernel
lemma h7:J 24966 (F 4094) 4:=a9 (B (B (B (B i2)))) Z pE
lemma rU:J 21480080640 (F 4063) 4:=O (B (E (E (B (E e3))))) h7
abbrev mR:=V af al Bn (F 3039)
abbrev nY (k:ℕ) (s:I):=!U af al ax ac bd k true s.ls s.pz s.ws
abbrev qM:List I:=X ac bd 0x9a28e38e3 11 [ah] af mR
lemma pF:qM.all (nY 11)=true:=by decide +kernel
lemma rV:a1 af (F 3039) 11 [ah]:=d2 (E (B (B (B i2)))) (G rM (G (b3 (E (E (E (B (E e3))))) rO) (G rP (G rQ (G rT (G (b3 (E (E (E (B (E e3))))) rU) Z)))))) pF
abbrev mS:=V cc 100663428 Bo (F 4094)
abbrev nZ (k:ℕ) (s:I):=!U cc 100663428 258 255 0 k true s.ls s.pz s.ws
abbrev qN:List I:=X 255 0 0 4 [] cc mS
lemma pG:qN.all (nZ 4)=true:=by decide +kernel
lemma m0:J cc (F 4094) 4:=a9 (B (E (B (B i2)))) Z pG
lemma rW:J 170434560 (F 4091) 4:=O (B (B (B (E (E e3))))) m0
abbrev mT:=V 45771 33408 Bp T
abbrev oA (k:ℕ) (s:I):=!U 45771 33408 12363 0x3ffff 0 k true s.ls s.pz s.ws
abbrev qO:List I:=X 0x3ffff 0 0 3 [] 45771 mT
lemma pH:qO.all (oA 3)=true:=by decide +kernel
lemma j4:a2 45771 3:=g0 (E (E (B (B i2)))) Z pH
lemma Ck:a2 374956032 3:=a8 (O (E (B (B (E (E e3))))) (a4 j4))
lemma Cl:a2 5858688 3:=a8 (O (B (E (B (E (E e3))))) (a4 j4))
abbrev mU:=V bR eu Bq (F 4091)
abbrev oB (k:ℕ) (s:I):=!U bR eu 273768704 an 2080 k true s.ls s.pz s.ws
abbrev qP:List I:=X an 2080 2210 6 [] bR mU
lemma pI:qP.all (oB 6)=true:=by decide +kernel
lemma q3:J bR (F 4091) 6:=a9 (B (B (E (B i2)))) (G (a6 4091 Ck) (G (a6 4091 Cl) Z)) pI
abbrev mV:=V ec 235438720 Br T
abbrev oC (k:ℕ) (s:I):=!U ec 235438720 3170560 an 0 k true s.ls s.pz s.ws
abbrev qQ:List I:=X an 0 0 5 [] ec mV
lemma pJ:qQ.all (oC 5)=true:=by decide +kernel
lemma Cm:a2 ec 5:=g0 (E (B (E (B i2)))) Z pJ
lemma Cn:a2 503441280 5:=a8 (O (E (E (B (E (E e3))))) (a4 Cm))
lemma rX:J 2663040 (F 4091) 4:=O (B (B (E (E (E e3))))) m0
abbrev mW:=V cy 235439744 Bs (F 4091)
abbrev oD (k:ℕ) (s:I):=!U cy 235439744 275865856 aj bd k true s.ls s.pz s.ws
abbrev qR:List I:=X aj bd 0x9248e2863 8 [] cy mW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pK:qR.all (oD 8)=true:=by decide +kernel
lemma G5:J cy (F 4091) 8:=a9 (B (E (E (B i2)))) (G rW (G q3 (G (a6 4091 Cn) (G rX (G (a6 4091 Ck) (G (a6 4091 Cl) Z)))))) pK
lemma Co:J cx (F 3071) 8:=O (E (B (E (E (E e3))))) G5
lemma rY:J 201375756 (F 4094) 4:=O (B (E (E (E (E e3))))) m0
lemma rZ:J et (F 4094) 4:=O (E (E (E (E (E e3))))) m0
abbrev mX:=V bp cu Bt (F 4094)
abbrev oE (k:ℕ) (s:I):=!U bp cu 20213771 ar 0x20820 k true s.ls s.pz s.ws
abbrev qS:List I:=X ar 0x20820 0x228e3 8 [] bp mX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL:qS.all (oE 8)=true:=by decide +kernel
lemma x3:J bp (F 4094) 8:=a9 (E (E (E (B i2)))) (G rY (G rZ (G H0 Z))) pL
lemma Cp:J ca (F 4087) 8:=O (B (B (B (B (B d8))))) x3
lemma sB:J 469763840 (F 3071) 4:=O (E (B (B (B (B d8))))) m0
lemma sC:J bs (F 3071) 4:=O (B (E (B (B (B d8))))) m0
lemma x4:a2 116508 5:=a8 (O (E (E (B (B (B d8))))) (a4 g6))
lemma Cq:J ct (F 3071) 6:=O (B (B (E (B (B d8))))) q3
lemma G6:a2 117469632 3:=a8 (O (E (B (E (B (B d8))))) (a4 j4))
abbrev mY:=V 251720640 234914432 Bu T
abbrev oF (k:ℕ) (s:I):=!U 251720640 234914432 16806208 bg 32 k true s.ls s.pz s.ws
abbrev qT:List I:=X bg 32 32 4 [] 251720640 mY
lemma pM:qT.all (oF 4)=true:=by decide +kernel
lemma sD:a2 251720640 4:=g0 (B (B (B (E i2)))) (G G6 Z) pM
lemma Cr:a2 436315802 4:=a8 (O (B (E (E (B (B d8))))) (a4 sD))
abbrev mZ:=V da es Bv (F 3071)
abbrev oG (k:ℕ) (s:I):=!U da es 268525850 aj bh k true s.ls s.pz s.ws
abbrev qU:List I:=X aj bh 0x238628e3 8 [] da mZ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pN:qU.all (oG 8)=true:=by decide +kernel
lemma Cs:J da (F 3071) 8:=a9 (E (B (B (E i2)))) (G sB (G sC (G (a6 3071 x4) (G Cq (G (a6 3071 Cr) Z))))) pN
lemma Ct:J ep (F 3071) 8:=O (E (E (E (B (B d8))))) Cs
lemma v0:a2 du 5:=a8 (O (B (B (B (E (B d8))))) (a4 g6))
lemma sE:a2 1430 3:=a8 (O (E (B (B (E (B d8))))) (a4 m1))
abbrev nA:=V bn ch Bw T
abbrev oH (k:ℕ) (s:I):=!U bn ch 268435730 0xfffff 32 k true s.ls s.pz s.ws
abbrev qV:List I:=X 0xfffff 32 33 5 [] bn nA
lemma pO:qV.all (oH 5)=true:=by decide +kernel
lemma o1:a2 bn 5:=g0 (B (E (B (E i2)))) (G sE Z) pO
lemma G7:a2 47244820524 5:=a8 (O (B (E (B (E (B d8))))) (a4 o1))
lemma Cu:a2 47244643116 5:=a8 (O (E (E (B (E (B d8))))) (a4 o1))
lemma B2:a2 dn 5:=a8 (O (B (B (E (E (B d8))))) (a4 o1))
lemma Cv:a2 216372 5:=a8 (O (E (B (E (E (B d8))))) (a4 g6))
abbrev nB:=V ci cv Bx T
abbrev oI (k:ℕ) (s:I):=!U ci cv 24842 an 32 k true s.ls s.pz s.ws
abbrev qW:List I:=X an 32 32 6 [] ci nB
lemma pP:qW.all (oI 6)=true:=by decide +kernel
lemma x5:a2 ci 6:=g0 (E (E (B (E i2)))) (G g6 Z) pP
lemma sF:a2 64424759040 6:=a8 (O (B (E (E (E (B d8))))) (a4 x5))
lemma sG:a2 369188886 3:=a8 (O (E (E (E (E (B d8))))) (a4 j4))
abbrev nC:=V bj ch By T
abbrev oJ (k:ℕ) (s:I):=!U bj ch 268525842 an 2080 k true s.ls s.pz s.ws
abbrev qX:List I:=X an 2080 2208 6 [] bj nC
lemma pQ:qX.all (oJ 6)=true:=by decide +kernel
lemma h5:a2 bj 6:=g0 (B (B (E (E i2)))) (G o1 (G sG Z)) pQ
lemma B3:a2 ck 6:=a8 (O (B (B (B (B (E d8))))) (a4 h5))
lemma sH:a2 38654855424 3:=a8 (O (E (B (B (B (E d8))))) (a4 m1))
lemma Cw:a2 180268 3:=a8 (O (B (E (B (B (E d8))))) (a4 m1))
lemma Cx:a2 3380 3:=a8 (O (E (E (B (B (E d8))))) (a4 m1))
lemma Cy:a2 60129771576 3:=a8 (O (B (B (E (B (E d8))))) (a4 j4))
abbrev nD:=V cd cq Bz T
abbrev oK (k:ℕ) (s:I):=!U cd cq 51539689784 aj be k true s.ls s.pz s.ws
abbrev qY:List I:=X aj be 0x249249248618a28a28a2 8 [] cd nD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pR:qY.all (oK 8)=true:=by decide +kernel
lemma Cz:a2 cd 8:=g0 (E (B (E (E i2)))) (G v0 (G G7 (G Cu (G B2 (G Cv (G x4 (G sF (G B3 (G sH (G Ch (G Cw (G Cx (G Cy Z))))))))))))) pR
lemma Da:a2 er 6:=a8 (O (E (B (E (B (E d8))))) (a4 h5))
abbrev nE:=V 2929344 557696 Ca T
abbrev oL (k:ℕ) (s:I):=!U 2929344 557696 2371648 0xfffff 32 k true s.ls s.pz s.ws
abbrev qZ:List I:=X 0xfffff 32 32 4 [] 2929344 nE
lemma pS:qZ.all (oL 4)=true:=by decide +kernel
lemma j5:a2 2929344 4:=g0 (B (E (E (E i2)))) (G G4 Z) pS
lemma Db:a2 218157069 4:=a8 (O (B (E (E (B (E d8))))) (a4 j5))
lemma G8:a2 184594443 3:=a8 (O (E (E (E (B (E d8))))) (a4 j4))
abbrev nF:=V bq cv Cb T
abbrev oM (k:ℕ) (s:I):=!U bq cv 16806219 ak bh k true s.ls s.pz s.ws
abbrev rA:List I:=X ak bh 0x238e2821 7 [] bq nF
lemma pT:rA.all (oM 7)=true:=by decide +kernel
lemma x6:a2 bq 7:=g0 (E (E (E (E i2)))) (G g6 (G x5 (G Db (G G8 (G G6 Z))))) pT
lemma sI:a2 ez 7:=a8 (O (B (B (B (E (E d8))))) (a4 x6))
abbrev nG:=V cj cq Cc (F 3071)
abbrev oN (k:ℕ) (s:I):=!U cj cq 51555418424 az 0x820820 k true s.ls s.pz s.ws
abbrev rB:List I:=X az 0x820820 0x8628a0 9 [] cj nG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pU:rB.all (oN 9)=true:=by decide +kernel
lemma Dc:J cj (F 3071) 9:=a9 (B (B (B (B i3)))) (G (a6 3071 Cz) (G (a6 3071 B3) (G (a6 3071 Da) (G (a6 3071 sI) Z)))) pU
lemma x7:a2 5768598 5:=a8 (O (E (B (B (E (E d8))))) (a4 g6))
abbrev nH:=V 3993615 557060 Cd (F 4094)
abbrev oO (k:ℕ) (s:I):=!U 3993615 557060 3436555 0x7ffffff 32 k true s.ls s.pz s.ws
abbrev rC:List I:=X 0x7ffffff 32 32 6 [] 3993615 nH
lemma pV:rC.all (oO 6)=true:=by decide +kernel
lemma G9:J 3993615 (F 4094) 6:=a9 (E (B (B (B i3)))) (G H0 Z) pV
lemma sJ:J 14377014 (F 4087) 6:=O (B (E (B (E (E d8))))) G9
lemma Dd:a2 ej 6:=a8 (O (E (E (B (E (E d8))))) (a4 h5))
lemma sK:a2 920128896 5:=a8 (O (B (B (E (E (E d8))))) (a4 Cm))
abbrev nI:=V cm ga Ce T
abbrev oP (k:ℕ) (s:I):=!U cm ga 51821674752 ak 2080 k true s.ls s.pz s.ws
abbrev rD:List I:=X ak 2080 2144 7 [] cm nI
lemma pW:rD.all (oP 7)=true:=by decide +kernel
lemma sL:a2 cm 7:=g0 (B (E (B (B i3)))) (G Dd (G sK Z)) pW
lemma De:a2 ef 7:=a8 (O (E (B (E (E (E d8))))) (a4 sL))
abbrev nJ:=V af al Cf (F 3063)
abbrev oQ (k:ℕ) (s:I):=!U af al ax ac bv k true s.ls s.pz s.ws
abbrev G2:List I:=X ac bv 0x239258628a2 11 [ag,ah] af nJ
abbrev B1:=G2.flatMap (fun s=>l9 af ac bv 10 (true,s))
abbrev A0 (q:Bool×I):=!U af al ax ac bv 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ii:(B1.take 8).all (A0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ij:(B1.drop 8).all (A0)=true:=by decide +kernel
lemma Vl:B1.all (A0)=true:=n3 B1 A0 8 Ii Ij
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pX:G2.all (oQ 11)=true:=q4 af al ax ac bv 8 G2 (by decide +kernel) Vl
lemma sM:a1 af (F 3063) 11 [ag,ah]:=d2 (E (E (B (B i3)))) (G (b3 (B (E (E (E (E d8))))) Co) (G (b3 (E (E (E (E (E d8))))) Cp) (G (b3 (B (E (E (E (E d8))))) Ct) (G (b3 (B (E (E (E (E d8))))) Dc) (G (a6 3063 x7) (G (b3 (E (E (E (E (E d8))))) sJ) (G (a6 3063 De) Z))))))) pX
abbrev nK:=V cl ch Cg (F 4093)
abbrev oR (k:ℕ) (s:I):=!U cl ch 285213011 an 32 k true s.ls s.pz s.ws
abbrev rE:List I:=X an 32 32 7 [] cl nK
lemma pY:rE.all (oR 7)=true:=by decide +kernel
lemma v2:J cl (F 4093) 7:=a9 (B (B (E (B i3)))) (G r9 Z) pY
lemma Df:J ck (F 4091) 7:=O (B (B (B (B (B c6))))) v2
lemma sN:J dt (F 4091) 7:=O (E (B (B (B (B c6))))) v2
lemma X8:J 3670926 (F 4094) 6:=O (B (E (B (B (B c6))))) s0
abbrev Ir:=V 3994575 557700 M8 (F 4094)
abbrev Mx (k:ℕ) (s:I):=!U 3994575 557700 3436875 di 0x20820 k true s.ls s.pz s.ws
abbrev Vm:List I:=X di 0x20820 0x21861 8 [] 3994575 Ir
lemma Re:Vm.all (Mx 8)=true:=by decide +kernel
lemma Zl:J 3994575 (F 4094) 8:=a9 (E (B (E (B i3)))) (G X8 (G s0 (G G9 Z))) Re
lemma Zm:J 57996435510 (F 4091) 8:=O (E (E (B (B (B c6))))) Zl
lemma Zn:J ca (F 4091) 8:=O (B (B (E (B (B c6))))) x3
lemma Zo:J 14377014 (F 4091) 6:=O (E (B (E (B (B c6))))) G9
abbrev Is:=V db cp M9 (F 3067)
abbrev My (k:ℕ) (s:I):=!U db cp 51555426362 bl bh k true s.ls s.pz s.ws
abbrev Vn:List I:=X bl bh 0x238618a2 10 [] db Is
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:Vn.all (My 10)=true:=by decide +kernel
lemma X9:J db (F 3067) 10:=a9 (B (E (E (B i3)))) (G (b3 (B (E (E (B (B c6))))) Df) (G (b3 (B (E (E (B (B c6))))) sN) (G (b3 (B (E (E (B (B c6))))) Zm) (G (b3 (B (E (E (B (B c6))))) Zn) (G (b3 (B (E (E (B (B c6))))) Zo) Z))))) Rf
abbrev It:=V af al N0 (F 3067)
abbrev Mz (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Vo:List I:=X ac 32 32 11 [16515072,ag,ah] af It
lemma Rg:Vo.all (Mz 11)=true:=by decide +kernel
lemma Zp:a1 af (F 3067) 11 [16515072,ag,ah]:=d2 (E (E (E (B i3)))) (G X9 Z) Rg
abbrev Iu:=V bj ch N1 (F 4093)
abbrev Na (k:ℕ) (s:I):=!U bj ch 268525842 an 32 k true s.ls s.pz s.ws
abbrev Vp:List I:=X an 32 32 7 [] bj Iu
lemma Rh:Vp.all (Na 7)=true:=by decide +kernel
lemma Zq:J bj (F 4093) 7:=a9 (B (B (B (E i3)))) (G r9 Z) Rh
lemma Zr:J er (F 4093) 7:=O (E (E (E (B (B c6))))) Zq
lemma Y0:J 83220 (F 4094) 4:=O (B (B (B (E (B c6))))) h7
abbrev Iv:=V 5326100 1028 N2 (F 4094)
abbrev Nb (k:ℕ) (s:I):=!U 5326100 1028 5325072 4095 32 k true s.ls s.pz s.ws
abbrev Vq:List I:=X 4095 32 32 5 [] 5326100 Iv
lemma Ri:Vq.all (Nb 5)=true:=by decide +kernel
lemma Zs:J 5326100 (F 4094) 5:=a9 (E (B (B (E i3)))) (G Y0 Z) Ri
lemma Zt:J 340870400 (F 4079) 5:=O (E (B (B (E (B c6))))) Zs
abbrev Iw:=V eo eu N3 (F 4093)
abbrev Nc (k:ℕ) (s:I):=!U eo eu 273678592 0xfffff 32 k true s.ls s.pz s.ws
abbrev Vr:List I:=X 0xfffff 32 32 5 [] eo Iw
lemma Rj:Vr.all (Nc 5)=true:=by decide +kernel
lemma Zu:J eo (F 4093) 5:=a9 (B (E (B (E i3)))) (G j0 Z) Rj
lemma Zv:J eo (F 4079) 5:=O (B (E (B (E (B c6))))) Zu
abbrev Ix:=V dp ev N4 (F 4093)
abbrev Nd (k:ℕ) (s:I):=!U dp ev 268525824 0xfffff 32 k true s.ls s.pz s.ws
abbrev Vs:List I:=X 0xfffff 32 32 5 [] dp Ix
lemma Rk:Vs.all (Nd 5)=true:=by decide +kernel
lemma Y1:J dp (F 4093) 5:=a9 (E (E (B (E i3)))) (G j0 Z) Rk
lemma Y2:J dp (F 4079) 5:=O (E (E (B (E (B c6))))) Y1
abbrev Iy:=V bR eu N5 (F 3823)
abbrev Nf (k:ℕ) (s:I):=!U bR eu 273768704 an 0x20820 k true s.ls s.pz s.ws
abbrev Vt:List I:=X an 0x20820 0x21861 7 [] bR Iy
lemma Rl:Vt.all (Nf 7)=true:=by decide +kernel
lemma E1:J bR (F 3823) 7:=a9 (B (B (E (E i3)))) (G (b3 (B (B (E (E (B c6))))) Zt) (G (b3 (B (B (E (E (B c6))))) Zv) (G (b3 (B (B (E (E (B c6))))) Y2) Z))) Rl
lemma Zw:J ew (F 3579) 7:=O (E (B (E (E (B c6))))) E1
abbrev Iz:=V bq cv N6 (F 3579)
abbrev Ng (k:ℕ) (s:I):=!U bq cv 16806219 ak 32 k true s.ls s.pz s.ws
abbrev Vu:List I:=X ak 32 32 8 [] bq Iz
lemma Rm:Vu.all (Ng 8)=true:=by decide +kernel
lemma Zx:J bq (F 3579) 8:=a9 (E (B (E (E i3)))) (G Zw Z) Rm
lemma Zy:J ez (F 3069) 8:=O (B (E (E (E (B c6))))) Zx
lemma Y3:J 3146508 (F 4093) 4:=O (E (E (E (E (B c6))))) h7
abbrev Ja:=V 6923904 558720 N7 (F 4093)
abbrev Nh (k:ℕ) (s:I):=!U 6923904 558720 6365184 0xfffff 32 k true s.ls s.pz s.ws
abbrev Vv:List I:=X 0xfffff 32 33 5 [] 6923904 Ja
lemma Rn:Vv.all (Nh 5)=true:=by decide +kernel
lemma q2:J 6923904 (F 4093) 5:=a9 (B (E (E (E i3)))) (G (a6 4093 G4) Z) Rn
abbrev Jb:=V 7190208 558720 N8 (F 4093)
abbrev Ni (k:ℕ) (s:I):=!U 7190208 558720 6631488 an 2080 k true s.ls s.pz s.ws
abbrev Vw:List I:=X an 2080 2144 6 [] 7190208 Jb
lemma Ro:Vw.all (Ni 6)=true:=by decide +kernel
lemma E2:J 7190208 (F 4093) 6:=a9 (E (E (E (E i3)))) (G q2 (G (a6 4093 j5) Z)) Ro
lemma Zz:J 7989120 (F 4093) 6:=O (B (B (B (B (E c6))))) E2
abbrev Jc:=V 6923930 558720 N9 (F 4093)
abbrev Nj (k:ℕ) (s:I):=!U 6923930 558720 6365210 an 32 k true s.ls s.pz s.ws
abbrev Vx:List I:=X an 32 32 6 [] 6923930 Jc
lemma Rp:Vx.all (Nj 6)=true:=by decide +kernel
lemma Y4:J 6923930 (F 4093) 6:=a9 (B (B (B (B i4)))) (G q2 Z) Rp
abbrev Jd:=V 7989150 558724 O0 (F 4093)
abbrev Nk (k:ℕ) (s:I):=!U 7989150 558724 7430426 ar bd k true s.ls s.pz s.ws
abbrev Vy:List I:=X ar bd 0x8618a28a3 8 [] 7989150 Jd
lemma Rq:Vy.all (Nk 8)=true:=by decide +kernel
lemma aA:J 7989150 (F 4093) 8:=a9 (E (B (B (B i4)))) (G Y3 (G (a6 4093 x7) (G (a6 4093 x4) (G (a6 4093 g6) (G Zz (G Y4 Z)))))) Rq
lemma aB:J 14380470 (F 4093) 8:=O (E (B (B (B (E c6))))) aA
abbrev Je:=V fb f3 O1 (F 3069)
abbrev Nl (k:ℕ) (s:I):=!U fb f3 51539681280 cb 0 k true s.ls s.pz s.ws
abbrev Vz:List I:=X cb 0 0 6 [] fb Je
lemma Rr:Vz.all (Nl 6)=true:=by decide +kernel
lemma aC:J fb (F 3069) 6:=a9 (B (E (B (B i4)))) Z Rr
lemma aD:J 53687299250 (F 4093) 6:=O (B (E (B (B (E c6))))) Y4
abbrev Jf:=V 654473664 637667456 O2 (F 2043)
abbrev Nm (k:ℕ) (s:I):=!U 654473664 637667456 16806208 bg 0 k true s.ls s.pz s.ws
abbrev Wa:List I:=X bg 0 0 6 [] 654473664 Jf
lemma Rs:Wa.all (Nm 6)=true:=by decide +kernel
lemma aE:J 654473664 (F 2043) 6:=a9 (E (E (B (B i4)))) Z Rs
lemma aF:J 27917395610 (F 3069) 6:=O (E (E (B (B (E c6))))) aE
abbrev Jg:=V f8 570558592 O3 (F 2043)
abbrev Nn (k:ℕ) (s:I):=!U f8 570558592 16789568 0xfffff 0 k true s.ls s.pz s.ws
abbrev Wb:List I:=X 0xfffff 0 0 4 [] f8 Jg
lemma Rt:Wb.all (Nn 4)=true:=by decide +kernel
lemma Y5:J f8 (F 2043) 4:=a9 (B (B (E (B i4)))) Z Rt
lemma aG:J 27917289114 (F 3069) 4:=O (B (B (E (B (E c6))))) Y5
lemma aH:J 233016 (F 3069) 4:=O (E (B (E (B (E c6))))) Y5
abbrev Jh:=V fa f3 O4 (F 3069)
abbrev No (k:ℕ) (s:I):=!U fa f3 51539681338 aj bh k true s.ls s.pz s.ws
abbrev Wc:List I:=X aj bh 0x238e1861 8 [] fa Jh
lemma Ru:Wc.all (No 8)=true:=by decide +kernel
lemma aI:J fa (F 3069) 8:=a9 (E (B (E (B i4)))) (G aC (G (b3 (B (E (E (B (E c6))))) aD) (G aF (G aG (G aH Z))))) Ru
abbrev Ji:=V af al O5 (F 3069)
abbrev Np (k:ℕ) (s:I):=!U af al ax ac 0x820820 k true s.ls s.pz s.ws
abbrev Wd:List I:=X ac 0x820820 0x8a28a3 11 [258048,16515072,ag,ah] af Ji
lemma Rv:Wd.all (Np 11)=true:=by decide +kernel
lemma aJ:a1 af (F 3069) 11 [258048,16515072,ag,ah]:=d2 (B (E (E (B i4)))) (G (b3 (B (E (E (B (E c6))))) Zr) (G Zy (G (b3 (B (E (E (B (E c6))))) aB) (G aI Z)))) Rv
lemma aK:J 216372 (F 4094) 6:=O (E (E (E (B (E c6))))) s0
abbrev Jj:=V 374867350 101188740 O6 (F 4094)
abbrev Nq (k:ℕ) (s:I):=!U 374867350 101188740 273678610 bg 32 k true s.ls s.pz s.ws
abbrev We:List I:=X bg 32 32 7 [] 374867350 Jj
lemma Rw:We.all (Nq 7)=true:=by decide +kernel
lemma aL:J 374867350 (F 4094) 7:=a9 (E (E (E (B i4)))) (G Ci Z) Rw
lemma aM:J 30064887580 (F 4094) 7:=O (B (B (B (E (E c6))))) aL
abbrev Jk:=V cd cq O7 (F 3070)
abbrev Nr (k:ℕ) (s:I):=!U cd cq 51539689784 aj bd k true s.ls s.pz s.ws
abbrev Wf:List I:=X aj bd 0x9628e4862 9 [] cd Jk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rx:Wf.all (Nr 9)=true:=by decide +kernel
lemma Y6:J cd (F 3070) 9:=a9 (B (B (B (E i4)))) (G (b3 (E (B (B (E (E c6))))) aK) (G (b3 (E (B (B (E (E c6))))) aM) (G (b3 (E (B (B (E (E c6))))) Y0) (G (a6 3070 B2) (G (a6 3070 B3) (G (a6 3070 Cy) Z)))))) Rx
abbrev Jl:=V cj cq O8 (F 3070)
abbrev Ns (k:ℕ) (s:I):=!U cj cq 51555418424 az 32 k true s.ls s.pz s.ws
abbrev Wg:List I:=X az 32 32 10 [] cj Jl
lemma Ry:Wg.all (Ns 10)=true:=by decide +kernel
lemma aN:J cj (F 3070) 10:=a9 (E (B (B (E i4)))) (G Y6 Z) Ry
abbrev Jm:=V af al O9 (F 3070)
abbrev Nt (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Wh:List I:=X ac 32 32 11 [4032,258048,16515072,ag,ah] af Jm
lemma Rz:Wh.all (Nt 11)=true:=by decide +kernel
lemma aO:a1 af (F 3070) 11 [4032,258048,16515072,ag,ah]:=d2 (B (E (B (E i4)))) (G aN Z) Rz
lemma aP:a2 40802347392 5:=a8 (O (B (E (B (E (E c6))))) (a4 o1))
lemma E3:a2 40802344998 5:=a8 (O (E (E (B (E (E c6))))) (a4 g6))
lemma Y7:a2 de 5:=a8 (O (B (B (E (E (E c6))))) (a4 o1))
lemma aQ:a2 158118 5:=a8 (O (E (B (E (E (E c6))))) (a4 g6))
abbrev Jn:=V dy gh P0 T
abbrev Nu (k:ℕ) (s:I):=!U dy gh 34359763234 bg 0x820820 k true s.ls s.pz s.ws
abbrev Wi:List I:=X bg 0x820820 0x861861 7 [] dy Jn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:Wi.all (Nu 7)=true:=by decide +kernel
lemma E4:a2 dy 7:=g0 (E (E (B (E i4)))) (G aP (G E3 (G Y7 (G aQ Z)))) Sa
lemma aR:a2 23622321558 5:=a8 (O (B (E (E (E (E c6))))) (a4 o1))
lemma aS:a2 23622411670 6:=a8 (O (E (E (E (E (E c6))))) (a4 h5))
abbrev Jo:=V ei gg P1 T
abbrev Nv (k:ℕ) (s:I):=!U ei gg 51539697970 ak bd k true s.ls s.pz s.ws
abbrev Wj:List I:=X ak bd 0x9218a28a0 8 [] ei Jo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:Wj.all (Nv 8)=true:=by decide +kernel
lemma Y8:a2 ei 8:=g0 (B (B (E (E i4)))) (G E4 (G v0 (G aR (G Cv (G aS (G Cx Z)))))) Sb
lemma aT:J df (F 3071) 8:=O (B (B (B (B (B e4))))) Cs
lemma E5:a2 dt 6:=a8 (O (E (B (B (B (B e4))))) (a4 h5))
lemma aU:J ft (F 3071) 6:=O (B (E (B (B (B e4))))) q3
lemma aV:J fu (F 3071) 6:=O (E (E (B (B (B e4))))) q3
abbrev Jp:=V af al P2 (F 3071)
abbrev Nw (k:ℕ) (s:I):=!U af al ax ac be k true s.ls s.pz s.ws
abbrev D5:List I:=X ac be 0x239249249659618a28a2 11 [63,4032,258048,16515072,ag,ah] af Jp
abbrev u5:=D5.flatMap (fun s=>l9 af ac be 10 (true,s))
abbrev u3 (q:Bool×I):=!U af al ax ac be 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hj:(u5.take 18).all (u3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:((u5.drop 18).take 2).all (u3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:(u5.drop 20).all (u3)=true:=by decide +kernel
lemma Il:u5.all (u3)=true:=n3 u5 u3 18 Hj (m9 u5 u3 18 2 Hk Hl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:D5.all (Nw 11)=true:=q4 af al ax ac be 8 D5 (by decide +kernel) Il
lemma aW:a1 af (F 3071) 11 [63,4032,258048,16515072,ag,ah]:=d2 (E (B (E (E i4)))) (G (a6 3071 Y8) (G Co (G Ct (G aT (G Dc (G (a6 3071 v0) (G (a6 3071 B2) (G (a6 3071 x7) (G (a6 3071 B3) (G (a6 3071 E5) (G aU (G aV (G (a6 3071 De) Z))))))))))))) Sc
lemma aX:a1 af (F 3071) 11 [4032,258048,16515072,ag,ah]:=f2 63 (B (B (E (B (B e4))))) aO (f1 (E (B (E (B (B e4))))) aW)
lemma aY:a1 af (F 3071) 11 [258048,16515072,ag,ah]:=f2 4032 (B (E (E (B (B e4))))) aJ (f1 (E (E (E (B (B e4))))) aX)
lemma aZ:a1 af (F 3071) 11 [16515072,ag,ah]:=f2 258048 (B (B (B (E (B e4))))) Zp (f1 (E (B (B (E (B e4))))) aY)
lemma bA:a1 af (F 3071) 11 [ag,ah]:=f2 16515072 (B (E (B (E (B e4))))) sM (f1 (E (E (B (E (B e4))))) aZ)
lemma bB:a1 af (F 3071) 11 [ah]:=f2 ag (B (B (E (E (B e4))))) rV (f1 (E (B (E (E (B e4))))) bA)
lemma Y9:J 12884951052 (F 3583) 4:=O (B (E (E (E (B e4))))) j0
lemma bC:J f0 (F 3583) 4:=O (E (E (E (E (B e4))))) j0
abbrev Jq:=V dg fy P3 (F 3551)
abbrev Nx (k:ℕ) (s:I):=!U dg fy 3170314 bg 2080 k true s.ls s.pz s.ws
abbrev Wk:List I:=X bg 2080 2275 8 [] dg Jq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:Wk.all (Nx 8)=true:=by decide +kernel
lemma x0:J dg (F 3551) 8:=a9 (B (E (E (E i4)))) (G (b3 (B (B (B (B (E e4))))) Y9) (G (b3 (B (B (B (B (E e4))))) bC) Z)) Sd
abbrev Jr:=V ca fy P4 (F 3551)
abbrev Ny (k:ℕ) (s:I):=!U ca fy 17187299354 ar 32 k true s.ls s.pz s.ws
abbrev Wl:List I:=X ar 32 32 9 [] ca Jr
lemma Se:Wl.all (Ny 9)=true:=by decide +kernel
lemma bD:J ca (F 3551) 9:=a9 (E (E (E (E i4)))) (G x0 Z) Se
abbrev Js:=V aw bz P5 (F 3551)
abbrev Nz (k:ℕ) (s:I):=!U aw bz co ae 32 k true s.ls s.pz s.ws
abbrev Wm:List I:=X ae 32 32 10 [] aw Js
lemma Sf:Wm.all (Nz 10)=true:=by decide +kernel
lemma bE:a1 aw (F 3551) 10 []:=d2 (B (B (B (B i5)))) (G bD Z) Sf
abbrev Jt:=V 3727374 557060 P6 (F 3575)
abbrev Oa (k:ℕ) (s:I):=!U 3727374 557060 3170314 0x3ffff 0 k true s.ls s.pz s.ws
abbrev Wn:List I:=X 0x3ffff 0 0 7 [] 3727374 Jt
lemma Sg:Wn.all (Oa 7)=true:=by decide +kernel
lemma E6:J 3727374 (F 3575) 7:=a9 (E (B (B (B i5)))) Z Sg
lemma Z0:J 10117158 (F 2039) 7:=O (E (B (B (B (E e4))))) E6
abbrev Ju:=V 10383399 655364 P7 (F 2039)
abbrev Ob (k:ℕ) (s:I):=!U 10383399 655364 9728035 0x7ffffff 32 k true s.ls s.pz s.ws
abbrev Wo:List I:=X 0x7ffffff 32 32 8 [] 10383399 Ju
lemma Sh:Wo.all (Ob 8)=true:=by decide +kernel
lemma bF:J 10383399 (F 2039) 8:=a9 (B (E (B (B i5)))) (G Z0 Z) Sh
lemma bG:J 7987230 (F 3575) 8:=O (B (E (B (B (E e4))))) bF
abbrev Jv:=V aw bz P8 (F 3575)
abbrev Oc (k:ℕ) (s:I):=!U aw bz co ae 32 k true s.ls s.pz s.ws
abbrev Wp:List I:=X ae 32 33 10 [ag] aw Jv
lemma Si:Wp.all (Oc 10)=true:=by decide +kernel
lemma bH:a1 aw (F 3575) 10 [ag]:=d2 (E (E (B (B i5)))) (G bG Z) Si
lemma bI:J 886263040 (F 3823) 7:=O (E (E (B (B (E e4))))) E1
abbrev Jw:=V eb 168330880 P9 (F 4093)
abbrev Od (k:ℕ) (s:I):=!U eb 168330880 274800640 an 32 k true s.ls s.pz s.ws
abbrev Wq:List I:=X an 32 33 7 [] eb Jw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sj:Wq.all (Od 7)=true:=by decide +kernel
lemma x1:J eb (F 4093) 7:=a9 (B (B (E (B i5)))) (G q2 Z) Sj
lemma bJ:J 647653760 (F 4079) 7:=O (B (B (E (B (E e4))))) x1
abbrev Jx:=V gf 6543114372 Q0 (F 4094)
abbrev Oe (k:ℕ) (s:I):=!U gf 6543114372 258 4095 32 k true s.ls s.pz s.ws
abbrev Wr:List I:=X 4095 32 32 5 [] gf Jx
lemma Sk:Wr.all (Oe 5)=true:=by decide +kernel
lemma bK:J gf (F 4094) 5:=a9 (E (B (E (B i5)))) (G m0 Z) Sk
lemma bM:J 905973120 (F 3839) 5:=O (E (B (E (B (E e4))))) bK
lemma bN:J 920346624 (F 4079) 6:=O (B (E (E (B (E e4))))) E2
abbrev Jy:=V ed 638192768 Q1 (F 3823)
abbrev Of (k:ℕ) (s:I):=!U ed 638192768 282157312 aj bd k true s.ls s.pz s.ws
abbrev Ws:List I:=X aj bd 0x8a38e1861 9 [] ed Jy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:Ws.all (Of 9)=true:=by decide +kernel
lemma bO:J ed (F 3823) 9:=a9 (B (E (E (B i5)))) (G bI (G (b3 (B (B (E (E (B c6))))) bJ) (G E1 (G (b3 (E (E (E (B (E e4))))) bM) (G (b3 (B (B (E (E (B c6))))) Y2) (G (b3 (B (B (E (E (B c6))))) bN) Z)))))) Sl
lemma Z1:J cx (F 3579) 9:=O (B (B (B (E (E e4))))) bO
abbrev Jz:=V aw bz Q2 (F 3579)
abbrev Og (k:ℕ) (s:I):=!U aw bz co ae 32 k true s.ls s.pz s.ws
abbrev Wt:List I:=X ae 32 32 10 [16515072,ag] aw Jz
lemma Sm:Wt.all (Og 10)=true:=by decide +kernel
lemma bP:a1 aw (F 3579) 10 [16515072,ag]:=d2 (E (E (E (B i5)))) (G Z1 Z) Sm
lemma bQ:J dn (F 4093) 6:=O (E (B (B (E (E e4))))) r9
lemma Z2:J 32212379520 (F 3583) 7:=O (B (E (B (E (E e4))))) x1
abbrev Ka:=V df 15032419972 Q3 (F 3581)
abbrev Oh (k:ℕ) (s:I):=!U df 15032419972 17179959578 aj 0x820820 k true s.ls s.pz s.ws
abbrev Wu:List I:=X aj 0x820820 0x8e3862 9 [] df Ka
lemma Sn:Wu.all (Oh 9)=true:=by decide +kernel
lemma Z3:J df (F 3581) 9:=a9 (B (B (B (E i5)))) (G (b3 (E (E (B (E (E e4))))) bQ) (G (b3 (B (B (E (E (E e4))))) Z2) (G (a6 3581 x4) (G (a6 3581 g6) Z)))) Sn
abbrev Kb:=V aw bz Q4 (F 3581)
abbrev Oi (k:ℕ) (s:I):=!U aw bz co ae 32 k true s.ls s.pz s.ws
abbrev Wv:List I:=X ae 32 32 10 [258048,16515072,ag] aw Kb
lemma So:Wv.all (Oi 10)=true:=by decide +kernel
lemma bS:a1 aw (F 3581) 10 [258048,16515072,ag]:=d2 (E (B (B (E i5)))) (G Z3 Z) So
lemma Z4:J 3727374 (F 3582) 7:=O (E (B (E (E (E e4))))) E6
abbrev Kc:=V aw bz Q5 (F 3582)
abbrev Oj (k:ℕ) (s:I):=!U aw bz co ae 32 k true s.ls s.pz s.ws
abbrev Ww:List I:=X ae 32 34 10 [4032,258048,16515072,ag] aw Kc
lemma Sp:Ww.all (Oj 10)=true:=by decide +kernel
lemma bT:a1 aw (F 3582) 10 [4032,258048,16515072,ag]:=d2 (B (E (B (E i5)))) (G Z4 Z) Sp
lemma bU:J 170434560 (F 3967) 4:=O (B (E (E (E (E e4))))) j0
lemma bV:J et (F 3967) 4:=O (E (E (E (E (E e4))))) j0
lemma bW:J 2928640 (F 3967) 4:=O (B (B (B (B (B e5))))) h7
lemma bX:J 1835015 (F 3967) 4:=O (E (B (B (B (B e5))))) h7
abbrev Kd:=V bp cu Q6 (F 3967)
abbrev Ok (k:ℕ) (s:I):=!U bp cu 20213771 ar 0x820820 k true s.ls s.pz s.ws
abbrev Wx:List I:=X ar 0x820820 0x8e38e3 8 [] bp Kd
lemma Sq:Wx.all (Ok 8)=true:=by decide +kernel
lemma bY:J bp (F 3967) 8:=a9 (E (E (B (E i5)))) (G bU (G bV (G bW (G bX Z)))) Sq
lemma bZ:J ca (F 3583) 8:=O (B (E (B (B (B e5))))) bY
lemma cA:J cc (F 3967) 4:=O (E (E (B (B (B e5))))) j0
abbrev Ke:=V da es Q7 (F 3967)
abbrev Ol (k:ℕ) (s:I):=!U da es 268525850 aj 0x820820 k true s.ls s.pz s.ws
abbrev Wy:List I:=X aj 0x820820 0x8a18a3 8 [] da Ke
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:Wy.all (Ol 8)=true:=by decide +kernel
lemma cB:J da (F 3967) 8:=a9 (B (B (E (E i5)))) (G cA (G (a6 3967 g6) (G (a6 3967 h5) (G (a6 3967 Cn) Z)))) Sr
lemma cC:J ep (F 3583) 8:=O (B (B (E (B (B e5))))) cB
lemma cD:J 6922240 (F 3967) 4:=O (E (B (E (B (B e5))))) h7
lemma Z5:J 3670030 (F 3967) 4:=O (B (E (E (B (B e5))))) h7
lemma cE:J 2663040 (F 3967) 4:=O (E (E (E (B (B e5))))) j0
abbrev Kf:=V 7989150 558724 Q8 (F 3967)
abbrev Om (k:ℕ) (s:I):=!U 7989150 558724 7430426 ar bh k true s.ls s.pz s.ws
abbrev Wz:List I:=X ar bh 0x228a38e3 8 [] 7989150 Kf
lemma Ss:Wz.all (Om 8)=true:=by decide +kernel
lemma E7:J 7989150 (F 3967) 8:=a9 (E (B (E (E i5)))) (G cD (G Z5 (G cE (G (a6 3967 x7) (G (a6 3967 g6) Z))))) Ss
lemma cF:J 7989150 (F 3583) 8:=O (B (B (B (E (B e5))))) E7
lemma cG:J 30064887552 (F 3583) 5:=O (E (B (B (E (B e5))))) q2
abbrev Kg:=V aw bz Q9 (F 3583)
abbrev On (k:ℕ) (s:I):=!U aw bz co ae bd k true s.ls s.pz s.ws
abbrev Xa:List I:=X ae bd 0x925861862 10 [63,4032,258048,16515072,ag] aw Kg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:Xa.all (On 10)=true:=by decide +kernel
lemma cH:a1 aw (F 3583) 10 [63,4032,258048,16515072,ag]:=d2 (B (E (E (E i5)))) (G Z2 (G bZ (G cC (G cF (G Y9 (G cG Z)))))) Su
lemma cI:a1 aw (F 3583) 10 [4032,258048,16515072,ag]:=f2 63 (B (E (B (E (B e5))))) bT (f1 (E (E (B (E (B e5))))) cH)
lemma cJ:a1 aw (F 3583) 10 [258048,16515072,ag]:=f2 4032 (B (B (E (E (B e5))))) bS (f1 (E (B (E (E (B e5))))) cI)
lemma cK:a1 aw (F 3583) 10 [16515072,ag]:=f2 258048 (B (E (E (E (B e5))))) bP (f1 (E (E (E (E (B e5))))) cJ)
lemma cL:a1 aw (F 3583) 10 [ag]:=f2 16515072 (B (B (B (B (E e5))))) bH (f1 (E (B (B (B (E e5))))) cK)
lemma cM:a1 aw (F 3583) 10 []:=f2 ag (B (E (B (B (E e5))))) bE (f1 (E (E (B (B (E e5))))) cL)
lemma Z6:J aw (F 3583) 10:=x8 cM
abbrev Kh:=V af al R0 (F 3583)
abbrev Oo (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Xb:List I:=X ac 32 32 11 [ai,ah] af Kh
lemma Sv:Xb.all (Oo 11)=true:=by decide +kernel
lemma cN:a1 af (F 3583) 11 [ai,ah]:=d2 (E (E (E (E i5)))) (G Z6 Z) Sv
abbrev Ki:=V af al R1 (F 3839)
abbrev Op (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Xc:List I:=X ac 32 33 11 [ao,ai,ah] af Ki
lemma Sw:Xc.all (Op 11)=true:=by decide +kernel
lemma cO:a1 af (F 3839) 11 [ao,ai,ah]:=d2 (B (B (B (B i6)))) (G G3 Z) Sw
lemma cP:J el (F 3967) 6:=O (B (B (E (B (E e5))))) r9
lemma cQ:J ek (F 3967) 7:=O (E (B (E (B (E e5))))) v2
lemma cR:J 45097328640 (F 3967) 4:=O (B (E (E (B (E e5))))) m0
lemma cS:J f0 (F 3967) 4:=O (E (E (E (B (E e5))))) j0
lemma cT:J dr (F 3967) 4:=O (B (B (B (E (E e5))))) j0
lemma cU:J 10117120 (F 3967) 4:=O (E (B (B (E (E e5))))) h7
lemma cV:J 9961510 (F 3967) 4:=O (B (E (B (E (E e5))))) h7
lemma cW:J 3727360 (F 3967) 4:=O (E (E (B (E (E e5))))) h7
abbrev Kj:=V 49932 33284 R2 (F 4094)
abbrev Oq (k:ℕ) (s:I):=!U 49932 33284 16648 511 0 k true s.ls s.pz s.ws
abbrev Xd:List I:=X 511 0 0 4 [] 49932 Kj
lemma Sx:Xd.all (Oq 4)=true:=by decide +kernel
lemma Z7:J 49932 (F 4094) 4:=a9 (E (B (B (B i6)))) Z Sx
lemma cX:J 11182080 (F 3967) 4:=O (B (B (E (E (E e5))))) Z7
abbrev Kk:=V bx cp R3 (F 3967)
abbrev Os (k:ℕ) (s:I):=!U bx cp 34371297322 ak 0x820820820820820820 k true s.ls s.pz s.ws
abbrev Xe:List I:=X ak 0x820820820820820820 0x9238e4924924924862 9 [] bx Kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:Xe.all (Os 9)=true:=by decide +kernel
lemma E8:J bx (F 3967) 9:=a9 (B (E (B (B i6)))) (G cP (G cQ (G cR (G cS (G cT (G cU (G cV (G cW (G Z5 (G (a6 3967 t0) (G (a6 3967 E3) (G cX Z)))))))))))) Sy
lemma cY:J bx (F 3839) 9:=O (E (B (E (E (E e5))))) E8
abbrev Kl:=V fk cp R4 (F 3839)
abbrev Ot (k:ℕ) (s:I):=!U fk cp 35445305387 bl 32 k true s.ls s.pz s.ws
abbrev Xf:List I:=X bl 32 32 10 [] fk Kl
lemma Sz:Xf.all (Ot 10)=true:=by decide +kernel
lemma cZ:J fk (F 3839) 10:=a9 (E (E (B (B i6)))) (G cY Z) Sz
lemma dA:J db (F 3967) 10:=O (B (E (E (E (E e5))))) cZ
lemma dB:J 49404185472 (F 3967) 7:=O (E (E (E (E (E e5))))) x1
lemma dC:J 56706993408 (F 4093) 6:=O (B (B (B (B (B e8))))) r9
lemma Z8:J 40802191744 (F 4093) 4:=O (E (B (B (B (B e8))))) j0
lemma dD:J fv (F 4093) 4:=O (B (E (B (B (B e8))))) j0
abbrev Km:=V eh gb R5 (F 4093)
abbrev Ou (k:ℕ) (s:I):=!U eh gb 51808043264 cb 0x820820 k true s.ls s.pz s.ws
abbrev Xg:List I:=X cb 0x820820 0x8a28a0 7 [] eh Km
lemma Ta:Xg.all (Ou 7)=true:=by decide +kernel
lemma Z9:J eh (F 4093) 7:=a9 (B (B (E (B i6)))) (G dC (G Z8 (G dD (G j0 Z)))) Ta
lemma dE:J 45108341376 (F 3967) 7:=O (E (E (B (B (B e8))))) Z9
lemma dF:J 14380470 (F 3967) 8:=O (B (B (E (B (B e8))))) E7
abbrev Kn:=V af al R6 (F 3967)
abbrev Ov (k:ℕ) (s:I):=!U af al ax ac bd k true s.ls s.pz s.ws
abbrev Xh:List I:=X ac bd 0x8a28e38e0 11 [au,ao,ai,ah] af Kn
lemma Tb:Xh.all (Ov 11)=true:=by decide +kernel
lemma dG:a1 af (F 3967) 11 [au,ao,ai,ah]:=d2 (E (B (E (B i6)))) (G dA (G dB (G dE (G (a6 3967 E4) (G dF (G E7 Z)))))) Tb
lemma dH:J de (F 4093) 6:=O (E (B (E (B (B e8))))) r9
lemma dI:J 24966 (F 4093) 4:=O (B (E (E (B (B e8))))) h7
abbrev Ko:=V 3728270 557700 R7 (F 4093)
abbrev Ow (k:ℕ) (s:I):=!U 3728270 557700 3170570 an 0x20820 k true s.ls s.pz s.ws
abbrev Xi:List I:=X an 0x20820 0x218a2 7 [] 3728270 Ko
lemma Tc:Xi.all (Ow 7)=true:=by decide +kernel
lemma dJ:J 3728270 (F 4093) 7:=a9 (B (E (E (B i6)))) (G Y3 (G dI (G (a6 4093 g6) Z))) Tc
lemma dK:J 10119590 (F 4093) 7:=O (E (E (E (B (B e8))))) dJ
lemma dL:J 38664145152 (F 4093) 4:=O (B (B (B (E (B e8))))) h7
lemma dM:J en (F 4093) 4:=O (E (B (B (E (B e8))))) Z7
lemma dN:J 6442451334 (F 4093) 4:=O (B (E (B (E (B e8))))) m0
lemma dO:J 9439524 (F 4093) 4:=O (E (E (B (E (B e8))))) h7
lemma dP:a2 10119552 4:=a8 (O (B (B (E (E (B e8))))) (a4 j5))
abbrev Kp:=V ay ds R8 (F 4093)
abbrev Ox (k:ℕ) (s:I):=!U ay ds fs bu cr k true s.ls s.pz s.ws
abbrev Xj:List I:=X bu cr 0x924924924862 9 [] ay Kp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Td:Xj.all (Ox 9)=true:=by decide +kernel
lemma A7:J ay (F 4093) 9:=a9 (E (E (E (B i6)))) (G dH (G dK (G Z8 (G dL (G dM (G dN (G dO (G (a6 4093 dP) Z)))))))) Td
lemma E9:J ay (F 4063) 9:=O (E (B (E (E (B e8))))) A7
abbrev Kq:=V af al R9 (F 4063)
abbrev Oy (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Xk:List I:=X ac 32 33 11 [bc,au,ao,ai,ah] af Kq
lemma Te:Xk.all (Oy 11)=true:=by decide +kernel
lemma dQ:a1 af (F 4063) 11 [bc,au,ao,ai,ah]:=d2 (B (B (B (E i6)))) (G E9 Z) Te
lemma dR:J cx (F 4087) 8:=O (B (E (E (E (B e8))))) G5
lemma Aa:a2 el 5:=a8 (O (E (E (E (E (B e8))))) (a4 o1))
lemma dS:a2 ce 6:=a8 (O (B (B (B (B (E e8))))) (a4 h5))
lemma Ab:a2 ek 6:=a8 (O (E (B (B (B (E e8))))) (a4 h5))
lemma Ac:a2 11182080 3:=a8 (O (B (E (B (B (E e8))))) (a4 m1))
lemma dT:a2 40812150822 4:=a8 (O (E (E (B (B (E e8))))) (a4 j5))
abbrev Kr:=V bx cp S0 T
abbrev Oz (k:ℕ) (s:I):=!U bx cp 34371297322 ak bk k true s.ls s.pz s.ws
abbrev Xl:List I:=X ak bk 0x239248618a28a2 8 [] bx Kr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tf:Xl.all (Oz 8)=true:=by decide +kernel
lemma Ad:a2 bx 8:=g0 (E (B (B (E i6)))) (G G7 (G Aa (G t0 (G E3 (G dS (G Ab (G Ac (G Cw (G dT Z))))))))) Tf
abbrev Ks:=V dx gc S1 T
abbrev Pa (k:ℕ) (s:I):=!U dx gc 34359738658 cb 32 k true s.ls s.pz s.ws
abbrev Xm:List I:=X cb 32 32 6 [] dx Ks
lemma Tg:Xm.all (Pa 6)=true:=by decide +kernel
lemma F0:a2 dx 6:=g0 (B (E (B (E i6)))) (G Y7 Z) Tg
lemma dU:a2 49392315264 6:=a8 (O (B (B (E (B (E e8))))) (a4 F0))
lemma dV:a2 15032443790 6:=a8 (O (E (B (E (B (E e8))))) (a4 x5))
abbrev Kt:=V dv fz S2 T
abbrev Pb (k:ℕ) (s:I):=!U dv fz 34359763242 ak bv k true s.ls s.pz s.ws
abbrev Xn:List I:=X ak bv 0x248618a28a0 8 [] dv Kt
lemma Th:Xn.all (Pb 8)=true:=by decide +kernel
lemma F1:a2 dv 8:=g0 (E (E (B (E i6)))) (G E4 (G G7 (G Cu (G g6 (G dU (G dV (G Dk Z))))))) Th
abbrev Ku:=V fm 15033076356 S3 T
abbrev Pc (k:ℕ) (s:I):=!U fm 15033076356 34371297578 ap 2080 k true s.ls s.pz s.ws
abbrev Xo:List I:=X ap 2080 2080 9 [] fm Ku
lemma Ti:Xo.all (Pc 9)=true:=by decide +kernel
lemma dW:a2 fm 9:=g0 (B (B (E (E i6)))) (G Ad (G F1 Z)) Ti
lemma dX:J dr (F 4087) 4:=O (B (E (E (B (E e8))))) m0
lemma dY:J 2663040 (F 4087) 4:=O (E (E (E (B (E e8))))) m0
lemma dZ:J 1597446 (F 4087) 4:=O (B (B (B (E (E e8))))) h7
abbrev Kv:=V af al S4 (F 4087)
abbrev Pd (k:ℕ) (s:I):=!U af al ax ac bk k true s.ls s.pz s.ws
abbrev D6:List I:=X ac bk 0x249259a69a18a2 11 [ag,bc,au,ao,ai,ah] af Kv
abbrev A3:=D6.flatMap (fun s=>l9 af ac bk 10 (true,s))
abbrev z5 (q:Bool×I):=!U af al ax ac bk 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:(A3.take 14).all (z5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hn:(A3.drop 14).all (z5)=true:=by decide +kernel
lemma Im:A3.all (z5)=true:=n3 A3 z5 14 Hm Hn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tj:D6.all (Pd 11)=true:=q4 af al ax ac bk 8 D6 (by decide +kernel) Im
lemma eA:a1 af (F 4087) 11 [ag,bc,au,ao,ai,ah]:=d2 (E (B (E (E i6)))) (G dR (G Cp (G (a6 4087 dW) (G dX (G dY (G dZ (G (a6 4087 t0) (G (a6 4087 E5) (G (a6 4087 Da) Z))))))))) Tj
lemma eB:J 3194892 (F 4094) 4:=O (E (B (B (E (E e8))))) h7
lemma eC:J 3146508 (F 4094) 4:=O (B (E (B (E (E e8))))) h7
lemma eD:J 1597446 (F 4094) 4:=O (E (E (B (E (E e8))))) h7
abbrev Kw:=V 3728270 557700 S5 (F 4094)
abbrev Pe (k:ℕ) (s:I):=!U 3728270 557700 3170570 an bd k true s.ls s.pz s.ws
abbrev Xp:List I:=X an bd 0x8e38e3861 8 [] 3728270 Kw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:Xp.all (Pe 8)=true:=by decide +kernel
lemma F2:J 3728270 (F 4094) 8:=a9 (B (E (E (E i6)))) (G X8 (G s0 (G eB (G eC (G eD (G h7 Z)))))) Tk
lemma F3:J 10119590 (F 4094) 8:=O (B (B (E (E (E e8))))) F2
abbrev Kx:=V ay ds S6 (F 4094)
abbrev Pf (k:ℕ) (s:I):=!U ay ds fs bu 32 k true s.ls s.pz s.ws
abbrev Xq:List I:=X bu 32 32 9 [] ay Kx
lemma Tl:Xq.all (Pf 9)=true:=by decide +kernel
lemma eE:J ay (F 4094) 9:=a9 (E (E (E (E i6)))) (G F3 Z) Tl
lemma F4:J ay (F 4091) 9:=O (E (B (E (E (E e8))))) eE
abbrev Ky:=V af al S7 (F 4091)
abbrev Pg (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Xr:List I:=X ac 32 33 11 [16515072,ag,bc,au,ao,ai,ah] af Ky
lemma Tm:Xr.all (Pg 11)=true:=by decide +kernel
lemma eF:a1 af (F 4091) 11 [16515072,ag,bc,au,ao,ai,ah]:=d2 (B (B (B (B i7)))) (G F4 Z) Tm
abbrev Kz:=V af al S8 (F 4093)
abbrev Ph (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Xs:List I:=X ac 32 33 11 [258048,16515072,ag,bc,au,ao,ai,ah] af Kz
lemma Tn:Xs.all (Ph 11)=true:=by decide +kernel
lemma eG:a1 af (F 4093) 11 [258048,16515072,ag,bc,au,ao,ai,ah]:=d2 (E (B (B (B i7)))) (G A7 Z) Tn
abbrev La:=V af al S9 (F 4094)
abbrev Pi (k:ℕ) (s:I):=!U af al ax ac 32 k true s.ls s.pz s.ws
abbrev Xt:List I:=X ac 32 34 11 [4032,258048,16515072,ag,bc,au,ao,ai,ah] af La
lemma To:Xt.all (Pi 11)=true:=by decide +kernel
lemma eH:a1 af (F 4094) 11 [4032,258048,16515072,ag,bc,au,ao,ai,ah]:=d2 (B (E (B (B i7)))) (G F3 Z) To
lemma eI:J ed (F 3071) 8:=O (B (E (E (E (E e8))))) G5
lemma eJ:J fv (F 3071) 4:=O (E (E (E (E (E e8))))) m0
abbrev Lb:=V br dq T0 (F 3071)
abbrev Pj (k:ℕ) (s:I):=!U br dq fj ap 0x20820 k true s.ls s.pz s.ws
abbrev Xu:List I:=X ap 0x20820 0x23920 9 [] br Lb
lemma Tp:Xu.all (Pj 9)=true:=by decide +kernel
lemma eK:a1 br (F 3071) 9 []:=d2 (E (E (B (B i7)))) (G eI (G eJ (G (a6 3071 v0) Z))) Tp
lemma eL:J 920128896 (F 3967) 7:=O (B (B (B (B (B d9))))) x1
lemma eM:J 36507363456 (F 3967) 4:=O (E (B (B (B (B d9))))) j0
lemma eN:J 40812153216 (F 3967) 5:=O (B (E (B (B (B d9))))) q2
lemma eO:J 23628178816 (F 3967) 6:=O (E (E (B (B (B d9))))) E2
abbrev Lc:=V br dq T1 (F 3967)
abbrev Pk (k:ℕ) (s:I):=!U br dq fj ap bh k true s.ls s.pz s.ws
abbrev Xv:List I:=X ap bh 0x228e3921 9 [ai] br Lc
lemma Tq:Xv.all (Pk 9)=true:=by decide +kernel
lemma eP:a1 br (F 3967) 9 [ai]:=d2 (B (B (E (B i7)))) (G eL (G eM (G (a6 3967 t0) (G eN (G eO Z))))) Tq
lemma eQ:a2 41439881600 6:=a8 (O (B (B (E (B (B d9))))) (a4 F0))
lemma eR:a2 58902405120 7:=a8 (O (E (B (E (B (B d9))))) (a4 x6))
lemma eS:a2 36516274176 3:=a8 (O (B (E (E (B (B d9))))) (a4 m1))
lemma eT:a2 21810382080 3:=a8 (O (E (E (E (B (B d9))))) (a4 m1))
abbrev Ld:=V br dq T2 T
abbrev Pl (k:ℕ) (s:I):=!U br dq fj ap bv k true s.ls s.pz s.ws
abbrev Xw:List I:=X ap bv 0x259618a28e3 9 [bc,ai] br Ld
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tr:Xw.all (Pl 9)=true:=by decide +kernel
lemma eU:a1 br T 9 [bc,ai]:=d2 (E (B (E (B i7)))) (G (a4 v0) (G (a4 t0) (G (a4 Dd) (G (a4 eQ) (G (a4 eR) (G (a4 eS) (G (a4 eT) Z))))))) Tr
lemma eV:a1 br T 9 [ai]:=f2 bc (B (B (B (E (B d9))))) eP (f1 (E (B (B (E (B d9))))) eU)
lemma eW:a1 br T 9 []:=f2 ai (B (E (B (E (B d9))))) eK (f1 (E (E (B (E (B d9))))) eV)
lemma eX:a2 br 9:=a8 (x8 eW)
lemma eY:a2 66588503936 9:=a8 (O (B (B (E (E (B d9))))) (a4 eX))
lemma Ae:a2 3670926 5:=a8 (O (E (B (E (E (B d9))))) (a4 g6))
lemma eZ:a2 477103900 6:=a8 (O (B (E (E (E (B d9))))) (a4 h5))
lemma fA:a2 238551950 6:=a8 (O (E (E (E (E (B d9))))) (a4 x5))
abbrev Le:=V cy 235439744 T3 T
abbrev Pm (k:ℕ) (s:I):=!U cy 235439744 275865856 aj 0 k true s.ls s.pz s.ws
abbrev Xx:List I:=X aj 0 0 7 [] cy Le
lemma Ts:Xx.all (Pm 7)=true:=by decide +kernel
lemma fB:a2 cy 7:=g0 (B (E (E (B i7)))) Z Ts
lemma fC:a2 187478016 4:=a8 (O (B (B (B (B (E d9))))) (a4 j5))
lemma fD:a2 119275527 4:=a8 (O (E (B (B (B (E d9))))) (a4 j5))
abbrev Lf:=V bp cu T4 T
abbrev Pn (k:ℕ) (s:I):=!U bp cu 20213771 ar 0x20820 k true s.ls s.pz s.ws
abbrev Xy:List I:=X ar 0x20820 0x228a2 7 [] bp Lf
lemma Tt:Xy.all (Pn 7)=true:=by decide +kernel
lemma fE:a2 bp 7:=g0 (E (E (E (B i7)))) (G Db (G fC (G fD Z))) Tt
lemma fF:a2 dz 7:=a8 (O (B (E (B (B (E d9))))) (a4 fE))
lemma fG:a2 443129856 4:=a8 (O (E (E (B (B (E d9))))) (a4 j5))
abbrev Lg:=V bf cg T5 T
abbrev Po (k:ℕ) (s:I):=!U bf cg dh ae cw k true s.ls s.pz s.ws
abbrev Xz:List I:=X ae cw 0x248618a28a28e38e3 9 [] bf Lg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:Xz.all (Po 9)=true:=by decide +kernel
lemma fH:a2 bf 9:=g0 (B (B (B (E i7)))) (G x7 (G Ae (G x4 (G g6 (G eZ (G h5 (G fA (G x5 (G fB (G fF (G fG Z))))))))))) Tu
lemma fI:a2 aw 9:=a8 (O (B (B (E (B (E d9))))) (a4 fH))
abbrev Lh:=V af al T6 T
abbrev Pp (k:ℕ) (s:I):=!U af al ax ac be k true s.ls s.pz s.ws
abbrev D7:List I:=X ac be 0x249659659658618a28a2 11 [63,4032,258048,16515072,ag,bc,au,ao,ai,ah] af Lh
abbrev q1:=D7.flatMap (fun s=>l9 af ac be 10 (true,s))
abbrev p9 (q:Bool×I):=!U af al ax ac be 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:(q1.take 9).all (p9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:((q1.drop 9).take 5).all (p9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:((q1.drop 14).take 8).all (p9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:(q1.drop 22).all (p9)=true:=by decide +kernel
lemma In:q1.all (p9)=true:=n3 q1 p9 9 Ho (m9 q1 p9 9 5 Hp (m9 q1 p9 14 8 Hq Hr))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tv:D7.all (Pp 11)=true:=q4 af al ax ac be 8 D7 (by decide +kernel) In
lemma fJ:a1 af T 11 [63,4032,258048,16515072,ag,bc,au,ao,ai,ah]:=d2 (E (B (B (E i7)))) (G (a4 Cz) (G (a4 Y8) (G (a4 Ad) (G (a4 F1) (G (a4 eY) (G (a4 fI) (G (a4 v0) (G (a4 Aa) (G (a4 t0) (G (a4 B2) (G (a4 Ae) (G (a4 g6) (G (a4 E5) Z))))))))))))) Tv
lemma fK:a1 af T 11 [4032,258048,16515072,ag,bc,au,ao,ai,ah]:=f2 63 (E (B (E (B (E d9))))) eH (f1 (B (E (E (B (E d9))))) fJ)
lemma fL:a1 af T 11 [258048,16515072,ag,bc,au,ao,ai,ah]:=f2 4032 (E (E (E (B (E d9))))) eG (f1 (B (B (B (E (E d9))))) fK)
lemma fM:a1 af T 11 [16515072,ag,bc,au,ao,ai,ah]:=f2 258048 (E (B (B (E (E d9))))) eF (f1 (B (E (B (E (E d9))))) fL)
lemma fN:a1 af T 11 [ag,bc,au,ao,ai,ah]:=f2 16515072 (E (E (B (E (E d9))))) eA (f1 (B (B (E (E (E d9))))) fM)
lemma fO:a1 af T 11 [bc,au,ao,ai,ah]:=f2 ag (E (B (E (E (E d9))))) dQ (f1 (B (E (E (E (E d9))))) fN)
lemma fP:a1 af T 11 [au,ao,ai,ah]:=f2 bc (B (B (B (E (B d9))))) dG (f1 (E (E (E (E (E d9))))) fO)
lemma fQ:a1 af T 11 [ao,ai,ah]:=f2 au (B (B (B (B (B e9))))) cO (f1 (E (B (B (B (B e9))))) fP)
lemma fR:a1 af T 11 [ai,ah]:=f2 ao (B (E (B (B (B e9))))) cN (f1 (E (E (B (B (B e9))))) fQ)
lemma fS:a1 af T 11 [ah]:=f2 ai (B (E (B (E (B d9))))) bB (f1 (B (B (E (B (B e9))))) fR)
lemma fT:a1 af T 11 []:=f2 ah (E (B (E (B (B e9))))) rJ (f1 (B (E (E (B (B e9))))) fS)
lemma u6:a2 af 11:=a8 (x8 fT)
lemma fU:a1 a3 (F 4095) 13 (F 4095):=b9 b8 c4 (E (E (E (B (B e9))))) (a6 4095 u6)
lemma fV:a1 a3 (F 4094) 13 (F 4094):=b9 b8 c4 (B (B (B (E (B e9))))) F2
lemma fW:a1 a3 (F 4093) 13 (F 4093):=b9 b8 c4 (E (B (B (E (B e9))))) A7
lemma fX:a1 a3 (F 4091) 13 (F 4091):=b9 b8 c4 (B (E (B (E (B e9))))) F4
lemma fY:a1 a3 (F 4087) 13 (F 4087):=b9 b8 c4 (E (E (B (E (B e9))))) (a6 4087 u6)
lemma fZ:J 511303680 (F 3055) 7:=O (B (B (E (E (B e9))))) u9
lemma gA:J 511180830 (F 3055) 7:=O (E (B (E (E (B e9))))) u9
lemma gB:J 443129856 (F 3055) 5:=O (B (E (E (E (B e9))))) n9
abbrev Li:=V dz cu T7 (F 3055)
abbrev Pq (k:ℕ) (s:I):=!U dz cu 275865626 ar bd k true s.ls s.pz s.ws
abbrev Ya:List I:=X ar bd 0x8e38e1861 9 [] dz Li
lemma Tw:Ya.all (Pq 9)=true:=by decide +kernel
lemma Af:J dz (F 3055) 9:=a9 (B (E (B (E i7)))) (G fZ (G gA (G u9 (G Cj (G gB (G n9 Z)))))) Tw
abbrev Lj:=V bf cg T8 (F 3055)
abbrev Pr (k:ℕ) (s:I):=!U bf cg dh ae 32 k true s.ls s.pz s.ws
abbrev Yb:List I:=X ae 32 32 10 [] bf Lj
lemma Tx:Yb.all (Pr 10)=true:=by decide +kernel
lemma gC:a1 bf (F 3055) 10 []:=d2 (E (E (B (E i7)))) (G Af Z) Tx
lemma Ag:J cf (F 3567) 8:=O (E (E (E (E (B e9))))) x0
abbrev Lk:=V bf cg T9 (F 3567)
abbrev Ps (k:ℕ) (s:I):=!U bf cg dh ae 32 k true s.ls s.pz s.ws
abbrev Yc:List I:=X ae 32 33 10 [ai] bf Lk
lemma Ty:Yc.all (Ps 10)=true:=by decide +kernel
lemma gD:a1 bf (F 3567) 10 [ai]:=d2 (B (B (E (E i7)))) (G Ag Z) Ty
lemma Ah:J cf (F 3823) 8:=O (B (B (B (B (E e9))))) x0
abbrev Ll:=V bf cg U0 (F 3823)
abbrev Pt (k:ℕ) (s:I):=!U bf cg dh ae 32 k true s.ls s.pz s.ws
abbrev Yd:List I:=X ae 32 33 10 [ao,ai] bf Ll
lemma Tz:Yd.all (Pt 10)=true:=by decide +kernel
lemma gE:a1 bf (F 3823) 10 [ao,ai]:=d2 (E (B (E (E i7)))) (G Ah Z) Tz
lemma Ai:J cf (F 3951) 8:=O (E (B (B (B (E e9))))) x0
abbrev Lm:=V bf cg U1 (F 3951)
abbrev Pu (k:ℕ) (s:I):=!U bf cg dh ae 32 k true s.ls s.pz s.ws
abbrev Ye:List I:=X ae 32 33 10 [au,ao,ai] bf Lm
lemma Ua:Ye.all (Pu 10)=true:=by decide +kernel
lemma gF:a1 bf (F 3951) 10 [au,ao,ai]:=d2 (B (E (E (E i7)))) (G Ai Z) Ua
lemma gG:J ec (F 4079) 7:=O (B (E (B (B (E e9))))) x1
lemma gH:J 238608384 (F 4079) 5:=O (E (E (B (B (E e9))))) q2
lemma gI:J 238551054 (F 4079) 5:=O (B (B (E (B (E e9))))) q2
lemma Aj:J 234938382 (F 4079) 5:=O (E (B (E (B (E e9))))) q2
abbrev Ln:=V cf cu U2 (F 4079)
abbrev Pv (k:ℕ) (s:I):=!U cf cu 3170314 bg 0x20820 k true s.ls s.pz s.ws
abbrev Yf:List I:=X bg 0x20820 0x21861 7 [] cf Ln
lemma Ub:Yf.all (Pv 7)=true:=by decide +kernel
lemma gJ:J cf (F 4079) 7:=a9 (E (E (E (E i7)))) (G gH (G gI (G Aj Z))) Ub
abbrev Lo:=V 11184768 690816 U3 T
abbrev Pw (k:ℕ) (s:I):=!U 11184768 690816 10493952 0x3ffff 32 k true s.ls s.pz s.ws
abbrev Yg:List I:=X 0x3ffff 32 32 4 [] 11184768 Lo
lemma Uc:Yg.all (Pw 4)=true:=by decide +kernel
lemma Ak:a2 11184768 4:=g0 (B (B (B (B i8)))) (G Ac Z) Uc
lemma gK:a2 234881934 4:=a8 (O (B (E (E (B (E e9))))) (a4 Ak))
abbrev Lp:=V ci cv U4 (F 4079)
abbrev Px (k:ℕ) (s:I):=!U ci cv 24842 an 2080 k true s.ls s.pz s.ws
abbrev Yh:List I:=X an 2080 2209 7 [] ci Lp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:Yh.all (Px 7)=true:=by decide +kernel
lemma Al:J ci (F 4079) 7:=a9 (E (B (B (B i8)))) (G Aj (G (a6 4079 gK) Z)) Ud
lemma gL:J 238551950 (F 4079) 7:=O (E (E (E (B (E e9))))) Al
lemma gM:J 469763840 (F 4079) 4:=O (B (B (B (E (E e9))))) j0
abbrev Lq:=V bf cg U5 (F 4079)
abbrev Py (k:ℕ) (s:I):=!U bf cg dh ae bd k true s.ls s.pz s.ws
abbrev Yi:List I:=X ae bd 0x9258a28a2 10 [bc,au,ao,ai] bf Lq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ue:Yi.all (Py 10)=true:=by decide +kernel
lemma gN:a1 bf (F 4079) 10 [bc,au,ao,ai]:=d2 (B (E (B (B i8)))) (G gG (G gJ (G gL (G Al (G gM (G (a6 4079 o1) Z)))))) Ue
lemma gO:a1 bf (F 4079) 10 [au,ao,ai]:=f2 bc (E (B (B (E (E e9))))) gF (f1 (B (E (B (E (E e9))))) gN)
lemma gP:a1 bf (F 4079) 10 [ao,ai]:=f2 au (E (E (B (E (E e9))))) gE (f1 (B (B (E (E (E e9))))) gO)
lemma gQ:a1 bf (F 4079) 10 [ai]:=f2 ao (E (B (E (E (E e9))))) gD (f1 (B (E (E (E (E e9))))) gP)
lemma gR:a1 bf (F 4079) 10 []:=f2 ai (E (E (E (E (E e9))))) gC (f1 (E (E (B (E (B d9))))) gQ)
lemma gS:J bf (F 4079) 10:=x8 gR
lemma Am:J 920350134 (F 4079) 10:=O (B (B (B (B (B e1))))) gS
abbrev Lr:=V ff 7080643716 U6 (F 4079)
abbrev Pz (k:ℕ) (s:I):=!U ff 7080643716 51821764914 cs 32 k true s.ls s.pz s.ws
abbrev Yj:List I:=X cs 32 32 11 [] ff Lr
lemma Uf:Yj.all (Pz 11)=true:=by decide +kernel
lemma gT:J ff (F 4079) 11:=a9 (E (E (B (B i8)))) (G Am Z) Uf
lemma gU:a1 a3 (F 4079) 13 (F 4079):=b9 b8 c4 (E (B (B (B (B e1))))) gT
lemma gV:a1 a3 (F 4063) 13 (F 4063):=b9 b8 c4 (B (E (B (B (B e1))))) E9
lemma gW:J dd (F 4063) 7:=O (E (E (B (B (B e1))))) v2
lemma gX:J dl (F 3999) 7:=O (B (B (E (B (B e1))))) u8
lemma gY:J 7516193223 (F 3999) 5:=O (E (B (E (B (B e1))))) n9
abbrev Ls:=V 62415 33412 U7 (F 4093)
abbrev Qa (k:ℕ) (s:I):=!U 62415 33412 29003 cb 32 k true s.ls s.pz s.ws
abbrev Yk:List I:=X cb 32 32 6 [] 62415 Ls
lemma Ug:Yk.all (Qa 6)=true:=by decide +kernel
lemma gZ:J 62415 (F 4093) 6:=a9 (B (B (E (B i8)))) (G (a6 4093 g6) Z) Ug
lemma hB:J 41876090919 (F 4063) 6:=O (B (E (E (B (B e1))))) gZ
abbrev Lt:=V em gh U8 (F 3999)
abbrev Qb (k:ℕ) (s:I):=!U em gh 35433509219 ar 0x820820 k true s.ls s.pz s.ws
abbrev Yl:List I:=X ar 0x820820 0x8a3861 9 [] em Lt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uh:Yl.all (Qb 9)=true:=by decide +kernel
lemma An:J em (F 3999) 9:=a9 (E (B (E (B i8)))) (G (b3 (E (E (E (B (B e1))))) gW) (G gX (G gY (G (b3 (E (E (E (B (B e1))))) hB) Z)))) Uh
abbrev Lu:=V fe gg U9 (F 3999)
abbrev Qc (k:ℕ) (s:I):=!U fe gg 52613443955 bl 32 k true s.ls s.pz s.ws
abbrev Ym:List I:=X bl 32 32 10 [] fe Lu
lemma Ui:Ym.all (Qc 10)=true:=by decide +kernel
lemma hC:J fe (F 3999) 10:=a9 (B (E (E (B i8)))) (G An Z) Ui
abbrev Lv:=V aq bi V0 (F 3999)
abbrev Qd (k:ℕ) (s:I):=!U aq bi bw ad 32 k true s.ls s.pz s.ws
abbrev Yn:List I:=X ad 32 33 12 [] aq Lv
lemma Uj:Yn.all (Qd 12)=true:=by decide +kernel
lemma hE:a1 aq (F 3999) 12 []:=d2 (E (E (E (B i8)))) (G hC Z) Uj
lemma hG:J dc (F 4015) 7:=O (B (B (B (E (B e1))))) u8
lemma hH:J 486541149 (F 4015) 7:=O (E (B (B (E (B e1))))) u8
lemma hI:J 47256177408 (F 3575) 5:=O (B (E (B (E (B e1))))) n9
lemma hJ:J 477103872 (F 3575) 5:=O (E (E (B (E (B e1))))) n9
abbrev Lw:=V fc 8590102016 V1 (F 3575)
abbrev Qe (k:ℕ) (s:I):=!U fc 8590102016 51554353152 bg 0 k true s.ls s.pz s.ws
abbrev Yo:List I:=X bg 0 0 5 [] fc Lw
lemma Uk:Yo.all (Qe 5)=true:=by decide +kernel
lemma hO:J fc (F 3575) 5:=a9 (B (B (B (E i8)))) Z Uk
lemma hQ:J 61083749888 (F 3575) 5:=O (B (B (E (E (B e1))))) hO
abbrev Lx:=V ey 13623102976 V2 (F 3575)
abbrev Qf (k:ℕ) (s:I):=!U ey 13623102976 51823771904 aj 0x20820 k true s.ls s.pz s.ws
abbrev Yp:List I:=X aj 0x20820 0x228a2 8 [] ey Lx
lemma Ul:Yp.all (Qf 8)=true:=by decide +kernel
lemma hU:J ey (F 3575) 8:=a9 (E (B (B (E i8)))) (G hI (G hJ (G hQ Z))) Ul
lemma hV:J fo (F 4015) 8:=O (E (B (E (E (B e1))))) hU
lemma hW:J fr (F 4015) 5:=O (B (E (E (E (B e1))))) n9
lemma hX:J 218104653 (F 4015) 5:=O (E (E (E (E (B e1))))) n9
abbrev Ly:=V ee 13623266820 V3 (F 4015)
abbrev Qg (k:ℕ) (s:I):=!U ee 13623266820 52898648441 ac bh k true s.ls s.pz s.ws
abbrev Yq:List I:=X ac bh 0x259628e3 11 [] ee Ly
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:Yq.all (Qg 11)=true:=by decide +kernel
lemma Ao:J ee (F 4015) 11:=a9 (B (E (B (E i8)))) (G hG (G hH (G hV (G hW (G hX Z))))) Um
abbrev Lz:=V aq bi V4 (F 4015)
abbrev Qh (k:ℕ) (s:I):=!U aq bi bw ad 32 k true s.ls s.pz s.ws
abbrev Yr:List I:=X ad 32 32 12 [ag] aq Lz
lemma Un:Yr.all (Qh 12)=true:=by decide +kernel
lemma hY:a1 aq (F 4015) 12 [ag]:=d2 (E (E (B (E i8)))) (G Ao Z) Un
abbrev Ma:=V bq cv V5 (F 4094)
abbrev Qi (k:ℕ) (s:I):=!U bq cv 16806219 ak 32 k true s.ls s.pz s.ws
abbrev Ys:List I:=X ak 32 33 8 [] bq Ma
lemma Uo:Ys.all (Qi 8)=true:=by decide +kernel
lemma A8:J bq (F 4094) 8:=a9 (B (B (E (E i8)))) (G s0 Z) Uo
lemma hZ:J 58888249398 (F 4091) 8:=O (B (B (B (B (E e1))))) A8
abbrev Mb:=V 385971648 ev V6 (F 4093)
abbrev Qj (k:ℕ) (s:I):=!U 385971648 ev 285307200 cb 32 k true s.ls s.pz s.ws
abbrev Yt:List I:=X cb 32 32 6 [] 385971648 Mb
lemma Up:Yt.all (Qj 6)=true:=by decide +kernel
lemma iA:J 385971648 (F 4093) 6:=a9 (E (B (E (E i8)))) (G Y1 Z) Up
lemma iB:J 62277263418 (F 4091) 6:=O (E (B (B (B (E e1))))) iA
abbrev Mc:=V ex fx V7 (F 3067)
abbrev Qk (k:ℕ) (s:I):=!U ex fx 51808133178 ap 0x820820 k true s.ls s.pz s.ws
abbrev Yu:List I:=X ap 0x820820 0x8e3862 10 [] ex Mc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:Yu.all (Qk 10)=true:=by decide +kernel
lemma iC:J ex (F 3067) 10:=a9 (B (E (E (E i8)))) (G (b3 (B (E (E (B (B c6))))) Df) (G (b3 (B (E (E (B (B c6))))) hZ) (G (b3 (B (E (E (B (B c6))))) iB) (G (b3 (B (E (B (B (E e1))))) Cq) Z)))) Uq
lemma Ap:J cn (F 4027) 10:=O (E (E (B (B (E e1))))) iC
abbrev Md:=V aq bi V8 (F 4027)
abbrev Ql (k:ℕ) (s:I):=!U aq bi bw ad 32 k true s.ls s.pz s.ws
abbrev Yv:List I:=X ad 32 33 12 [bt,ag] aq Md
lemma Ur:Yv.all (Ql 12)=true:=by decide +kernel
lemma iD:a1 aq (F 4027) 12 [bt,ag]:=d2 (E (E (E (E i8)))) (G Ap Z) Ur
lemma iE:J fh (F 4029) 7:=O (B (B (E (B (E e1))))) u9
lemma iF:J dd (F 4029) 7:=O (E (B (E (B (E e1))))) u8
lemma iG:J dc (F 4093) 7:=O (B (E (E (B (E e1))))) v2
abbrev Me:=V fd gb V9 (F 4093)
abbrev Qm (k:ℕ) (s:I):=!U fd gb 52898562368 bu 2080 k true s.ls s.pz s.ws
abbrev Yw:List I:=X bu 2080 2080 8 [] fd Me
lemma Us:Yw.all (Qm 8)=true:=by decide +kernel
lemma iH:J fd (F 4093) 8:=a9 (B (B (B (B i9)))) (G Z9 (G iG Z)) Us
lemma iI:J 66521665344 (F 4093) 8:=O (E (E (E (B (E e1))))) iH
abbrev Mf:=V aq bi W0 (F 4029)
abbrev Qn (k:ℕ) (s:I):=!U aq bi bw ad 0x820820 k true s.ls s.pz s.ws
abbrev Yx:List I:=X ad 0x820820 0x8e4924 12 [258048,bt,ag] aq Mf
lemma Ut:Yx.all (Qn 12)=true:=by decide +kernel
lemma iJ:a1 aq (F 4029) 12 [258048,bt,ag]:=d2 (E (B (B (B i9)))) (G iE (G iF (G (b3 (B (B (B (E (E e1))))) v2) (G (b3 (B (B (B (E (E e1))))) iI) Z)))) Ut
lemma iK:J fw (F 4094) 8:=O (E (B (B (E (E e1))))) A8
lemma iL:J 654473703 (F 4094) 8:=O (B (E (B (E (E e1))))) A8
lemma Aq:a2 dc 6:=a8 (O (E (E (B (E (E e1))))) (a4 h5))
lemma A9:a2 dl 6:=a8 (O (B (B (E (E (E e1))))) (a4 h5))
lemma iM:a2 24696063447 6:=a8 (O (E (B (E (E (E e1))))) (a4 h5))
lemma iN:a2 889195893 6:=a8 (O (B (E (E (E (E e1))))) (a4 h5))
lemma F5:a2 cl 6:=a8 (O (E (E (E (E (E e1))))) (a4 h5))
lemma iO:a2 fr 4:=a8 (O (B (B (B (B (B d5))))) (a4 j5))
lemma Ar:a2 117440967 4:=a8 (O (E (B (B (B (B d5))))) (a4 j5))
abbrev Mg:=V dw gc W1 T
abbrev Qo (k:ℕ) (s:I):=!U dw gc 35450257763 aj 0x820820 k true s.ls s.pz s.ws
abbrev Yy:List I:=X aj 0x820820 0x8a2820 7 [] dw Mg
lemma Uu:Yy.all (Qo 7)=true:=by decide +kernel
lemma F6:a2 dw 7:=g0 (B (E (B (B i9)))) (G A9 (G F0 (G iO (G Ar Z)))) Uu
abbrev Mh:=V dk f5 W2 (F 4094)
abbrev Qp (k:ℕ) (s:I):=!U dk f5 34359746602 an 0 k true s.ls s.pz s.ws
abbrev Yz:List I:=X an 0 0 5 [] dk Mh
lemma Uv:Yz.all (Qp 5)=true:=by decide +kernel
lemma B0:J dk (F 4094) 5:=a9 (E (E (B (B i9)))) Z Uv
lemma iP:J 42530245056 (F 4031) 5:=O (B (E (B (B (B d5))))) B0
abbrev Mi:=V 11451072 690816 W3 T
abbrev Qq (k:ℕ) (s:I):=!U 11451072 690816 10760256 bg 2080 k true s.ls s.pz s.ws
abbrev Za:List I:=X bg 2080 2080 5 [] 11451072 Mi
lemma Uw:Za.all (Qq 5)=true:=by decide +kernel
lemma As:a2 11451072 5:=g0 (B (B (E (B i9)))) (G Ak (G j5 Z)) Uw
lemma iQ:a2 654313959 5:=a8 (O (E (E (B (B (B d5))))) (a4 As))
lemma At:a2 318846144 3:=a8 (O (B (B (E (B (B d5))))) (a4 j4))
abbrev Mj:=V ea 167806592 W4 (F 4094)
abbrev Qr (k:ℕ) (s:I):=!U ea 167806592 285290587 ar 0x820820 k true s.ls s.pz s.ws
abbrev Zb:List I:=X ar 0x820820 0x8a18a2 6 [] ea Mj
lemma Ux:Zb.all (Qr 6)=true:=by decide +kernel
lemma Au:J ea (F 4094) 6:=a9 (E (B (E (B i9)))) (G (a6 4094 G8) (G (a6 4094 j4) (G (a6 4094 Cr) (G (a6 4094 At) Z)))) Ux
lemma iR:J 55616474355 (F 4031) 6:=O (E (B (E (B (B d5))))) Au
abbrev Mk:=V eg 7079988356 W5 (F 4031)
abbrev Qs (k:ℕ) (s:I):=!U eg 7079988356 52898562419 ae bk k true s.ls s.pz s.ws
abbrev Zc:List I:=X ae bk 0x228e38628a28a2 9 [] eg Mk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:Zc.all (Qs 9)=true:=by decide +kernel
lemma Av:J eg (F 4031) 9:=a9 (B (E (E (B i9)))) (G (a6 4031 Aq) (G (a6 4031 A9) (G (a6 4031 iM) (G (a6 4031 iN) (G (a6 4031 F5) (G (a6 4031 F6) (G iP (G (a6 4031 iQ) (G iR Z))))))))) Uy
lemma Aw:J 66521665405 (F 4031) 9:=O (B (E (E (B (B d5))))) Av
lemma iS:J 16106188815 (F 4031) 6:=O (E (E (E (B (B d5))))) q3
lemma F7:J ew (F 4031) 6:=O (B (B (B (E (B d5))))) q3
lemma iT:a2 fo 7:=a8 (O (E (B (B (E (B d5))))) (a4 F6))
lemma iU:a2 42530402343 7:=a8 (O (B (E (B (E (B d5))))) (a4 x6))
lemma iV:J 49073541120 (F 4031) 5:=O (E (E (B (E (B d5))))) B0
lemma iW:J 46892494848 (F 4031) 5:=O (B (B (E (E (B d5))))) B0
lemma iX:a2 42530402304 5:=a8 (O (E (B (E (E (B d5))))) (a4 As))
lemma Ax:a2 37581109440 4:=a8 (O (B (E (E (E (B d5))))) (a4 j5))
abbrev Ml:=V fq f5 W6 (F 4094)
abbrev Qt (k:ℕ) (s:I):=!U fq f5 35433492587 ak 0x20820 k true s.ls s.pz s.ws
abbrev Zd:List I:=X ak 0x20820 0x22860 6 [] fq Ml
lemma Uz:Zd.all (Qt 6)=true:=by decide +kernel
lemma iY:J fq (F 4094) 6:=a9 (E (E (E (B i9)))) (G B0 (G (a6 4094 Ax) (G (a6 4094 j4) Z))) Uz
lemma iZ:J 46892494891 (F 4031) 6:=O (E (E (E (E (B d5))))) iY
lemma jA:a2 44711280681 3:=a8 (O (B (B (B (B (E d5))))) (a4 j4))
lemma jB:a2 38168309760 4:=a8 (O (E (B (B (B (E d5))))) (a4 j5))
abbrev Mm:=V cn fx W7 (F 4031)
abbrev Qu (k:ℕ) (s:I):=!U cn fx 35450286123 ap bo k true s.ls s.pz s.ws
abbrev Ze:List I:=X ap bo 0x9258a38e38618a2 9 [] cn Mm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:Ze.all (Qu 9)=true:=by decide +kernel
lemma F8:J cn (F 4031) 9:=a9 (B (B (B (E i9)))) (G iS (G F7 (G (a6 4031 iT) (G (a6 4031 iU) (G iV (G iW (G (a6 4031 iX) (G iZ (G (a6 4031 jA) (G (a6 4031 jB) Z)))))))))) Va
abbrev Mn:=V aq bi W8 (F 4030)
abbrev Qv (k:ℕ) (s:I):=!U aq bi bw ad bh k true s.ls s.pz s.ws
abbrev D8:List I:=X ad bh 0x228a38e3 12 [4032,258048,bt,ag] aq Mn
abbrev A4:=D8.flatMap (fun s=>l9 aq ad bh 11 (true,s))
abbrev z6 (q:Bool×I):=!U aq bi bw ad bh 11 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:(A4.take 9).all (z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:(A4.drop 9).all (z6)=true:=by decide +kernel
lemma Io:A4.all (z6)=true:=n3 A4 z6 9 Hs Ht
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:D8.all (Qv 12)=true:=q4 aq bi bw ad bh 9 D8 (by decide +kernel) Io
lemma jC:a1 aq (F 4030) 12 [4032,258048,bt,ag]:=d2 (E (B (B (E i9)))) (G (b3 (B (E (B (B (E d5))))) iK) (G (b3 (B (E (B (B (E d5))))) iL) (G (b3 (B (E (B (B (E d5))))) A8) (G (b3 (E (E (B (B (E d5))))) Aw) (G (b3 (E (E (B (B (E d5))))) F8) Z))))) Vb
lemma jD:a2 48318566445 6:=a8 (O (B (B (E (B (E d5))))) (a4 h5))
lemma jE:a2 48318385005 6:=a8 (O (E (B (E (B (E d5))))) (a4 h5))
lemma Ay:a2 dd 6:=a8 (O (B (E (E (B (E d5))))) (a4 h5))
lemma jF:a2 fw 7:=a8 (O (E (E (E (B (E d5))))) (a4 x6))
lemma jG:a2 45097328682 4:=a8 (O (B (B (B (E (E d5))))) (a4 j5))
abbrev Mo:=V fl fz W9 T
abbrev Qw (k:ℕ) (s:I):=!U fl fz 35433509227 ae bk k true s.ls s.pz s.ws
abbrev Zf:List I:=X ae bk 0x249218a28a28e0 9 [] fl Mo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:Zf.all (Qw 9)=true:=by decide +kernel
lemma jH:a2 fl 9:=g0 (B (E (B (E i9)))) (G F1 (G g6 (G jD (G jE (G Ay (G A9 (G jF (G Ax (G jG Z))))))))) Vc
lemma jI:a2 486541149 6:=a8 (O (E (B (B (E (E d5))))) (a4 h5))
lemma jJ:J ea (F 4031) 6:=O (B (E (B (E (E d5))))) Au
lemma jK:a2 104025 3:=a8 (O (E (E (B (E (E d5))))) (a4 j4))
abbrev Mp:=V 520222687 es X0 (F 4031)
abbrev z9 (k:ℕ) (s:I):=!U 520222687 es 285307227 az cw k true s.ls s.pz s.ws
abbrev A6:List I:=X az cw 0x259659629238628a2 9 [] 520222687 Mp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:(A6.take 4).all (z9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hv:(A6.drop 4).all (z9 9)=true:=by decide +kernel
lemma Vd:A6.all (z9 9)=true:=n3 A6 (z9 9) 4 Hu Hv
lemma jL:J 520222687 (F 4031) 9:=a9 (E (E (B (E i9)))) (G (a6 4031 jI) (G (a6 4031 F5) (G F7 (G (a6 4031 x6) (G (a6 4031 g6) (G (a6 4031 Ar) (G jJ (G (a6 4031 G6) (G (a6 4031 At) (G (a6 4031 G8) (G (a6 4031 jK) Z))))))))))) Vd
lemma jM:J fh (F 4031) 6:=O (B (B (E (E (E d5))))) q3
abbrev Mq:=V aq bi X1 (F 4031)
abbrev Qx (k:ℕ) (s:I):=!U aq bi bw ad bo k true s.ls s.pz s.ws
abbrev D9:List I:=X ad bo 0x9659659628a28a2 12 [63,4032,258048,bt,ag] aq Mq
abbrev i0:=D9.flatMap (fun s=>l9 aq ad bo 11 (true,s))
abbrev k3 (q:Bool×I):=!U aq bi bw ad bo 11 q.1 q.2.ls q.2.pz q.2.ws
abbrev p5 (q:Bool×I):=!U aq bi bw ad bo 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hw:(i0.take 6).all (k3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hx:((i0.drop 6).take 4).all (k3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hy:((i0.drop 10).take 4).all (k3)=true:=by decide +kernel
abbrev p3:=((i0.drop 14).take 1).flatMap (l9 aq ad bo 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fx:(p3.take 5).all (p5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fy:((p3.drop 5).take 2).all (p5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fz:((p3.drop 7).take 2).all (p5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ga:(p3.drop 9).all (p5)=true:=by decide +kernel
lemma Gl:p3.all (p5)=true:=n3 p3 p5 5 Fx (m9 p3 p5 5 2 Fy (m9 p3 p5 7 2 Fz Ga))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hz:((i0.drop 14).take 1).all (k3)=true:=H6 aq bi bw ad bo 8 ((i0.drop 14).take 1) (by decide +kernel) Gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:((i0.drop 15).take 2).all (k3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ib:((i0.drop 17).take 1).all (k3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ic:(i0.drop 18).all (k3)=true:=by decide +kernel
lemma Ip:i0.all (k3)=true:=n3 i0 k3 6 Hw (m9 i0 k3 6 4 Hx (m9 i0 k3 10 4 Hy (m9 i0 k3 14 1 Hz (m9 i0 k3 15 2 Ia (m9 i0 k3 17 1 Ib Ic)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:D9.all (Qx 12)=true:=q4 aq bi bw ad bo 9 D9 (by decide +kernel) Ip
lemma jN:a1 aq (F 4031) 12 [63,4032,258048,bt,ag]:=d2 (B (B (E (E i9)))) (G Aw (G Av (G F8 (G (a6 4031 jH) (G jL (G (a6 4031 Aq) (G jM (G (a6 4031 Ay) (G (a6 4031 A9) (G F7 Z)))))))))) Ve
lemma jO:a1 aq (F 4031) 12 [4032,258048,bt,ag]:=f2 63 (E (B (E (E (E d5))))) jC (f1 (B (E (E (E (E d5))))) jN)
lemma jP:a1 aq (F 4031) 12 [258048,bt,ag]:=f2 4032 (E (E (E (E (E d5))))) iJ (f1 (B (B (B (B (B e7))))) jO)
lemma jQ:a1 aq (F 4031) 12 [bt,ag]:=f2 258048 (E (B (B (B (B e7))))) iD (f1 (B (E (B (B (B e7))))) jP)
lemma jR:a1 aq (F 4031) 12 [ag]:=f2 bt (E (E (B (B (B e7))))) hY (f1 (B (B (E (B (B e7))))) jQ)
lemma jS:a1 aq (F 4031) 12 []:=f2 ag (E (B (E (B (B e7))))) hE (f1 (E (E (B (B (E e5))))) jR)
lemma F9:J aq (F 4031) 12:=x8 jS
lemma jT:a1 a3 (F 4031) 13 (F 4031):=b9 b8 c4 (B (E (E (B (B e7))))) F9
lemma jU:a1 a3 (F 3967) 13 (F 3967):=b9 b8 c4 (E (E (E (B (B e7))))) E8
lemma jV:a1 a3 (F 3839) 13 (F 3839):=b9 b8 c4 (B (B (B (E (B e7))))) v3
lemma jW:a1 a3 (F 3583) 13 (F 3583):=b9 b8 c4 (E (B (B (E (B e7))))) Z6
lemma jX:a1 a3 (F 3071) 13 (F 3071):=b9 b8 c4 (B (E (B (E (B e7))))) (a6 3071 u6)
lemma jY:a1 a3 (F 2047) 13 (F 2047):=b9 b8 c4 (E (E (B (E (B e7))))) x2
lemma jZ:a1 a3 (F 4030) 13 (F 4030):=b9 b8 c4 (B (B (E (E (B e7))))) (b3 (E (E (B (B (E d5))))) F9)
lemma kA:a1 a3 (F 4029) 13 (F 4029):=b9 b8 c4 (E (B (E (E (B e7))))) (b3 (B (E (E (E (B e7))))) F9)
lemma kB:a1 a3 (F 4027) 13 (F 4027):=b9 b8 c4 (E (E (E (E (B e7))))) Ap
lemma kC:J 16110120975 (F 4087) 8:=O (B (B (B (B (E e7))))) x3
lemma kD:J bp (F 4087) 8:=O (E (B (B (B (E e7))))) x3
lemma kE:J 920346678 (F 4087) 8:=O (B (E (B (B (E e7))))) x3
abbrev Mr:=V fg 7080640516 X2 (F 4087)
abbrev Qy (k:ℕ) (s:I):=!U fg 7080640516 51821764658 az 32 k true s.ls s.pz s.ws
abbrev Zg:List I:=X az 32 32 9 [] fg Mr
lemma Vf:Zg.all (Qy 9)=true:=by decide +kernel
lemma kF:J fg (F 4087) 9:=a9 (E (B (E (E i9)))) (G kE Z) Vf
lemma kG:J 42540625959 (F 4087) 9:=O (E (E (B (B (E e7))))) kF
lemma kH:J 51266908160 (F 4031) 9:=O (B (B (E (B (E e7))))) F8
lemma Az:J 255651840 (F 4031) 6:=O (E (B (E (B (E e7))))) q3
abbrev Ms:=V 385971671 ch X3 (F 4094)
abbrev Qz (k:ℕ) (s:I):=!U 385971671 ch 285307219 di 32 k true s.ls s.pz s.ws
abbrev Zh:List I:=X di 32 32 7 [] 385971671 Ms
lemma Vg:Zh.all (Qz 7)=true:=by decide +kernel
lemma kI:J 385971671 (F 4094) 7:=a9 (B (E (E (E i9)))) (G (a6 4094 F5) Z) Vg
lemma kJ:J 46182346795 (F 4087) 7:=O (B (E (E (B (E e7))))) kI
abbrev Mt:=V gi 738201088 X4 (F 4087)
abbrev Ra (k:ℕ) (s:I):=!U gi 738201088 284164352 bg 0 k true s.ls s.pz s.ws
abbrev Zi:List I:=X bg 0 0 5 [] gi Mt
lemma Vh:Zi.all (Ra 5)=true:=by decide +kernel
lemma kK:J gi (F 4087) 5:=a9 (E (E (E (E i9)))) Z Vh
lemma kL:J 187478720 (F 4031) 5:=O (E (E (E (B (E e7))))) kK
abbrev Mu:=V 255652800 235438720 X5 (F 4031)
abbrev Rb (k:ℕ) (s:I):=!U 255652800 235438720 20214080 ak 0x20820 k true s.ls s.pz s.ws
abbrev Zj:List I:=X ak 0x20820 0x218a0 7 [] 255652800 Mu
lemma Vi:Zj.all (Rb 7)=true:=by decide +kernel
lemma kM:J 255652800 (F 4031) 7:=a9 (B G1) (G Az (G (a6 4031 j5) (G kL Z))) Vi
lemma kN:J 42540466215 (F 4031) 7:=O (B (B (B (E (E e7))))) kM
lemma kO:a2 46182349504 7:=a8 (O (E (B (B (E (E e7))))) (a4 F6))
lemma kP:a2 9320640 4:=a8 (O (B (E (B (E (E e7))))) (a4 j5))
lemma kQ:a2 44023417449 3:=a8 (O (E (E (B (E (E e7))))) (a4 j4))
lemma kR:a2 37580966115 3:=a8 (O (B (B (E (E (E e7))))) (a4 j4))
lemma kS:a2 11811205131 3:=a8 (O (E (B (E (E (E e7))))) (a4 j4))
lemma kT:a2 2884299 3:=a8 (O (B (E (E (E (E e7))))) (a4 j4))
abbrev Mv:=V fp 10738109056 X6 T
abbrev Rc (k:ℕ) (s:I):=!U fp 10738109056 35444240491 az bv k true s.ls s.pz s.ws
abbrev Zk:List I:=X az bv 0x24924923821 8 [] fp Mv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:Zk.all (Rc 8)=true:=by decide +kernel
lemma kU:a2 fp 8:=g0 (B (E G1)) (G Ab (G kO (G kP (G kQ (G kR (G kS (G kT Z))))))) Vj
lemma kV:a2 49085337645 8:=a8 (O (E (E (E (E (E e7))))) (a4 kU))
abbrev Mw:=V dj 15804825604 X7 (F 4023)
abbrev Rd (k:ℕ) (s:I):=!U dj 15804825604 35462082603 ac cr k true s.ls s.pz s.ws
abbrev E0:List I:=X ac cr 0x8a38e48618a2 11 [] dj Mw
abbrev A5:=E0.flatMap (fun s=>l9 dj ac cr 10 (true,s))
abbrev z7 (q:Bool×I):=!U dj 15804825604 35462082603 ac cr 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Id:(A5.take 11).all (z7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ie:(A5.drop 11).all (z7)=true:=by decide +kernel
lemma Iq:A5.all (z7)=true:=n3 A5 z7 11 Id Ie
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vk:E0.all (Rd 11)=true:=q4 dj 15804825604 35462082603 ac cr 8 E0 (by decide +kernel) Iq
lemma kW:J dj (F 4023) 11:=a9 (E (E G1)) (G (b3 (B (B (B (B (B d3))))) kC) (G (b3 (B (B (B (B (B d3))))) kD) (G (b3 (B (B (B (B (B d3))))) kG) (G (b3 (E (B (B (B (B d3))))) kH) (G (b3 (E (B (B (B (B d3))))) Az) (G (b3 (B (B (B (B (B d3))))) kJ) (G (b3 (E (B (B (B (B d3))))) kN) (G (a6 4023 kV) Z)))))))) Vk
lemma kX:a1 a3 (F 4023) 13 (F 4023):=b9 b8 c4 (B (E (B (B (B d3))))) kW
lemma kY:a1 a3 (F 4015) 13 (F 4015):=b9 b8 c4 (E (E (B (B (B d3))))) Ao
lemma kZ:a1 a3 (F 3999) 13 (F 3999):=b9 b8 c4 (B (B (E (B (B d3))))) An
lemma lA:a1 a3 (F 3966) 13 (F 3966):=b9 b8 c4 (E (B (E (B (B d3))))) (b3 (B (E (E (B (B d3))))) F2)
lemma lB:a1 a3 (F 3965) 13 (F 3965):=b9 b8 c4 (E (E (E (B (B d3))))) (b3 (B (B (B (E (B d3))))) A7)
lemma lC:a1 a3 (F 3963) 13 (F 3963):=b9 b8 c4 (E (B (B (E (B d3))))) (b3 (B (E (B (E (B d3))))) F4)
lemma lD:a1 a3 (F 3959) 13 (F 3959):=b9 b8 c4 (E (E (B (E (B d3))))) (b3 (B (B (E (E (B d3))))) E8)
lemma lE:a1 a3 (F 3951) 13 (F 3951):=b9 b8 c4 (E (B (E (E (B d3))))) Ai
lemma lF:a1 a3 (F 3935) 13 (F 3935):=b9 b8 c4 (B (E (E (E (B d3))))) (b3 (E (E (E (E (B d3))))) E9)
lemma lG:a1 a3 (F 3838) 13 (F 3838):=b9 b8 c4 (B (B (B (B (E d3))))) (b3 (E (B (B (B (E d3))))) v3)
lemma lH:a1 a3 (F 3837) 13 (F 3837):=b9 b8 c4 (B (E (B (B (E d3))))) (b3 (E (E (B (B (E d3))))) v3)
lemma lI:a1 a3 (F 3835) 13 (F 3835):=b9 b8 c4 (B (B (E (B (E d3))))) (b3 (E (B (E (B (E d3))))) v3)
lemma lJ:a1 a3 (F 3831) 13 (F 3831):=b9 b8 c4 (B (E (E (B (E d3))))) (b3 (E (E (E (B (E d3))))) v3)
lemma lK:a1 a3 (F 3823) 13 (F 3823):=b9 b8 c4 (B (B (B (E (E d3))))) Ah
lemma lL:a1 a3 (F 3807) 13 (F 3807):=b9 b8 c4 (E (B (B (E (E d3))))) (b3 (B (E (B (E (E d3))))) G3)
lemma lM:a1 a3 (F 3582) 13 (F 3582):=b9 b8 c4 (E (E (B (E (E d3))))) Z4
lemma lN:a1 a3 (F 3581) 13 (F 3581):=b9 b8 c4 (B (B (E (E (E d3))))) Z3
lemma lO:a1 a3 (F 3579) 13 (F 3579):=b9 b8 c4 (E (B (E (E (E d3))))) Z1
lemma lP:a1 a3 (F 3575) 13 (F 3575):=b9 b8 c4 (B (E (E (E (E d3))))) E6
lemma lQ:a1 a3 (F 3567) 13 (F 3567):=b9 b8 c4 (E (E (E (E (E d3))))) Ag
lemma lR:a1 a3 (F 3551) 13 (F 3551):=b9 b8 c4 (B (B (B (B h6)))) x0
lemma lS:a1 a3 (F 3070) 13 (F 3070):=b9 b8 c4 (E (B (B (B h6)))) Y6
lemma lT:a1 a3 (F 3069) 13 (F 3069):=b9 b8 c4 (B (E (B (B h6)))) (a6 3069 u6)
lemma lU:a1 a3 (F 3067) 13 (F 3067):=b9 b8 c4 (E (E (B (B h6)))) X9
lemma lV:a1 a3 (F 3063) 13 (F 3063):=b9 b8 c4 (B (B (E (B h6)))) (a6 3063 u6)
lemma lW:a1 a3 (F 3055) 13 (F 3055):=b9 b8 c4 (E (B (E (B h6)))) Af
lemma lX:a1 a3 (F 3039) 13 (F 3039):=b9 b8 c4 (B (E (E (B h6)))) (a6 3039 u6)
lemma lY:a1 a3 (F 2046) 13 (F 2046):=b9 b8 c4 (B (E (E (E (B h6))))) (b3 (E (E (E (E (B h6))))) F3)
lemma lZ:a1 a3 (F 2045) 13 (F 2045):=b9 b8 c4 (B (B (B (E h6)))) (b3 (E (B (B (E h6)))) x2)
lemma mA:a1 a3 (F 2043) 13 (F 2043):=b9 b8 c4 (B (E (B (E h6)))) (b3 (E (E (B (E h6)))) x2)
lemma mB:a1 a3 (F 2039) 13 (F 2039):=b9 b8 c4 (B (B (E (E h6)))) Z0
lemma mC:a1 a3 (F 2031) 13 (F 2031):=b9 b8 c4 (E (B (E (E h6)))) (b3 (B (E (E (E h6)))) Am)
lemma mD:a1 a3 (F 2015) 13 (F 2015):=b9 b8 c4 (B (E (E (E (E h6))))) (b3 (E (E (E (E (E h6))))) x2)
abbrev Gn:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gq:Y a3 d0 52914647419 bL 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fn:(X bL 0 0 13 [] a3 (V a3 d0 [] T)).all (fun s=>Gn.any (fun m=>s.ws.map H.tt==F m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fq:a2 a3 13:=Fp Gq b8 Fn (G mD (G mC (G mB (G mA (G lZ (G lY (G jY (G lX (G lW (G lV (G lU (G lT (G lS (G jX (G lR (G lQ (G lP (G lO (G lN (G lM (G jW (G lL (G lK (G lJ (G lI (G lH (G lG (G jV (G lF (G lE (G lD (G lC (G lB (G lA (G jU (G kZ (G kY (G kX (G kB (G kA (G jZ (G jT (G gV (G gU (G fY (G fX (G fW (G fV (G fU Z)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,D1 g)
  (hN:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(15804829316:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f6 a3 (G0 a3) (c7 n6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Gs i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c7 n6 i=0
      . exact Or.inl hx0
      . by_cases hx1:c7 n6 i=a3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ft L9 (Nat.le_of_not_lt h))
 have hfin:c7 (w6 C.gates n6) C.output=d0:=by
  rw [← Gr,c7,Gc,List.map_map]
  congr 1;unfold n6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=C3 (nu2:=1) (Gd C.gates hF v7.1 v7.2.1 12 n6 (G0 a3) L9 Hi hinv C.output hfin) hs (by rw [Do];exact hN)
 rw [← v7.2.2] at hb
 exact Fq hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Ik (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (15804829316:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125014__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def D2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,3]⟩,⟨.or,[4,2]⟩,⟨.or,[11,12]⟩,⟨.or,[5,8]⟩,⟨.or,[7,15]⟩,⟨.and,[14,16]⟩,⟨.or,[1,17]⟩,⟨.or,[10,18]⟩,⟨.or,[13,15]⟩,⟨.and,[19,20]⟩,⟨.or,[6,21]⟩,⟨.or,[18,20]⟩,⟨.not,[22]⟩,⟨.and,[24,23]⟩],25⟩
theorem Ih:PEqualNP.MetaComplexity.FanInTwo D2:=by
 intro g hg
 simp only [D2,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125014__k14_aux
open PEqualNP.Outside.V_meta_125014__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125014__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15804829316 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15804829316 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨D2, Ih, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Ik C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
