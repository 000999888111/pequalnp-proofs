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
namespace PEqualNP.Outside.V_meta_124812__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def g8:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>g8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,g8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,g8 k (nu - 1) (insert z av))
def i4:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>i4 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,i4 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,i4 u (un - 1) (insert z av0) av)
def Bl (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def k9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Bl bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e9:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (k9 bop uop false s z s'/\e9 nu zs s') \/
   (0 < nu/\k9 bop uop true s z s'/\e9 (nu - 1) zs s')
variable {bop uop goal}
theorem v9 {k nu1 nu2:ℕ} {av:Finset α} (h:g8 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  g8 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem J0 {k n nu1 nu2:ℕ} {av:Finset α} (h:g8 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):g8 bop uop goal n nu2 av:=by
 have h1:g8 bop uop goal k nu2 av:=v9 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem z3 {k nu:ℕ} {av1 av2:Finset α} (h:g8 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  g8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem Q5 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:i4 bop uop u un av0 av1) (hsub:av2 ⊆ av1):i4 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Ao {u un m mn:ℕ} {av0 av:Finset α}
  (hr:i4 bop uop u un av0 av) (hb:g8 bop uop goal m mn av) :
  g8 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using v9 (z3 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem Ae {u un:ℕ} {av0 av:Finset α} (h:i4 bop uop u un av0 av) :
  i4 bop uop (u+1) un av0 av:=Or.inl h
theorem Ag {u un:ℕ} {av0 av:Finset α} (h:i4 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  i4 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Ah {u un:ℕ} {av0 av:Finset α} (h:i4 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  i4 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Ac {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:i4 bop uop u un av0 s) (hs:k9 bop uop isU s z s') :
  i4 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using Q5 (Ag hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using Q5 (Ah hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Ad {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:e9 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  e9 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem Am {k nu:ℕ} {av:Finset α} (h:g8 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,e9 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,Ad htr (by omega)⟩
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
theorem Z6 {nu:ℕ} {zs:List α} {s:Finset α} (h:e9 bop uop goal nu zs s) :
  g8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,z3 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,z3 hb hsub⟩)
theorem l6 {nu:ℕ} {zs:List α} {s:Finset α} (h:e9 bop uop goal nu zs s) :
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
theorem Pj (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:e9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Pk (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem Q7 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:e9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=l6 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=l6 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def C8 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Bl bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i6:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (C8 bop uop false ls s z s'/\i6 nu z zs s') \/
   (0 < nu/\C8 bop uop true ls s z s'/\i6 (nu - 1) z zs s')
variable {bop uop goal}
theorem l5 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i6 bop uop goal nu ls zs s) :
  e9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Pp {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:i6 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  i6 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l6 (l5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l6 (l5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Qm {isU1 isU2:Bool} {s0 s1 f8:Finset ℕ} {z1 z2:ℕ}
  (h1:k9 bop uop isU1 s0 z1 s1) (h2:k9 bop uop isU2 s1 z2 f8)
  (hnot:¬ C8 bop uop isU2 z1 s1 z2 f8) :
  (∃ s' ⊆ s0,k9 bop uop isU1 s' z1 f8) \/
  (z2 < z1/\∃ sm,k9 bop uop isU2 s0 z2 sm/\k9 bop uop isU1 sm z1 f8):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,p6,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,p6,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ p6:=by
  have hm:z1 ∈ A2 ∪ p6:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=p6.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 p6
 have hr2_eq:p6=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
def z7:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\z7 xs ys)
 | _,_=>False
lemma Po (pfx:List ℕ) {xs ys:List ℕ} (h:z7 xs ys) :
  z7 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Qu:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ z7 ys xs:=by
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
def m0 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (k9 bop uop false s0 z sm/\m0 bop uop un zs sm s) \/
   (0 < un/\k9 bop uop true s0 z sm/\m0 bop uop (un - 1) zs sm s)
lemma Py {u1 u2:ℕ} {p q:List ℕ} {s0 s1 f8:Finset ℕ}
  (h1:m0 bop uop u1 p s0 s1) (h2:m0 bop uop u2 q s1 f8) :
  m0 bop uop (u1+u2) (p++q) s0 f8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Qn {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 f8:Finset ℕ} {z:ℕ}
  (h1:m0 bop uop un p s0 s1) (h2:k9 bop uop isU s1 z f8) :
  m0 bop uop (un+isU.toNat) (p++[z]) s0 f8:=by
 apply Py h1
 cases isU with
 | false=>exact ⟨f8,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨f8,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Pd {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:m0 bop uop u1 p s0 s1) (h2:e9 bop uop goal u2 q s1) :
  e9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Pl {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:m0 bop uop un p s0 s) :
  i4 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 f8:Finset ℕ),
   i4 bop uop u un0 av0 s1->m0 bop uop un1 p s1 f8 ->
   i4 bop uop (u+p.length) (un0+un1) av0 f8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 f8 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 f8 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Ac hr hst
     have res:=ih (u+1) un0 un1 sm f8 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Ac hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm f8 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Pf:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  m0 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\m0 bop uop u_prev L s_cur s_prev/\k9 bop uop isU1 s_prev z1 s:=by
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
lemma Pw {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e9 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e9 bop uop goal nu_tot ys s')->¬ z7 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   m0 bop uop un_pfx pfx s0 s ->
   e9 bop uop goal nu_sfx sfx s ->
   i6 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    k9 bop uop isU2 s z2 s_next ->
    e9 bop uop goal nu_tl sfx s_next ->
    C8 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    i6 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:C8 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Pf prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Qm hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:i4 bop uop prev_rev.reverse.length u_prev av0 s' :=
        Q5 (Pl hs0 hr_prev) hs'sub
       have htr_short:e9 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:g8 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Z6 htr_short
       have hb_all:g8 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        v9 (Ao hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Am hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_tail:e9 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:e9 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨hst_b,by simpa using htr_tl⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_b,by simpa using htr_tl⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨hst_a,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_a,by simpa using h1⟩⟩
       have htr_ys:e9 bop uop goal nu_tot ys s0 :=
        Ad (Pd hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:z7 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Po prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':m0 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Qn hreach hst2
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
theorem Qp {k nu:ℕ} {av0:Finset ℕ} (h:g8 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,i6 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Am h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e9 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e9 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e9 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Qu t (fun xs=>∃ s ⊆ av0,e9 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Pw hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem D3 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem n3 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Sa {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I3 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Bd {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma f9 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma f1 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma p8 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem i8 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b3 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J3 (x l:ℕ):b3 x l=(x/64^l) % 64:=by
 unfold b3
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma l8 (x:ℕ):b3 x 0=x % 64:=by rw [J3];simp
lemma l7 (x l:ℕ):b3 x (l+1)=b3 (x/64) l:=by
 rw [J3,J3,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma u3 (x y l:ℕ):b3 (x&&&y) l=b3 x l&&&b3 y l:=by
 unfold b3
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma D1 (x y l:ℕ):b3 (x|||y) l=b3 x l|||b3 y l:=by
 unfold b3
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Ab:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 x l+b3 y l < 64) ->
  x+y < 64^L/\∀ l < L,b3 (x+y) l=b3 x l+b3 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [l8] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b3 (x/64) l+b3 (y/64) l < 64:=fun l hl=>by
   simpa [l7] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [l8,l8,l8,hmod]
    | succ l=>rw [l7,l7,l7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma j0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 y l ≤ b3 x l) ->
  x - y < 64^L/\∀ l < L,b3 (x - y) l=b3 x l - b3 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [l8] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b3 (y/64) l ≤ b3 (x/64) l:=fun l hl=>by
   simpa [l7] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b3 b l ≤ b3 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [l8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [l7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [l8,l8,l8,hmod]
  | succ l=>rw [l7,l7,l7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f7 L
def h5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*h5 K rest
lemma t8:∀ (L x:ℕ),x < 64^L ->
  (x&&&f7 L=f7 L<->∀ l < L,32 ≤ b3 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f7]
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
  unfold f7
  have hm:(32+64*f7 L) % 64=32:=by omega
  have hd:(32+64*f7 L)/64=f7 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [l8];exact h0
    | succ l=>rw [l7];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [l8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [l7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I5 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  h5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b3 (h5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [h5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold h5
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [l8];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [l7]
     have hdiv:((32+K - p.2)+64*h5 K rest)/64=h5 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma C3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma R7 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma R4 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Qy {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Qf {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Qo {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Qz {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ra {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma w1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Bb (M a b:ℕ):b9 M a b=b9 M b a:=by
 simp [b9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma l9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma m5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma C9 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma u4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ai {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:g7 M' av (a&&&M')) (hb:g7 M' av (b&&&M'))
  (hz:z ∈ b9 M a b) :
  g7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b9 M' a' b'):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [l9] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,l9];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [m5] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,u4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,u4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Aj {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:g7 M' av (a&&&M')) (hz:z ∈ d4 M a) :
  g7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d4 M' a'):=by
 simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [C9 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d3 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma n2 (M' w:ℕ):d3 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d3;simp
theorem Z5 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e9 (b9 M) (d4 M) target nu zs s ->
   (∀ w ∈ s,g7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d3 M' w=true)).card ≤ zs.length /\
    g8 (b9 M') (d4 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d3 M' target=false:=by
   cases h:d3 M' target
   . rfl
   . rcases (n2 M' target).mp h with h0 | h1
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
  intro nu s av htr hinv
  rcases htr with ⟨s',⟨⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
            ⟨hpos,⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,g7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d3 M' w=true)).card ≤
      (rest.filter (fun w=>d3 M' w=true)).card +
      (if d3 M' a=true then 1 else 0)+(if d3 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d3 M' w=true))
      (rest.filter (fun w=>d3 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d3 M' w=true)).card ≤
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
     rw [n2] at hfa hfb ⊢
     simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [l9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [m5]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d3 M' a=true\/d3 M' b=true\/d3 M' z=true
    . have hz_in:g7 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (n2 M' a).mp hfa with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l9,h0];left;simp
           . rw [m5,h0,Nat.zero_or];exact hb_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [m5,h1,Nat.or_comm,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n2 M' b).mp hfb with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l9,h0];left;simp
           . rw [m5,h0,Nat.or_zero];exact ha_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l9,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [m5,h1,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n2 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,g7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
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
      rcases Ai av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,g7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,g7 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,g7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d3 M' z=d3 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,n2,n2,C9 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d3 M' w=true)).card ≤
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
    . have hz_in:g7 M' av (z&&&M'):=by
       rcases (n2 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,g7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,v9 hb' (by omega)⟩
    . rcases Aj hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,g7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,v9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,g7 M' (insert (z&&&M') av) (w&&&M'):=by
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
def t4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*t4 l
theorem R3 (l:List Bool) (i:ℕ):(t4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [t4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [t4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [t4];cases b
   . simp
   . simp;omega
def i5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=t4 (pairs.map fun pq=>w.testBit pq.1)
def i9 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=t4 (pairs.map fun pq=>w.testBit pq.2)
lemma Ar {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma m4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [i5,R3,Ar]
lemma m3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (i9 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [i9,R3,Ar]
lemma Sm (pairs:List (ℕ×ℕ)) (a b:ℕ):i5 pairs (a&&&b)=i5 pairs a&&&i5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m4,m4,m4]
 split_ifs <;> simp
lemma Sz (pairs:List (ℕ×ℕ)) (a b:ℕ):i5 pairs (a|||b)=i5 pairs a|||i5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m4,m4,m4]
 split_ifs <;> simp
lemma Sk (pairs:List (ℕ×ℕ)) (a b:ℕ):i9 pairs (a&&&b)=i9 pairs a&&&i9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m3,m3,m3]
 split_ifs <;> simp
lemma Sv (pairs:List (ℕ×ℕ)) (a b:ℕ):i9 pairs (a|||b)=i9 pairs a|||i9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m3,m3,m3]
 split_ifs <;> simp
lemma Sn {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  i5 pairs (M^^^a)=(2^pairs.length - 1)^^^i5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m4,m4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Sl {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  i9 pairs (M^^^a)=(2^pairs.length - 1)^^^i9 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m3,m3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def n0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma R2 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ n0 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [n0,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure T where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure O where
 ls:ℕ
 pz:ℕ
 ws:List T
 deriving DecidableEq
section FastEval
def e8 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def y8 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem o8 (n:ℕ) (f:ℕ->Bool):e8 n f=f n:=by cases n <;> rfl
theorem Bm {α:Type} (n:ℕ) (f:ℕ->α):y8 n f=f n:=by cases n <;> rfl
def f3 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem l4 (x y:Bool):f3 x y=(x||y):=by cases x <;> rfl
def v3 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def w6 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem So (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):v3 ls a b s=true:=by
 unfold v3;simp only [i8]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Se (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):w6 ls a s=true:=by
 unfold w6;simp only [i8]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d1 (d:Bool) (w:T):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List T):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d1 d w) ih) ws
theorem w4 (d:Bool):a8 d []=0:=rfl
theorem m6 (d:Bool) (w:T) (ws:List T):a8 d (w::ws)=(d1 d w)|||a8 d ws:=rfl
theorem I9 (d:Bool) (l1 l2:List T):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [w4]
 | cons x xs ih=>simp [m6,ih,Nat.or_assoc]
theorem q5 (d:Bool) (ws:List T) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(d1 d w).testBit r):=by
 induction ws with
 | nil=>simp [w4]
 | cons w ws ih=>simp [m6,ih]
def z4 (m60:ℕ) (ws:List T):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun c7 sA=>Nat.beq (Nat.lor c7 sA) m60)
  (fun w tl ih =>
   y8 (Nat.land w.hi w.s1) (fun wA =>
   y8 (a8 true tl) (fun suf =>
   fun c7 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (e8 (Nat.lor c7 w.s0) (fun r1 =>
      e8 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (f3
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) m60))
        (Nat.beq r1 c7))))
     true (Nat.beq (Nat.lor c7 sA) m60))))
  ws
def q7 (m60:ℕ) (ws:List T):Bool :=
 Bool.rec (motive:=fun _=>Bool) (z4 m60 ws 0 0) true (Nat.beq (a8 false ws) m60)
def S2 (z:ℕ) (ws:List T):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Ta (z:ℕ) (ws:List T):S2 z ws=(ws.map T.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (S2 z xs) true (Nat.beq z x.tt)=_
  rw [i8,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def m9 (cell z:ℕ) (ws:List T):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (S2 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem As {cell z:ℕ} {ws:List T} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map T.tt) :
  m9 cell z ws=true:=by
 unfold m9;simp only [i8,Ta]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map T.tt).contains z=false:=by
  cases h:(ws.map T.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def w7 (xs acc:List T) (k:List T->Bool):Bool :=
 List.rec (motive:=fun _=>List T->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem Bk (xs:List T):∀ acc k,w7 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change w7 xs (x::acc) k=_;rw [ih];simp
def u9 (target:ℕ) (ws:List T):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Az (target:ℕ) (ws:List T):u9 target ws=(ws.map T.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [u9];rfl
  | cons _ _=>simp [u9]
def o5 (nb:Bool) (target ngoal:ℕ) (ws:List T):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f3 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (f3 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v2 (nb:Bool) (cell target ngoal:ℕ) (ws:List T):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f3 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e8 (Nat.land a.tt b.tt) fun ab =>
     e8 (Nat.lor a.tt b.tt) fun aob =>
      f3 (Nat.beq a.tt target)
      (f3 (Nat.beq b.tt target)
      (f3 (Nat.beq ab target)
      (f3 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (f3 (Nat.beq ab ngoal)
        (f3 (Nat.beq aob ngoal)
         (e8 (Nat.xor cell a.tt) fun na =>
         e8 (Nat.xor cell b.tt) fun nbw =>
          f3 (Nat.beq (Nat.land na b.tt) target)
          (f3 (Nat.beq (Nat.lor na b.tt) target)
          (f3 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (e8 (Nat.land a.tt b.tt) fun ab =>
      e8 (Nat.lor a.tt b.tt) fun aob =>
       f3 (Nat.beq a.tt target)
       (f3 (Nat.beq b.tt target)
       (f3 (Nat.beq c.tt target)
       (f3 (Nat.beq (Nat.land ab c.tt) target)
       (f3 (Nat.beq (Nat.lor aob c.tt) target)
       (f3 (Nat.beq (Nat.lor ab c.tt) target)
       (f3 (Nat.beq (Nat.land aob c.tt) target)
       (f3 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (f3 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (f3 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def p9 (ws:List T):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem Sy (ws:List T):p9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change p9 _+1=_+1;rw [ih]
def w5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List T->Bool) (ls z:ℕ) (c:List T):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (q7 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a8 false c) m60))
  chkT
def j1 (d:Bool):List T->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=j1 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,f8::_=>Nat.lor (d1 d w2) f8::rest
  | _,[]=>[0]
def Bp (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List T->Bool)
  (a b:T) (sa sb pmCut sufPost:ℕ) (pre mid post:List T) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 e8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 e8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 e8 (Nat.xor zlo zhi) fun zs1 =>
 e8 (Nat.land zlo zs1) fun zs0 =>
 e8 (Nat.lor (Nat.lor pmCut sufPost) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (w7 mid post fun m=>w7 pre m fun r =>
     w5 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
    (Nat.beq baseZ m60))
   (Nat.ble (Nat.sub sz 1) maxNext))
  (e8 (Nat.sub pz0 a.c) fun pza =>
   e8 (Nat.sub pz0 b.c) fun pzb =>
   e8 (Nat.sub pza b.c) fun pzab =>
   (fun (ok0 okA okB okAB:Bool) =>
    Bool.rec (motive:=fun _=>Bool) false
     (w7 mid post fun m=>w7 pre m fun r =>
     (fun (nw:T) =>
      f3 (Bool.rec (motive:=fun _=>Bool) false (w5 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (nw::r)) ok0)
      (f3 (Bool.rec (motive:=fun _=>Bool) false (w5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (nw::a::r)) okA)
      (f3 (Bool.rec (motive:=fun _=>Bool) false (w5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (nw::b::r)) okB)
        (Bool.rec (motive:=fun _=>Bool) false (w5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (nw::a::b::r)) okAB))))
      ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩)
     (f3 ok0 (f3 okA (f3 okB okAB))))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq baseZ m60) (Nat.ble (Nat.sub sz 1) maxNext))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.lor baseZ sa) m60) (Nat.beq (Nat.land pza guard) guard))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.lor baseZ sb) m60) (Nat.beq (Nat.land pzb guard) guard))
    (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land pzab guard) guard) (Nat.ble (Nat.succ sz) maxNext)))
  (Nat.ble sz maxNext)
def Bq (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List T->Bool) (ws:List T)
  (a b:T) (sa sb pmCut sufPost:ℕ) (pre mid post:List T) (isOr:Bool) (tt:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (e8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
   e8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
   e8 (Nat.lor x y) fun zc =>
   e8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bp m60 guard d maxNext sz next a b sa sb pmCut sufPost pre mid post isOr tt x y zc pz0)
     (Nat.beq (Nat.land pz0 guard) guard))
  (m9 cell tt ws)
def A3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List T->Bool) (ws:List T)
  (a b:T) (sa sb pmCut sufPost:ℕ) (pre mid post:List T) (isOr:Bool):Bool :=
 e8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bq cell m60 guard d maxNext sz pz next ws a b sa sb pmCut sufPost pre mid post isOr tt)
   (v3 ls a.tt b.tt tt)
def J9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List T->Bool) (ws:List T)
  (a:T) (sa:ℕ) (pre:List T) (rem:List T) (sufs:List ℕ) (mid:List T) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List ℕ->List T->ℕ->Bool) (fun _ _ _=>false)
  (fun b post ih sufs mid pmCut =>
   List.rec (motive:=fun _=>Bool) false
    (fun sufPost sufsTl _ =>
     e8 (d1 d b) fun sb =>
      Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) (ih sufsTl (b::mid) (Nat.lor pmCut sb)) true
        (A3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post true))
       true
       (A3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post false))
    sufs)
  rem sufs mid pmCut
def D6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List T->Bool) (ws:List T)
  (rem:List T) (sufs:List ℕ) (pre:List T) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List ℕ->List T->ℕ->Bool) (fun _ _ _=>false)
  (fun a rest ih sufs pre preCut =>
   List.rec (motive:=fun _=>Bool) false
    (fun _ sufsTl _ =>
     e8 (d1 d a) fun sa =>
      Bool.rec (motive:=fun _=>Bool) (ih sufsTl (a::pre) (Nat.lor preCut sa)) true
       (J9 cell m60 guard d maxNext sz ls pz next ws a sa pre rest sufsTl [] preCut))
    sufs)
  rem sufs pre preCut
def Bn (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List T->Bool)
  (a:T) (preCut0 sufPost0:ℕ) (pre post:List T) (tt pz0:ℕ):Bool :=
 e8 (Nat.xor m60 a.lo) fun zlo =>
 e8 (Nat.xor m60 a.hi) fun zhi =>
 e8 (Nat.land a.hi a.s1) fun zs0 =>
 e8 (Nat.lor (Nat.lor preCut0 sufPost0) zs0) fun baseZ0 =>
 e8 (Nat.sub pz0 a.c) fun pza =>
 (fun (ok0 okA:Bool) =>
  Bool.rec (motive:=fun _=>Bool) false
   (w7 pre post fun r =>
    (fun (nw:T) =>
     f3 (Bool.rec (motive:=fun _=>Bool) false (next0 tt pz0 (nw::r)) ok0)
       (Bool.rec (motive:=fun _=>Bool) false (next0 tt pza (nw::a::r)) okA))
     ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩)
   (f3 ok0 okA))
  (Bool.rec (motive:=fun _=>Bool) false (Nat.beq baseZ0 m60) (Nat.ble sz maxNext))
  (Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.lor baseZ0 a.s0) m60) (Nat.beq (Nat.land pza guard) guard))
   (Nat.ble (Nat.succ sz) maxNext))
def Bo (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List T->Bool) (ws:List T)
  (a:T) (preCut0 sufPost0:ℕ) (pre post:List T) (tt:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (e8 (Nat.sub pz a.c) fun pz0 =>
   Bool.rec (motive:=fun _=>Bool) false
    (Bn m60 guard maxNext sz next0 a preCut0 sufPost0 pre post tt pz0)
    (Nat.beq (Nat.land pz0 guard) guard))
  (m9 cell tt ws)
def K1 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List T->Bool) (ws:List T)
  (a:T) (preCut0 sufPost0:ℕ) (pre post:List T):Bool :=
 e8 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bo cell m60 guard maxNext sz pz next0 ws a preCut0 sufPost0 pre post tt)
   (w6 ls a.tt tt)
def S1 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List T->Bool) (ws:List T)
  (rem:List T) (sufs:List ℕ) (pre:List T) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List ℕ->List T->ℕ->Bool) (fun _ _ _=>false)
  (fun a post ih sufs pre preCut0 =>
   List.rec (motive:=fun _=>Bool) false
    (fun sufPost0 sufsTl _ =>
     Bool.rec (motive:=fun _=>Bool) (ih sufsTl (a::pre) (Nat.lor preCut0 a.s0)) true
      (K1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 sufPost0 pre post))
    sufs)
  rem sufs pre preCut0
def D7 (cell target m60 guard:ℕ) (nk:ℕ) (next0 next1:ℕ->ℕ->List T->Bool) (nb:Bool) (ls pz:ℕ) (ws:List T):Bool :=
 e8 (p9 ws) fun sz =>
  e8 (Nat.succ nk) fun maxNext =>
   f3 (u9 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) false
      (D6 cell m60 guard false maxNext sz ls pz next0 ws ws (j1 false ws) [] 0)
      (Nat.beq (a8 false ws) m60))
     (Bool.rec (motive:=fun _=>Bool)
      (f3 (D6 cell m60 guard true maxNext sz ls pz next1 ws ws (j1 true ws) [] 0)
         (S1 cell m60 guard maxNext sz ls pz next0 ws ws (j1 false ws) [] 0))
      (Bool.rec (motive:=fun _=>Bool) false
       (D6 cell m60 guard false maxNext sz ls pz next0 ws ws (j1 false ws) [] 0)
       (Nat.beq (a8 false ws) m60))
      (Nat.beq sz (Nat.succ maxNext)))
     nb)
def a1 (cell target ngoal m60 guard:ℕ):ℕ->Bool->ℕ->ℕ->List T->Bool :=
 Nat.rec (motive:=fun _=>Bool->ℕ->ℕ->List T->Bool)
  (fun _ _ _ ws=>u9 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>Bool->ℕ->ℕ->List T->Bool)
    (fun nb _ _ ws=>o5 nb target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>Bool->ℕ->ℕ->List T->Bool)
      (fun nb _ _ ws=>v2 nb cell target ngoal ws)
      (fun k2 _=>D7 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih false) (ih true))
      k1)
    k)
def p0 (pre mid post:List T):List T:=pre.reverse++(mid.reverse++post)
def v0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List T):List O :=
 if chkT then (if Nat.beq (a8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q7 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Rn (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List T->Bool) (ls pz:ℕ) (c:List T) :
  w5 m60 chkT chkS next ls pz c=(v0 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold w5 v0;simp only [i8]
 cases chkT <;> cases chkS <;> cases Nat.beq (a8 false c) m60 <;> cases q7 m60 c <;> simp
def n5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List T)
  (a b:T) (sa sb pmCut:ℕ) (r post:List T) (isOr:Bool):List O :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !v3 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !m9 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:T:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a8 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then v0 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then v0 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then v0 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then v0 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def u7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List T) (a:T) (sa:ℕ) (pre:List T) :
  List T->List T->ℕ->List O
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d1 d b
  let r:=p0 pre mid post
  n5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  n5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  u7 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def k8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List T):List T->List T->ℕ->List O
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d1 d a
  u7 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  k8 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def w3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List T) (a:T) (preCut0:ℕ) (r post:List T):List O :=
 let tt:=Nat.xor cell a.tt
 if !w6 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !m9 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:T:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a8 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def o7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List T):List T->List T->ℕ->List O
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  w3 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  o7 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma D0 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem J1 (d:Bool):∀ ws:List T,
  j1 d ws=match ws with | []=>[] | _::tl=>a8 d tl::j1 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold j1
   simp only [ih];rfl
lemma Aw (c0 c1 c2 c3 c7 r1 p6 r3:Bool) :
  ((c0||(c1||(c2||c3)))&&((c0&&c7)||((c1&&r1)||((c2&&p6)||(c3&&r3))))) =
  ((c0&&c7)||((c1&&r1)||((c2&&p6)||(c3&&r3)))):=by
 cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp
lemma Rh (c0 c1 c7 r1:Bool) :
  ((c0||c1)&&((c0&&c7)||(c1&&r1)))=((c0&&c7)||(c1&&r1)):=by
 cases c0 <;> cases c1 <;> simp
lemma Af {a b:ℕ} (h:Nat.ble a b=false):Nat.ble (Nat.succ a) b=false:=by
 cases h2:Nat.ble (Nat.succ a) b
 . rfl
 . exfalso
   have h1:=Nat.ble_eq.mp h2
   have h0:a ≤ b:=by omega
   rw [Nat.ble_eq.mpr h0] at h
   exact Bool.noConfusion h
theorem Bh (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List T->Bool)
  (ws:List T) (a b:T) (sa sb pmCut:ℕ) (pre mid post:List T) (isOr:Bool) :
  A3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (a8 d post) pre mid post isOr =
   (n5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (p0 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold A3 Bq Bp n5 p0
 simp only [o8,i8,Bk,l4,Rn]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases v3 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases m9 cell (Nat.land a.tt b.tt) ws
     . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard <;> simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
       . simp
       . cases hle:Nat.ble sz maxNext
         . have hle2:=Af hle
           simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,hle2,List.any_append,List.any_nil,Bool.or_assoc,D0,hd,Bool.false_and,Bool.or_false,Bool.and_assoc]
         . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,D0,hd,Bool.true_and]
           rw [Aw]
 . cases v3 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases m9 cell (Nat.lor a.tt b.tt) ws
     . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard <;> simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
       . simp
       . cases hle:Nat.ble sz maxNext
         . have hle2:=Af hle
           simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,hle2,List.any_append,List.any_nil,Bool.or_assoc,D0,hd,Bool.false_and,Bool.or_false,Bool.and_assoc]
         . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,D0,hd,Bool.true_and]
           rw [Aw]
theorem Ry (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List T->Bool)
  (ws:List T) (a:T) (sa:ℕ) (pre:List T) :
  ∀ rem mid pmCut,
   J9 cell m60 guard d maxNext sz ls pz next ws a sa pre rem (j1 d rem) mid pmCut =
    (u7 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  rw [J1 d (b::post)]
  change e8 (d1 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (J9 cell m60 guard d maxNext sz ls pz next ws a sa pre post (j1 d post) (b::mid) (Nat.lor pmCut sb)) true
     (A3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (a8 d post) pre mid post true))
    true
    (A3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (a8 d post) pre mid post false))=_
  rw [o8,i8,i8,ih,Bh,Bh]
  simp only [u7,List.any_append]
  cases (n5 cell m60 guard d maxNext sz ls pz ws a b sa (d1 d b) pmCut (p0 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (n5 cell m60 guard d maxNext sz ls pz ws a b sa (d1 d b) pmCut (p0 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Rz (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List T->Bool)
  (ws:List T) :
  ∀ rem pre preCut,
   D6 cell m60 guard d maxNext sz ls pz next ws rem (j1 d rem) pre preCut =
    (k8 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  rw [J1 d (a::rest)]
  change e8 (d1 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (D6 cell m60 guard d maxNext sz ls pz next ws rest (j1 d rest) (a::pre) (Nat.lor preCut sa)) true
    (J9 cell m60 guard d maxNext sz ls pz next ws a sa pre rest (j1 d rest) [] preCut))=_
  rw [o8,i8,ih,Ry]
  simp only [k8,List.any_append]
  cases (u7 cell m60 guard d maxNext sz ls pz ws a (d1 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Sq (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List T->Bool)
  (ws:List T) (a:T) (preCut0:ℕ) (pre post:List T) :
  K1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (a8 false post) pre post =
   (w3 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold K1 Bo Bn w3
 simp only [o8,i8,Bk,l4]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases w6 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases m9 cell (Nat.xor cell a.tt) ws
   . cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard <;> simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,D0,hd,List.any_cons,List.any_nil,Bool.or_false]
       rw [Rh];simp only [Bool.and_assoc]
theorem Sp (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List T->Bool)
  (ws:List T) :
  ∀ rem pre preCut0,
   S1 cell m60 guard maxNext sz ls pz next0 ws rem (j1 false rem) pre preCut0 =
    (o7 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  rw [J1 false (a::post)]
  change Bool.rec (motive:=fun _=>Bool)
   (S1 cell m60 guard maxNext sz ls pz next0 ws post (j1 false post) (a::pre) (Nat.lor preCut0 a.s0)) true
   (K1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (a8 false post) pre post)=_
  rw [i8,ih,Sq]
  simp only [o7,List.any_append]
  cases (w3 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
theorem Be (cell target m60 guard:ℕ) (nk:ℕ) (next0 next1:ℕ->ℕ->List T->Bool) (nb:Bool) (st0:O) :
  D7 cell target m60 guard nk next0 next1 nb st0.ls st0.pz st0.ws =
   (u9 target st0.ws ||
    if !nb||Nat.beq (p9 st0.ws) (Nat.succ (Nat.succ nk)) then
     if Nat.beq (a8 false st0.ws) m60 then
      (k8 cell m60 guard false (Nat.succ nk) (p9 st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s=>next0 s.ls s.pz s.ws)
     else false
    else
     (k8 cell m60 guard true (Nat.succ nk) (p9 st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s=>next1 s.ls s.pz s.ws) ||
     (o7 cell m60 guard (Nat.succ nk) (p9 st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s=>next0 s.ls s.pz s.ws)):=by
 unfold D7
 simp only [o8,l4,i8,Rz,Sp]
 congr 1
 cases nb
 . simp
 . cases Nat.beq (p9 st0.ws) (Nat.succ (Nat.succ nk))
   . simp
   . cases Nat.beq (a8 false st0.ws) m60 <;> simp
def q9 (cell m60 guard nk:ℕ) (p:Bool×O):List (Bool×O) :=
 let sz:=p9 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a8 false p.2.ws) m60 then
   (k8 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (k8 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (o7 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Z8 (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×O))
  (hgoal:ps.all (fun p=>!u9 target p.2.ws)=true)
  (hkids:(ps.flatMap (q9 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!a1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!a1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:=hgoal p hp
 simp only [Bool.not_eq_true'] at hg ⊢
 change D7 cell target m60 guard (Nat.succ (Nat.succ k2))
  (a1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) false)
  (a1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) true)
  p.1 p.2.ls p.2.pz p.2.ws=false
 rw [Be,hg,Bool.false_or]
 have hall:∀ q ∈ q9 cell m60 guard (Nat.succ (Nat.succ k2)) p,
   a1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws=false:=by
  intro q hq
  have h1:=hkids q (List.mem_flatMap.mpr ⟨p,hp,hq⟩)
  simpa [Bool.not_eq_true'] using h1
 unfold q9 at hall
 by_cases hc:(!p.1||Nat.beq (p9 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2)))))=true
 . simp only [hc,↓reduceIte] at hall ⊢
   by_cases hm:Nat.beq (a8 false p.2.ws) m60=true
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
theorem I1 (cell target ngoal m60 guard k2:ℕ) (rs:List O)
  (hgoal:rs.all (fun s=>!u9 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>q9 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!a1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!a1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Z8 cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def c8 (ws:List T):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def p7 (m60 guard binit k:ℕ) (l:List T):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (c8 l)) guard) guard &&
 Nat.beq (a8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then q7 m60 l else true)
end FastEval
section Soundness
def D4 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b3 x l ≤ 1/\(b3 x l=1->P l)
structure b8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:T):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=i5 pairs w.tt
 hhi:w.hi=i9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:D4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:D4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma q4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:T}
  (hw:b8 M pairs lanes w) :
  D4 w.c lanes.length (fun l=>d3 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ w1 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,D1]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=R7 ha1 hb1
 refine ⟨h1,fun he=>(n2 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma t9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:T}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m4,m3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma I7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:T}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m4,m3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma C6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:T}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m4,m3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ss {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:T}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [l9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Sm]
 . rw [ha.hhi,hb.hhi,Sk]
 . refine ⟨w1 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [D1]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=R7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l9]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨C3 ha.hb.1,fun l hl=>?_⟩
   rw [u3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=R4 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l9,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Tb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:T}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [m5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Sz]
 . rw [ha.hhi,hb.hhi,Sv]
 . refine ⟨C3 ha.ha.1,fun l hl=>?_⟩
   rw [u3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=R4 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨w1 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [D1]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=R7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,u4 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,u4 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Su {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:T}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b8 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b8 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Sn (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Sl (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m4,m3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [C9 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [C9 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Pr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:T}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b3 (a.c&&&b.c) l ≤ b3 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,u3,D1]
 . exact Qf h1 h2 h3 h4
 . exact Qo h1 h2 h3 h4
lemma Sh (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Sr (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma z6 (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Sb (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma y9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List T} (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:e9 (b9 M) (d4 M) target nu zs (ws.map T.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [q5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Pj (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Sh M pairs[r].1 pairs[r].2) (Sr M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [C6 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [C6 (hwf w hw)] at hwr;simp [hr] at hwr
lemma Q8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List T} (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:e9 (b9 M) (d4 M) target 0 zs (ws.map T.tt).toFinset) :
  a8 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [q5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Pk (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (z6 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [t9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [t9 (hwf w hw)] at hwr;simp [hr] at hwr
lemma C5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List T} (hnd:(ws.map T.tt).Nodup)
  (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:e9 (b9 M) (d4 M) target nu zs (ws.map T.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=l6 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [q5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Q7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (z6 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [t9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [t9 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Pe {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),e9 (b9 M) (d4 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=l6 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=Q7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (z6 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases z6 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases z6 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Sb M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=l6 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=Q7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (z6 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma J4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List T) (hwf:∀ w ∈ rest,b8 M pairs lanes w)
  (R S:Finset ℕ) (c7 sA:ℕ)
  (hR:R ⊆ (rest.map T.tt).toFinset) (hS:S ⊆ (rest.map T.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),c7.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->c7.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor c7 sA) (a8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,f1,f1]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,q5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [C6 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [C6 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d1 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d1 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [C6 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Pm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List T),(ws.map T.tt).Nodup->(∀ w ∈ ws,b8 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (c7 sA:ℕ),
   R ⊆ (ws.map T.tt).toFinset->S ⊆ (ws.map T.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),c7.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->c7.testBit r=false/\sA.testBit r=false) ->
   z4 (2^pairs.length - 1) ws c7 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S c7 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor c7 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,f1];apply Nat.eq_of_testBit_eq;intro r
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
  have hnd':w.tt ∉ rest.map T.tt/\(rest.map T.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (y8 (Nat.land w.hi w.s1) (fun wA=>y8 (a8 true rest) (fun suf =>
   fun c7 sA=>Bool.rec (e8 (Nat.lor c7 w.s0) (fun r1=>e8 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (f3
     (Bool.rec false (z4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (z4 (2^pairs.length - 1) rest c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (z4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (z4 (2^pairs.length - 1) rest c7 s1) (Nat.beq (Nat.lor (Nat.lor c7 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 c7))))
    true (Nat.beq (Nat.lor c7 sA) (2^pairs.length - 1))))) c7 sA=true
  simp only [Bm,o8,i8]
  by_cases hdone:Nat.beq (Nat.lor c7 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map T.tt).toFinset->A.erase w.tt ⊆ (rest.map T.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor c7 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f1,Nat.testBit_lor,t9 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->c7.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f1,Nat.testBit_lor,f9,I7 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor c7 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [f1,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [f1,Nat.testBit_lor,t9 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),c7.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [f1,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [f1,Nat.testBit_lor,f9,I7 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [f1,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,f1,Nat.testBit_lor,t9 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [f1,Nat.testBit_lor,f9,I7 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=J4 rest hwf_r (R.erase w.tt) (S.erase w.tt) c7 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [f1,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [f1,Nat.testBit_lor,t9 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,f1,Nat.testBit_lor,f9,I7 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=J4 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c7 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor c7 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,l4,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map T.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=J4 rest hwf_r R (S.erase w.tt) c7 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) c7 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map T.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=J4 rest hwf_r (R.erase w.tt) S (Nat.lor c7 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor c7 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma Q6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List T} (hnd:(ws.map T.tt).Nodup)
  (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:e9 (b9 M) (d4 M) target nu zs (ws.map T.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  q7 (2^pairs.length - 1) ws=true:=by
 unfold q7;rw [i8]
 by_cases h0:Nat.beq (a8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l6 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=C5 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Pe hp zs nu (ws.map T.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Pm ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma Ak {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List T}
  (hnd:(ws.map T.tt).Nodup)
  (h:e9 (b9 M) (d4 M) target nb.toNat zs (ws.map T.tt).toFinset) (hle:zs.length ≤ 1) :
  o5 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I3 hnd h
  simp [o5,l4,ha]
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
    have hs':(ws.map T.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     . rcases hz.1 with he | he <;> simp [o5,l4,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [o5,l4,Bool.or_eq_true,Nat.beq_eq,f9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [o5,l4,Bool.or_eq_true,Nat.beq_eq,f1];right;rw [h1,h2,Nat.or_comm,← he]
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
     have hs':(ws.map T.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I3 hnd hs'
     simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [o5,l4,hx,hae]
lemma Qk {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List T}
  (hnd:(ws.map T.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e9 (b9 M) (d4 M) target nb.toNat zs (ws.map T.tt).toFinset) (hle:zs.length ≤ 2) :
  v2 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=Ak hnd h h1
   cases ws with
   | nil=>simp [o5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v2,o5] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [o5,l4,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [v2,o8,l4,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [o5] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l6 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 f8,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      k9 (b9 M) (d4 M) isU1 (ws.map T.tt).toFinset z1 s1 /\
      k9 (b9 M) (d4 M) isU2 s1 z2 f8/\f8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨f8,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨f8,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,f8,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,f8,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,f8,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,f8,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,f8,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
       simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
       simp only [v2,o8,l4,Bool.or_eq_true,Nat.beq_eq,f9,f1]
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
        simp only [v2,o8,l4,Bool.or_eq_true,Nat.beq_eq,f9,f1,p8]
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
        simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v2,o8,l4,Bool.or_eq_true,Nat.beq_eq,f9,f1,p8]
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
       simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v2,o8,l4,Bool.or_eq_true,Nat.beq_eq,f9,f1]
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
def d7 (ws:List T) (l:ℕ):ℕ:=(ws.map fun w=>b3 w.c l).sum
lemma Px {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List T} (hnd:(ws.map T.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d7 ws l ≤ ((ws.map T.tt).toFinset.filter (fun t=>d3 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d7]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(q4 hwf_w).2 l hl
  simp only [d7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map T.tt).toFinset.filter (fun t=>d3 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d3 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d7 at iht;omega
  . have hc0:b3 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def l3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List T):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b3 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   i4 (b9 M_l) (d4 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,g7 M_l av (w.tt&&&M_l)) /\
   b3 pz l+lb_l+d7 ws l=32+u+k
lemma Qg {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List T}
  (h:l3 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  l3 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma C7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g8 (b9 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List T}
  (hnd:(ws.map T.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (hinv:l3 avM_fn lanes k nu pz ws)
  (htr:e9 (b9 M) (d4 M) target nu zs (ws.map T.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f7 lanes.length=f7 lanes.length:=by
 rw [t8 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map T.tt).toFinset,g7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Z5 hsub_l ht0_l ht1_l zs nu (ws.map T.tt).toFinset av htr hav_fs
 have hb_all:=Ao hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (J0 hb_all (by omega) hun)
 have hfc:=Px hnd hwf hl
 omega
lemma Pt {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List T} {a b:T} :
  ∀ (l1 acc:List T) (accCut:ℕ) (post:List T) (c:O),
   (c ∈ n5 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (a8 d l1)) (p0 pre (l1.reverse++acc) post) post false \/
    c ∈ n5 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (a8 d l1)) (p0 pre (l1.reverse++acc) post) post true) ->
   c ∈ u7 cell m60 guard d maxNext sz ls pz ws a (d1 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,u7,List.mem_append,List.reverse_nil,w4,f1,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,u7,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,m6,f1,Nat.or_assoc] using hc
lemma Pu {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List T} {a b:T} :
  ∀ (l0 acc:List T) (accCut:ℕ) (l1 post:List T) (c:O),
   (c ∈ n5 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (p0 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ n5 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (p0 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ k8 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,k8,List.mem_append,List.reverse_nil,w4,f1,Nat.or_zero] at hc ⊢
  left;exact Pt l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,k8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,m6,f1,Nat.or_assoc] using hc
lemma Qv {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List T} {a:T} :
  ∀ (l0 acc:List T) (accCut:ℕ) (post:List T) (c:O),
   c ∈ w3 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (a8 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ o7 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,o7,List.mem_append,List.reverse_nil,w4,f1,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,o7,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,m6,d1,f1,Nat.or_assoc] using hc
lemma At {l1 l2:List T} (hp:l1.Perm l2) (l:ℕ):d7 l1 l=d7 l2 l :=
 (hp.map _).sum_eq
lemma Pi {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List T} {a b nw:T} (isOr:Bool)
  (hwf_a:b8 M pairs lanes a) (hwf_b:b8 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b9 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:l3 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b3 pz l)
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
  l3 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l ≤ 62 /\
   b3 pz0 l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l):=by
 have hac_bl:=q4 hwf_a
 have hbc_bl:=q4 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=C3 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact w1 (w1 hwf_a.ha.1 hwf_b.ha.1) (C3 hwf_a.hb.1)
  . exact w1 (C3 hwf_a.ha.1) (w1 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,b3 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,u3,D1]
  . exact Qz h1 h2 h3 h4
  . exact Ra h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,b3 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [u3]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (R4 h1 h2).1
 have hadd:=Ab lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=j0 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Pr hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,b3 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ b3 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b3 ((pz+(a.c&&&b.c)) - nw.c) l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:b3 (a.c&&&b.c) l ≤ b3 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    i4 (b9 M_l) (d4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),g7 M_l av' (w.tt&&&M_l)) /\
    b3 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d7 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d7 ws l=b3 a.c l+b3 b.c l+d7 r l:=by
   rw [At hperm l];simp only [d7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d7 (nw::r) l=b3 nw.c l+d7 r l:=by
   simp only [d7,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:b3 a.c l=0/\b3 b.c l=0
  . rcases Ai av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,Ae hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:b3 (a.c&&&b.c) l=0:=by rw [u3,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Ag hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:b3 (a.c&&&b.c) l=0:=by rw [u3,hboth0.1,hboth0.2];rfl
        omega
  . have hone:b3 a.c l=1\/b3 b.c l=1:=by omega
    have hz_in:g7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (n2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l9,h0];left;simp
         . rw [m5,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [m5,h1,Nat.or_comm,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (n2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l9,h0];left;simp
         . rw [m5,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l9,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [m5,h1,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Qy hca1 hcb1).2 hone
      rw [u3] at hpz0_eq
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
   have hsc:d7 (nw::b::r) l=b3 b.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=j0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d7 (nw::a::r) l=b3 a.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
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
   have hsc:d7 (nw::a::b::r) l=b3 a.c l+b3 b.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Pn {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List T} {a nw:T}
  (hwf_a:b8 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d4 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:l3 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b3 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  l3 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l ≤ 62/\b3 pz0 l=b3 pz l - b3 a.c l):=by
 have hac_bl:=q4 hwf_a
 have hsub0:=j0 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    i4 (b9 M_l) (d4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),g7 M_l av' (w.tt&&&M_l)) /\
    b3 (pz - a.c) l+lb_l+d7 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d7 ws l=b3 a.c l+d7 r l:=by
   rw [At hperm l];simp only [d7,List.map_cons,List.sum_cons]
  have hsum_nwr:d7 (nw::r) l=b3 a.c l+d7 r l:=by
   simp only [d7,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:b3 a.c l=0
  . rcases Aj (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ae hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Ah hr_av ha' hz',?_,by omega⟩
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
  . have hca1':b3 a.c l=1:=by omega
    have hz_in:g7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,C9 (hL_sub _ hmem)]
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
   have hsc:d7 (nw::a::r) l=b3 a.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Rk {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g8 (b9 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List T}
  (hnd:(ws.map T.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (hinv:l3 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:i6 (b9 M) (d4 M) target nb.toNat ls zs (ws.map T.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map T.tt≠[target]) :
  ∃ (c:O) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     a8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ k8 M (2^pairs.length - 1) (f7 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ k8 M (2^pairs.length - 1) (f7 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ o7 M (2^pairs.length - 1) (f7 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map T.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
    l3 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    i6 (b9 M) (d4 M) target nb'.toNat c.ls zs' (c.ws.map T.tt).toFinset:=by
 have htr:=l5 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I3 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f7 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ b3 pz l :=
   (t8 lanes.length pz hinv.1).mp (C7 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:e9 (b9 M) (d4 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List T),
    (cws.map T.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
    (cws.map T.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ v0 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold v0;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Q6 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=C5 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=l5 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=l6 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map T.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map T.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg T.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:T} {l0 l1 post:List T},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map T.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      i6 (b9 M) (d4 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List T,(cws.map T.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
       (cws.map T.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ k8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map T.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
        l3 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        i6 (b9 M) (d4 M) target nu_out c.ls zs' (c.ws.map T.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=l5 htl_por_out
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map T.tt).Nodup:=(hperm.map T.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map T.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map T.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map T.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:b8 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b8 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:m9 M z ws=true :=
      As hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:v3 ls a.tt b.tt z=true:=So ls a.tt b.tt z hpor_ab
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
     let nw:T:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:b8 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Ss hwf_a hwf_b
      . subst hz_eq;exact Tb hwf_a hwf_b
     have henne:∀ v,v ∈ r.map T.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map T.tt).toFinset=insert a.tt (insert b.tt (r.map T.tt).toFinset):=by
       ext x;simp [(hperm.map T.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map T.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Pi (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Qg hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map T.tt).Nodup/\(∀ w ∈ cws,b8 M pairs lanes w) /\
       (cws.map T.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map T.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map T.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map T.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map T.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map T.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map T.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map T.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map T.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map T.tt).toFinset=insert z rest:=by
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
         rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':l3 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=C7 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t8 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t8 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:b3 cpz l ≤ b3 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=q4 hwf_a;have hbc_bl:=q4 hwf_b
       have h31:∀ j < lanes.length,31 ≤ b3 pz0 j:=by
        intro j hj
        have hq:b3 pz0 j+b3 nw.c j=b3 pz j+b3 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(q4 hwf_nw).2 j hj |>.1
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
     have hcut:a8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)=a8 d r:=by
      simp [r,I9,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ n5 M m60 gd d (k+3) ws.length ls pz ws a b (d1 d a) (d1 d b)
       (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) r post isOr:=by
      unfold n5
      have hpor':v3 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f9,f1,← hz_eq] using hpor_b
      have hfr':m9 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f9,f1,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)) (if d then zs1 else zs0) =
        d1 d nw|||a8 d r:=by
       rw [hbase_cut,f1,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:T)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d1 d nw|||a8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f9,f1,p8] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d1 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,m6] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||a8 d r) (d1 d b)) m60=true:=by
         rw [Nat.beq_eq,f1,← hcut,m6,m6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (d1 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||a8 d r) (d1 d a)) m60=true:=by
         rw [Nat.beq_eq,f1,← hcut,m6,m6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (d1 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ k8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ k8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Pu l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:p0 (l0.reverse++[]) l1.reverse post=r:=by simp [p0,r]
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
    . have hcut_ws:a8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact Q8 hp hwf htr
         | true=>simp at hnb0
       . exact C5 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:i6 (b9 M) (d4 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact Pp htl_por hclen
      have hcut_child:∀ (cws:List T),(cws.map T.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
        (cws.map T.tt).toFinset=insert z rest->a8 false cws=m60:=fun cws _ hwfc hfc =>
       Q8 hp hwfc (hfc ▸ l5 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Bd hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Bb M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Bd hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>y9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Bb M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>y9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:i6 (b9 M) (d4 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=l5 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=l6 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map T.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:m9 M z ws=true :=
      As hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:w6 ls a.tt z=true:=Se ls a.tt z (by
      rcases hpor_c with h0 | hm | hlt
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr hlt))
     obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
     let r:=l0++post
     have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
     have hnd_ar:((a::r).map T.tt).Nodup:=(hperm.map T.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map T.tt:=(List.nodup_cons.mp hnd_ar).1
     have hr_nd:(r.map T.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:b8 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:T:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:b8 M pairs lanes nw:=by
      subst hzeq
      exact Su (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v ∈ r.map T.tt<->v ∈ rest/\v≠a.tt:=by
      intro v
      have hbase:(ws.map T.tt).toFinset=insert a.tt (r.map T.tt).toFinset:=by
       ext x;simp [(hperm.map T.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map T.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
     have hli:=Pn (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z ∉ r.map T.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map T.tt).Nodup:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w ∈ cws,b8 M pairs lanes w:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
     have hfc:(cws.map T.tt).toFinset=insert z rest:=by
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
      rw [← List.length_map T.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
     have hcpz_gd:cpz&&&gd=gd:=C7 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [t8 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(t8 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=q4 hwf_a
        have hsa:=j0 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:a8 false cws=m60:=Q8 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (a8 false l0)) (a8 false post)=a8 false r:=by
      simp [r,I9]
     have hun:⟨z,cpz,cws⟩ ∈ w3 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a8 false l0)) r post:=by
      unfold w3
      have hpor':w6 ls a.tt (Nat.xor M a.tt)=true:=by simpa [p8,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':m9 M (Nat.xor M a.tt) ws=true:=by simpa [p8,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:T)=nw:=by
       simp [nw,hzeq]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a8 false l0)) (a8 false post)) (Nat.land a.hi a.s1) =
        d1 false nw|||a8 false r:=by
       rw [hbase_cut,f1,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (d1 false nw|||a8 false r) m60=true:=by simpa [Nat.beq_eq,m6] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 false nw|||a8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,f1,← hcut0,m6,m6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((d1 false nw).testBit i||(a8 false r).testBit i||(d1 false a).testBit i) =
             ((d1 false nw).testBit i||((d1 false a).testBit i||(a8 false r).testBit i))
         cases (d1 false nw).testBit i <;> cases (a8 false r).testBit i <;> cases (d1 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ o7 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ o7 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Qv l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem An {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g8 (b9 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List T),
   (ws.map T.tt).Nodup->(∀ w ∈ ws,b8 M pairs lanes w) ->
   l3 avM_fn lanes k nb.toNat pz ws ->
   i6 (b9 M) (d4 M) target nb.toNat ls zs (ws.map T.tt).toFinset ->
   zs.length ≤ k ->
   a1 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=I3 hnd hpor
  simp [a1,Az,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   exact Ak hnd (l5 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    exact Qk hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (l5 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    change D7 M target (2^pairs.length - 1) (f7 lanes.length) (k+2)
     (a1 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) (k+2) false)
     (a1 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) (k+2) true)
     nb ls pz ws=true
    have hst:=Be M target (2^pairs.length - 1) (f7 lanes.length) (k+2)
     (a1 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) (k+2) false)
     (a1 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) (k+2) true)
     nb ⟨ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map T.tt=[target]
    . left;simp [Az,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Rk hp hL_ok hnd hwf hinv hpor hle hg
      simp only [Sy]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (a8 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def m7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*m7 tt rest
def m8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*m8 tt rest
lemma Qa (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  D4 (m7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [m7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold m7
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*m7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f9] using he
    | succ l =>
     rw [l7]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*m7 tt rest)/64 =
       m7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qb (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  D4 (m8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [m8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold m8
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*m8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f9] using he
    | succ l =>
     rw [l7]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*m8 tt rest)/64 =
       m8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma D2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List T} (hwf:∀ w ∈ ws,b8 M pairs lanes w) (hlen:ws.length ≤ 63) :
  c8 ws < 64^lanes.length /\
  ∀ l < lanes.length,b3 (c8 ws) l=d7 ws l/\d7 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [c8,d7,J3],by simp [d7]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=q4 hwf_w
  have hadd:=Ab lanes.length w.c (c8 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change b3 (w.c+c8 rest) l=b3 w.c l+d7 rest l /\
   b3 w.c l+d7 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e7:ℕ:=36
def a7:ℕ:=68719476735
def e4:ℕ:=58541537812
lemma Sc:a7=2^e7 - 1:=by decide +kernel
lemma u6 (r:ℕ):a7.testBit r=decide (r < e7):=by
 rw [Sc,Nat.testBit_two_pow_sub_one]
def Bf:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Tw (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def r5:List (List Bool):=Bf.map Tw
def J:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def B8 (M:ℕ):Finset ℕ:=(J.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Z (M k:ℕ):Prop:=¬ g8 (b9 M) (d4 M) (e4&&&M) k 1 (B8 M)
def z8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:T):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (i5 pairs w.tt)&&Nat.beq w.hi (i9 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (m7 w.tt lanes)&&Nat.beq w.b (m8 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def B9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):T :=
 let lo:=i5 pairs w
 let hi:=i9 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=m7 w lanes
 let b:=m8 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def n4:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then n4 xs acc else n4 xs (x::acc)
lemma J2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:T}
  (h:z8 M pairs lanes w=true):b8 M pairs lanes w:=by
 unfold z8 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f9,f1,p8] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Qa w.tt lanes
 . rw [hb];exact Qb w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d5 (T:List (List Bool)) (i:ℕ):ℕ:=t4 (T.map fun w=>w.getD i false)
theorem Rb (T:List (List Bool)) (i r:ℕ) :
  (T.map fun w=>w.getD i false).getD r false=(T.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases T[r]? <;> simp
theorem o1 (T:List (List Bool)) (i r:ℕ) :
  (d5 T i).testBit r=(T.getD r []).getD i false:=by
 rw [d5,R3,Rb]
theorem R6 {T:List (List Bool)} {r:ℕ} (h:r < T.length):T.getD r [] ∈ T:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem R5 {T:List (List Bool)} {r:ℕ} (h:T.length ≤ r):T.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Rd {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Rc {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ax (T:List (List Bool)) (g:Gate) (r:ℕ) :
  (T.map (fun w=>step w g)).getD r []=if r < T.length then step (T.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < T.length
 . simp [h]
 . simp [h]
theorem R8 {T:List (List Bool)} {L:ℕ} (hl:∀ w ∈ T,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d5 (T.map (fun w=>step w g)) i=d5 T i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o1,o1,Ax]
 by_cases h:r < T.length
 . simp only [h,↓reduceIte];rw [Rd (by rw [hl _ (R6 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [R5 (Nat.le_of_not_lt h)]
theorem Rm {T:List (List Bool)} {L:ℕ} (hl:∀ w ∈ T,w.length=L) {i:ℕ}
  (hi:L ≤ i):d5 T i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o1,Nat.zero_testBit]
 by_cases h:r < T.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (R6 h)];exact hi)
 . rw [R5 (Nat.le_of_not_lt h)];rfl
theorem Sg {T:List (List Bool)} (hN:T.length=e7) (i r:ℕ) (hr:e7 ≤ r) :
  (d5 T i).testBit r=false:=by
 rw [o1,R5 (by omega)];rfl
lemma Bc {x:ℕ} (hx:∀ r,e7 ≤ r->x.testBit r=false):x&&&a7=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,u6]
 by_cases h:r < e7 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Bg {x:ℕ} (hx:∀ r,e7 ≤ r->x.testBit r=false):x|||a7=a7:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,u6]
 by_cases h:r < e7 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def R9 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem q8 {T:List (List Bool)} {L:ℕ} (hl:∀ w ∈ T,w.length=L)
  (hN:T.length=e7) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(T.getD r []).getD i false)) /\
   (e7 ≤ r->z.testBit r=false)) :
  d5 (T.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o1,Ax]
 by_cases h:r < T.length
 . simp only [h,↓reduceIte]
   have:=Rc (w:=T.getD r []) (g:=g)
   rw [hl _ (R6 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Bj:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def o3 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Bj g.op).length
lemma Pg (C:Circuit):o3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold o3 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Rp {T:List (List Bool)} {L:ℕ} (hl:∀ w ∈ T,w.length=L)
  (hN:T.length=e7) (av:Finset ℕ) (hinv:∀ i,g7 a7 av (d5 T i))
  (g:Gate) (hg:R9 g) :
  ∃ z,(g7 a7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b9 a7 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d4 a7 a)) /\
   d5 (T.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Sg hN
 have hmk:∀ r,e7 ≤ r->a7.testBit r=false:=fun r hr=>by rw [u6];simp;omega
 have hmk':∀ r,r < e7->a7.testBit r=true:=fun r hr=>by rw [u6];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d5 T i,Or.inl (hinv i),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [o1,GateOp.eval],hi i r⟩
  . refine ⟨d5 T i,Or.inl (hinv i),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [o1,GateOp.eval],hi i r⟩
  . refine ⟨a7^^^d5 T i,?_,q8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a7^^^d5 T i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a7^^^d5 T i=a7
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d5 T i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,o1,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d5 T i&&&d5 T j,?_,q8 hl hN _ _ ?_⟩
    . by_cases hz0:d5 T i&&&d5 T j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d5 T i&&&d5 T j=a7
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Bc (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Bc (hi i)];exact hinv i
            . by_cases he:d5 T i=d5 T j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [o1,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d5 T i|||d5 T j,?_,q8 hl hN _ _ ?_⟩
    . by_cases hz0:d5 T i|||d5 T j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d5 T i|||d5 T j=a7
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Bg (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Bg (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d5 T i=d5 T j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [o1,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a7^^^d5 T i,?_,q8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a7^^^d5 T i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a7^^^d5 T i=a7
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d5 T i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,o1,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def D5 (gs:List Gate) (T:List (List Bool)):List (List Bool) :=
 gs.foldl (fun T g=>T.map (fun w=>step w g)) T
theorem Ru (gs:List Gate) :
  ∀ T,D5 gs T=T.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro T;simp [D5]
 | cons g gs ih=>intro T;show D5 gs (T.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Rv (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,R9 g)
  (ht0:tgt≠0) (ht1:tgt≠a7) :
  ∀ (L:ℕ) (T:List (List Bool)) (av:Finset ℕ),(∀ w ∈ T,w.length=L)->T.length=e7 ->
   (∀ i,g7 a7 av (d5 T i))->∀ o,d5 (D5 gs T) o=tgt ->
   g8 (b9 a7) (d4 a7) tgt gs.length (o3 gs) av:=by
 induction gs with
 | nil =>
  intro L T av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L T av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Rp hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ T.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(T.map (fun w=>step w g)).length=e7:=by simp [hN]
  have hnc_le:o3 gs ≤ o3 (g::gs):=by
   unfold o3;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,g7 a7 av (d5 (T.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [R8 hl g hi];exact hinv i
    exact Or.inl (v9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,g7 a7 (insert z av) (d5 (T.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     v9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,g7 a7 (insert z av) (d5 (T.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:o3 (g::gs)=o3 gs+1:=by
     unfold o3;rw [List.filter_cons,if_pos (by simp [Bj,hnot])];simp
    have hsub:o3 (g::gs) - 1=o3 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Tc:r5.length=e7:=by decide +kernel
lemma Bi:∀ w ∈ r5,w.length=12:=by decide +kernel
lemma Ap:e4≠0/\e4≠a7/\e4&&&a7=e4:=by decide +kernel
lemma Sj:(List.range 12).all (fun i =>
  let x:=d5 r5 i
  Nat.beq x 0||Nat.beq x a7||(J.map (fun u=>Nat.land u a7)).contains x)=true:=by decide +kernel
def u5 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ql (i j w k:Nat) :
  (u5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [u5]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [u5,if_pos h] using h
   . simp only [u5,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [u5,if_pos h] using h.symm
   . simp only [u5,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold u5
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def h9:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>u5 i j (h9 xs w)
def R1:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (R1 xs)
theorem C4 (xs:List (Nat×Nat)) (w k:Nat) :
  (h9 xs w).testBit k=w.testBit (R1 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ql i j _ k).trans (ih _)
theorem Qi (xs:List (Nat×Nat)):Function.Injective (h9 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(R1 xs).surjective k
 simpa only [C4] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Qh (xs:List (Nat×Nat)) (a b:Nat) :
  h9 xs (a&&&b)=h9 xs a&&&h9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [C4,Nat.testBit_land]
theorem Qq (xs:List (Nat×Nat)) (a b:Nat) :
  h9 xs (a|||b)=h9 xs a|||h9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [C4,Nat.testBit_lor]
theorem Qj (xs:List (Nat×Nat)) (a b:Nat) :
  h9 xs (a^^^b)=h9 xs a^^^h9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [C4,Nat.testBit_xor]
theorem Qc (xs:List (Nat×Nat)):h9 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [C4]
theorem Z9 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  g8 (b9 m) (d4 m) g k nu s ->
  g8 (b9 (h9 xs m)) (d4 (h9 xs m))
   (h9 xs g) k nu (s.image (h9 xs)):=by
 let f:=h9 xs
 have fi:Function.Injective f:=Qi xs
 have z0:f 0=0:=Qc xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Qh xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Qq xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Qj xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ g8 (b9 M) (d4 M) (e4&&&M) k 1 (g9 M A)
def u8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u8 xs (am/2) else u8 xs (am/2)
def F (am:ℕ):List ℕ:=u8 J am
theorem Qe {M k:ℕ} (h:Z M k):N M J k:=h
theorem Al {M k:ℕ} (h:N M J k):Z M k:=h
theorem Rx {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g9 M A ⊆ g9 M A':=by
 intro x hx
 simp only [g9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Aa {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (z3 hb (Rx h))
theorem Pv {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 Aa (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem I8 (L:List ℕ):∀ (am a:ℕ),a ∈ u8 L am->a ∈ L:=by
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
theorem Ph (am:ℕ) {M k:ℕ} (h:Z M k):N M (F am) k :=
 Aa (fun a ha=>I8 J am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i6 (b9 M) (d4 M) (e4&&&M) 1 0 zs S
theorem Q3 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  N M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Qp hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Qx (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [g9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def D8 (M:ℕ) (req:List ℕ) (l:List T):Bool :=
 req.all (fun r=>(l.map T.tt).contains (Nat.land r M))
def a2 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List T :=
 let pairs:=n0 M target (List.range e7)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (n4 raw []).map (B9 pairs lanes)
def q6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List T)
  (A:List ℕ):Bool :=
 let pairs:=n0 M target (List.range e7)
 Nat.beq (Nat.land M a7) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f7 lanes.length) &&
 Nat.beq binit (h5 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map T.tt).Nodup &&
 inpw.all (z8 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map T.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=n0 M target (List.range e7)
 Nat.beq (Nat.land M a7) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f7 lanes.length) &&
 Nat.beq binit (h5 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Qs (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List T)
  (A:List ℕ) :
  q6 M target ngoal m60 guard binit K lanes inpw A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map T.tt).Nodup &&
   inpw.all (z8 M (n0 M target (List.range e7)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map T.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Av:∀ (xs acc:List ℕ) (y:ℕ),y ∈ n4 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [n4]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [n4,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [n4,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Qt:∀ (xs acc:List ℕ),acc.Nodup->(n4 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [n4];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [n4,if_pos hc];exact ih acc h
  . rw [n4,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Tv (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(B9 pairs lanes w).tt=w:=rfl
theorem Rs (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (B9 pairs lanes)).map T.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Tv]
theorem Ba (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (a2 M target lanes A).map T.tt =
   n4 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Rs _ _ _
theorem Ro {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  z8 M pairs lanes (B9 pairs lanes y)=true:=by
 have e:z8 M pairs lanes (B9 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (i5 pairs y) (i5 pairs y)&&Nat.beq (i9 pairs y) (i9 pairs y) &&
   Nat.beq (Nat.xor (i5 pairs y) (i9 pairs y)) (Nat.xor (i5 pairs y) (i9 pairs y)) &&
   Nat.beq (Nat.land (i5 pairs y) (Nat.xor (i5 pairs y) (i9 pairs y)))
    (Nat.land (i5 pairs y) (Nat.xor (i5 pairs y) (i9 pairs y))) &&
   Nat.beq (m7 y lanes) (m7 y lanes)&&Nat.beq (m8 y lanes) (m8 y lanes) &&
   Nat.beq (Nat.lor (m7 y lanes) (m8 y lanes))
    (Nat.lor (m7 y lanes) (m8 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem Ay {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:T}
  (hw:w ∈ a2 M target lanes A) :
  ∃ x ∈ A,w=B9 (n0 M target (List.range e7)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [a2,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Av _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem R0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  q6 M target ngoal m60 guard binit K lanes (a2 M target lanes A) A=true:=by
 rw [Qs,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ba];exact Qt _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Ay hw
   exact Ro (by rw [f9,f9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((a2 M target lanes A).map T.tt).contains (Nat.land x M))=true
   rw [Ba]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Av _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Ay hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Sa ha hl
theorem Qd {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Pc {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  Y M A K req:=by
 intro zs S hle hS _ hpor
 exact h (z3 (J0 (Z6 (l5 hpor)) hle (le_refl 1)) hS)
theorem Au {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List T}
  {A req:List ℕ}
  (hchk:q6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>D8 M req l&&p7 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i6 (b9 M) (d4 M) target 1 0 zs (l.map T.tt).toFinset) :
  Y M A K req:=by
 unfold q6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f9,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n0 M target (List.range e7)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range e7)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g8 (b9 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) 1 (g9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e4&&&p.1:=by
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
 have hl_nd:(l.map T.tt).Nodup:=by
  have hsubl:(l.map T.tt).Sublist (inpw.map T.tt):=List.Sublist.map T.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,b8 M pairs lanes w:=fun w hw =>
  J2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map T.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i6 (b9 M) (d4 M) target 1 0 zs (l.map T.tt).toFinset:=hl_fs ▸ hpor
 have htr':=l5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l6 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=I5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=D2 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (h5 K lanes) (c8 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l3 (fun M'=>g9 M' A) lanes K 1 (binit - c8 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g9 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - c8 l)&&&guard=guard:=by
  rw [hguard]
  exact C7 (avM_fn:=fun M'=>g9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=y9 hpairs hwf_l htr'
    rw [hl,w4] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e7,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e7
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e7,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e7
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
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,n0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:p7 m60 guard binit K l=true:=by
  unfold p7
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact y9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact C5 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Q6 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:D8 M req l=true:=by
  simp only [D8,List.all_eq_true,f9,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>D8 M req l&&p7 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Pq {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List T}
  {A:List ℕ}
  (hchk:q6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hSingle:p7 m60 guard binit K inpw=true ->
   !a1 M target ngoal m60 guard K true 0 (Nat.sub binit (c8 inpw)) inpw=true) :
  Y M A K A:=by
 unfold q6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f9,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n0 M target (List.range e7)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range e7)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g8 (b9 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) 1 (g9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e4&&&p.1:=by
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
 have hwf_l:∀ w ∈ inpw,b8 M pairs lanes w:=fun w hw=>J2 (hwf_inpw w hw)
 have hl_fs:(inpw.map T.tt).toFinset=S:=by
  rw [← hl_eq]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i6 (b9 M) (d4 M) target 1 0 zs (inpw.map T.tt).toFinset:=hl_fs ▸ hpor
 have htr':=l5 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=l6 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=I5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=D2 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (h5 K lanes) (c8 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l3 (fun M'=>g9 M' A) lanes K 1 (binit - c8 inpw) inpw:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g9 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - c8 inpw)&&&guard=guard:=by
  rw [hguard]
  exact C7 (avM_fn:=fun M'=>g9 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=y9 hpairs hwf_l htr'
    rw [hl,w4] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e7,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e7
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e7,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e7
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
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,n0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:p7 m60 guard binit K inpw=true:=by
  unfold p7
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact y9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact C5 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Q6 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=An (avM_fn:=fun M'=>g9 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - c8 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !a1 M target ngoal m60 guard K true 0 (binit - c8 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem t7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (c8 (a2 M target lanes A)),a2 M target lanes A⟩]:List O).all
   (fun s=>!a1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Pq (R0 hchk) hL (fun _=>by simpa using hRoot)
theorem Ps {K m:ℕ}
  (hprop:J.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (h:Y a7 (F m) K (F m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ i6 (b9 a7) (d4 a7) e4 1 0 zs (F m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ F m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp hprop x (I8 J m x hx)
  simpa [Bool.and_eq_true,f9,and_assoc] using hp
 have ht:e4&&&a7=e4:=Ap.2.2
 rw [← ht]
 apply h zs (F m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem X {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Pv h h'
theorem U (am:ℕ) {M k:ℕ} (h:Z M k):N M (F am) k:=Ph am h
theorem V {M k:ℕ} (h:Z M k):N M J k:=h
theorem a6 {M k:ℕ} (h:N M J k):Z M k:=h
theorem b6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=Qx w hA h1 h2
theorem b5 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Qd hsub h
theorem r7 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):Y M A K req:=Pc req h
theorem i3 {M K:ℕ} {A:List ℕ} (h:Y M A K []):N M A K:=Q3 h
theorem E {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem B {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
def J8 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Z4 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ J8 M A<->x ∈ g9 M A:=by
 simp only [J8,g9,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def H (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (h9 xs M) M' &&
 Nat.beq (h9 xs (Nat.land e4 M)) (Nat.land e4 M') &&
 (J8 M A).all (fun x=>(J8 M' A').contains (h9 xs x))
theorem I {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:H xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold H at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f9,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Z9 xs M (e4&&&M) k 1 (g9 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply z3 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Z4.mp (h12 x (Z4.mpr hx))
lemma Q9:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(u8 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold u8
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (I8 xs (m/2) x hmem),Q9 xs (m/2) hnd.2⟩
  . exact Q9 xs (m/2) hnd.2
def d6 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a7) M_sub &&
 !Nat.beq (Nat.land e4 M_sub) 0 &&
 !Nat.beq (Nat.land e4 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d3 M_sub u)).length+K_sub)
theorem e2 {M_sub K_sub K m:ℕ}
  (hprop:J.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (hnd:J.Nodup)
  (hKill:d6 M_sub K_sub K (F m)=true)
  (hL:N M_sub (F m) K_sub) :
  Y a7 (F m) K (F m):=by
 unfold d6 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f9] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e4&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e4&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e4&&&a7=e4:=Ap.2.2
 have valid {x:ℕ} (hx:x ∈ F m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp hprop x (I8 J m x hx)
  simpa [Bool.and_eq_true,f9,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(F m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [g9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=l5 hpor
 have hav_fs:∀ t ∈ (F m).toFinset,g7 M_sub (g9 M_sub (F m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Z5 hM_sub ht0 ht1 zs 1 (F m).toFinset (g9 M_sub (F m)) htr hav_fs
 have hnd_m:(F m).Nodup:=Q9 J m hnd
 have hflt_eq:((F m).toFinset.filter (fun w=>d3 M_sub w=true)) =
   ((F m).filter (fun w=>d3 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((F m).toFinset.filter (fun w=>d3 M_sub w=true)).card =
   ((F m).filter (fun w=>d3 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (J0 hbm hmc_le_k (le_refl 1))
def z5 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List T->List ℕ->ℕ->ℕ->ℕ->List T->List O
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List O) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List O) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (q7 m60 l) (Nat.beq len K))
       (Nat.beq (a8 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List O) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List O)
       (Bool.rec (motive:=fun _=>List O) []
        (z5 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List O) []
       (y8 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List O) []
         (y8 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List O) []
           (z5 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def a5 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List T):List O :=
 z5 m60 guard K req M inpw (j1 true inpw) 0 binit 0 []
lemma Rl (l1 l2:List T):c8 (l1++l2)=c8 l1+c8 l2:=by
 induction l1 with
 | nil=>simp [c8]
 | cons w ws ih=>change w.c+c8 (ws++l2)=(w.c+c8 ws)+c8 l2;omega
lemma Rw {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:T}
  (hw:b8 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m4,m3]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma Q4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List T} (hwf:∀ w ∈ ws,b8 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (a8 d ws).testBit r=false:=by
 rw [q5]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Rw (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Z7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List T} (hwf:∀ w ∈ ws,b8 M pairs lanes w) (h:a8 false ws=2^pairs.length - 1) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,q5,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [q5,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [Q4 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Z2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List T} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,b8 M pairs lanes w) (hwfw:∀ w ∈ ws,b8 M pairs lanes w)
  (hfull:a8 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (a8 true l1) (a8 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((a8 true l1)|||(a8 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,I9,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [q5,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(a8 true ws).testBit r=true:=by
      rw [q5,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [Q4 hwf1 r hge,Q4 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Pz {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List T} (hwf_p:∀ w ∈ p,b8 M pairs lanes w) (hwf_q:∀ w ∈ q,b8 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(h5 K lanes - c8 (p++q))&&&f7 lanes.length=f7 lanes.length) :
  (h5 K lanes - c8 p)&&&f7 lanes.length=f7 lanes.length:=by
 have hbi:=I5 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,b8 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=D2 hwf_pq (by omega)
 have hsc_p:=D2 hwf_p (by simp at hlen;omega)
 have hsub_pq:=j0 lanes.length (h5 K lanes) (c8 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=j0 lanes.length (h5 K lanes) (c8 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [t8 lanes.length _ hsub_pq.1] at hg
 rw [t8 lanes.length _ hsub_p.1]
 intro idx hidx
 have h1:=hg idx hidx
 rw [hsub_pq.2 idx hidx,(hsc_pq.2 idx hidx).1] at h1
 rw [hsub_p.2 idx hidx,(hsc_p.2 idx hidx).1]
 have hle_sl:d7 p idx ≤ d7 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
  induction p with
  | nil=>simp [d7]
  | cons w ws ih=>simp only [List.cons_append,d7];exact Nat.add_le_add_left ih _
 omega
lemma Z3 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List T),
   l2.Sublist ws ->
   ((acc.reverse++ws).map T.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,b8 M pairs lanes w) ->
   D8 M req (acc.reverse++l2)=true ->
   p7 (2^pairs.length - 1) (f7 lanes.length) (h5 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,h5 K lanes - c8 (acc.reverse++l2),acc.reverse++l2⟩:O) ∈
    z5 (2^pairs.length - 1) (f7 lanes.length) K req M ws (j1 true ws)
     acc.length (h5 K lanes - c8 acc.reverse) (a8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold p7 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f9] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:a8 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Z7 hwf hnc
  unfold z5
  have hcond1:(!acc.isEmpty&&Nat.beq (a8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (q7 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (a8 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [i8,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [i8,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [i8,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,h5 K lanes - c8 acc.reverse,acc.reverse⟩:O) ∈
   Bool.rec (motive:=fun _=>List O) [] [⟨0,h5 K lanes - c8 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (q7 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (a8 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:b8 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,b8 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold p7 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f9] at hok_u
  have hcut_full:a8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Z7 hwf_l hnc
  rw [J1 true (w::ws)]
  unfold z5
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
      . exact hnd2.1 ((List.Sublist.map T.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (a8 true acc.reverse) (a8 true ws)=2^pairs.length - 1 :=
    Z2 hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,i8,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map T.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map T.tt)
   have hwf':∀ x ∈ acc.reverse++ws,b8 M pairs lanes x:=fun x hx=>by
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
   have hsum_w:c8 (w::acc).reverse=c8 acc.reverse+w.c:=by
    rw [List.reverse_cons,Rl];change c8 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (h5 K lanes - c8 acc.reverse) w.c =
     h5 K lanes - c8 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,b8 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',b8 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(h5 K lanes - c8 (w::acc).reverse)&&&f7 lanes.length =
     f7 lanes.length:=by
    apply Pz hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (a8 true acc.reverse) w.s1=a8 true (w::acc).reverse:=by
    rw [List.reverse_cons,I9]
    change (a8 true acc.reverse)|||w.s1=(a8 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (a8 true (w::acc).reverse) (a8 true ws)=2^pairs.length - 1:=by
    apply Z2 hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,i8,↓reduceIte,Bm,hpz_eq,f9,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map T.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,b8 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Qr {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List T}
  {A req:List ℕ}
  (hchk:q6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(a5 m60 guard binit K req M inpw).all
   (fun s=>!a1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=hchk
 unfold q6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f9,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n0 M target (List.range e7)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range e7)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g8 (b9 p.1) (d4 p.1) (target&&&p.1) (p.2 - 1) 1 (g9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e4&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,b8 M pairs lanes w:=fun w hw=>J2 (hwf_inpw w hw)
 apply Au hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - c8 l,l⟩:O) ∈ a5 m60 guard binit K req M inpw:=by
  unfold a5
  rw [hm60,hguard,hbinit]
  have h1:=Z3 hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [c8,a8] using h1
 have hwf_l:∀ w ∈ l,b8 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map T.tt).Nodup:=hnd_inpw.sublist (hl_sub.map T.tt)
 have htr':=l5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l6 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=I5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=D2 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (h5 K lanes) (c8 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l3 (fun M'=>g9 M' A) lanes K 1 (binit - c8 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g9 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have h1:=An (avM_fn:=fun M'=>g9 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - c8 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - c8 l,l⟩ hmem_gen
 change !a1 M target ngoal m60 guard K true 0 (binit - c8 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem b2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(a5 m60 guard binit K req M (a2 M target lanes A)).all
   (fun s=>!a1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 Qr (R0 hchk) hL hRoots
theorem b4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(a5 m60 guard binit K [] M (a2 M target lanes A)).all
   (fun s=>!a1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 Q3 (b2 hchk hL hRoots)
theorem h7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,Z p.1 (p.2 - 1))
  (hRoots:(a5 m60 guard binit K [] M (a2 M target lanes J)).all
   (fun s=>!a1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M K :=
 Al (b4 hchk (fun p hp=>Qe (hL p hp)) hRoots)
theorem Ri {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a3 a7 e4 ngoal m60 0 0 K []=true)
  (hprop:J.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (hcov:(a5 m60 0 0 K [] a7 (a2 a7 e4 [] J)).all
   (fun s=>masks.any (fun m=>s.ws.map T.tt==F m))=true)
  (every:∀ m ∈ masks,Y a7 (F m) K (F m)) :
  Z a7 K:=by
 have hchkA:=R0 (A:=J) hchk
 have hchk0:=hchkA
 unfold q6 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f9,p8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=n0 a7 e4 (List.range e7)
 have hwf_all:∀ w ∈ a2 a7 e4 [] J,b8 a7 pairs [] w :=
  fun w hw=>J2 (hwf_inpw w hw)
 apply Al
 apply Q3
 apply Au hchk0 a4
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (a2 a7 e4 [] J):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - c8 l,l⟩:O) ∈
   a5 m60 0 0 K [] a7 (a2 a7 e4 [] J):=by
  unfold a5
  have h1:=Z3 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (a2 a7 e4 [] J) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,f7,h5] using hok_l)
  rw [hm60]
  simpa [c8,a8,f7,h5] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - c8 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ps hprop (every m hm) zs hz hp
abbrev ac:=[(7,25),(0,3),(18,21),(24,9),(12,15),(6,27),(30,33),(8,26),(10,28),(11,29)]
abbrev ad:=[(27,3),(33,21),(1,21),(19,3),(25,19),(13,15),(7,33),(31,9),(0,15),(18,0),(24,13),(6,0),(30,0),(2,9),(20,3),(26,7),(14,6),(8,3),(32,33),(4,3),(22,2),(28,1),(16,0),(10,33),(34,4),(5,33),(23,32),(29,31),(17,30),(11,34),(35,34)]
abbrev ae:=[(21,3),(9,27),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(0,21),(18,3),(24,9),(12,15),(6,27),(30,33),(20,2),(8,26),(22,4),(10,28),(23,5),(11,29)]
abbrev af:=[(2,1),(20,19),(26,25),(14,13),(8,7),(32,31)]
abbrev ag:=[(33,9),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(30,6),(2,3),(20,21),(26,27),(14,15),(8,33),(32,9),(34,10),(35,11)]
abbrev ah:=[(21,3),(19,1),(18,0),(20,2),(22,4),(23,5)]
abbrev ai:=[(21,3),(15,3),(9,27),(7,25),(0,13),(18,1),(24,25),(12,19),(6,7),(30,31),(20,2),(14,2),(8,26),(4,19),(22,13),(28,7),(16,1),(10,25),(34,31),(23,5),(17,5),(11,29)]
abbrev aj:=[(21,3),(1,9),(19,1),(0,27),(18,0),(6,25),(2,33),(20,2),(26,30),(8,31),(4,3),(22,4),(28,0),(16,15),(10,1),(34,2),(5,15),(23,16),(29,12),(11,13),(35,14)]
abbrev ak:=[(15,3),(0,13),(18,19),(24,25),(12,1),(6,7),(30,31),(2,1),(20,19),(26,25),(14,13),(8,7),(32,31),(4,13),(22,19),(28,25),(16,1),(10,7),(34,31),(17,5)]
abbrev al:=[(9,27),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(0,3),(18,21),(24,9),(12,15),(6,27),(30,33),(8,26),(10,28),(11,29)]
abbrev an:=[(27,21),(15,27),(9,15),(1,3),(19,15),(25,9),(13,21),(7,27),(31,33),(0,3),(18,27),(24,15),(12,9),(6,21),(30,33),(14,20),(8,26),(28,22),(16,22),(10,22),(5,2),(23,26),(29,14),(17,8),(11,20),(35,32)]
abbrev ao:=[(15,3),(1,27),(13,9),(7,25),(0,3),(18,21),(24,9),(12,0),(6,1),(30,33),(2,33),(26,31),(14,30),(8,31),(4,9),(22,19),(28,7),(16,6),(10,7),(34,8),(5,21),(29,22),(17,18),(11,19),(35,20)]
abbrev ap:=[(21,3),(15,3),(9,27),(33,15),(13,19),(31,1),(12,18),(30,0),(20,2),(14,2),(8,26),(32,14),(4,19),(22,31),(28,7),(16,1),(10,25),(34,13),(5,18),(23,30),(29,6),(17,0),(11,24),(35,12)]
abbrev aq:=[(0,3),(18,21),(24,27),(12,33),(6,9),(30,15),(2,1),(20,19),(26,25),(14,31),(8,7),(32,13),(4,3),(22,21),(28,27),(16,15),(10,9),(34,33),(5,3),(23,21),(29,27),(17,33),(11,9),(35,15)]
abbrev ar:=[(4,2),(22,20),(28,26),(16,14),(10,8),(34,32)]
abbrev au:=[(0,1),(18,19),(24,25),(12,13),(6,7),(30,31),(2,1),(20,19),(26,25),(14,13),(8,7),(32,31)]
abbrev aw:=[(21,3),(27,3),(9,3),(25,1),(7,19),(18,0),(24,0),(6,0),(2,19),(20,25),(26,7),(14,13),(8,1),(32,31),(28,4),(10,22),(5,22),(23,28),(29,10),(17,16),(11,4),(35,34)]
abbrev ax:=[(21,3),(19,1),(25,21),(0,7),(18,0),(24,9),(2,31),(20,2),(26,33),(8,30),(4,1),(22,4),(28,3),(16,13),(10,0),(34,2),(5,13),(23,16),(29,15),(11,12),(35,14)]
abbrev ay:=[(9,27),(33,15),(7,25),(31,13),(6,24),(30,12),(8,26),(32,14),(4,0),(22,18),(28,24),(16,12),(10,6),(34,30),(5,0),(23,18),(29,6),(17,30),(11,24),(35,12)]
abbrev az:=[(30,12),(18,12),(6,24),(33,15),(21,15),(9,27),(34,16),(22,16),(10,28),(31,13),(19,13),(7,25),(32,14),(20,14),(8,26),(35,17),(23,17),(11,29)]
abbrev bc:=[(31,33),(30,31),(23,29),(22,28),(21,25),(20,26),(19,24),(18,27),(13,15),(12,13),(11,29),(10,28),(9,24),(8,26),(7,27),(6,25),(1,3),(0,1)]
abbrev bd:=[(27,3),(15,3),(0,13),(18,19),(24,1),(12,25),(6,7),(30,31),(26,2),(14,2),(4,25),(22,19),(28,13),(16,1),(10,7),(34,31),(29,5),(17,5)]
abbrev be:=[(9,27),(7,25),(6,24),(8,26),(10,28),(11,29)]
abbrev bf:=[(9,7),(11,7),(27,25),(29,27),(13,27),(16,28),(15,29),(17,25),(14,26),(12,24),(33,31),(35,31),(21,19),(23,19),(3,1),(5,1)]
abbrev bg:=[(20,26),(8,26),(22,28),(10,28),(23,29),(11,29),(18,24),(6,18),(19,25),(7,25),(27,18),(15,12),(21,6),(33,30),(9,24),(3,0)]
abbrev bh:=[(9,27),(7,25),(0,1),(18,19),(24,25),(12,13),(6,7),(30,31),(2,1),(20,19),(26,7),(14,13),(8,25),(32,31),(10,28),(11,29)]
abbrev bi:=[(9,6),(15,12),(4,10),(5,11),(2,8),(1,7),(0,6),(3,9),(28,10),(29,11),(26,8),(25,7),(24,9),(27,6),(33,30),(21,18)]
abbrev bj:=[(28,20),(29,14),(23,16),(24,2),(12,5),(18,4),(25,32),(13,35),(19,34),(1,30),(27,8),(15,11),(21,10),(33,7),(3,6)]
abbrev bk:=[(13,9),(12,3),(6,1),(2,30),(14,33),(8,31),(4,24),(16,27),(10,25),(34,26),(5,18),(29,22),(17,21),(11,19),(35,20)]
abbrev bl:=[(15,27),(9,21),(13,25),(7,19),(12,24),(6,18),(16,28),(10,22),(5,2),(23,8),(29,14),(17,26),(11,20),(35,32)]
abbrev bn:=[(15,21),(2,1),(20,13),(26,25),(14,19),(8,7),(32,31),(4,0),(22,12),(28,24),(16,18),(10,6),(34,30),(17,23)]
abbrev bo:=[(0,3),(18,21),(24,9),(12,15),(6,27),(30,33),(2,1),(20,19),(26,7),(14,13),(8,25),(32,31),(10,28),(11,29)]
abbrev bp:=[(1,21),(19,3),(25,27),(13,15),(7,33),(31,9),(18,0),(30,6),(20,2),(32,8),(22,4),(34,10),(23,5),(35,11)]
abbrev bq:=[(15,27),(9,27),(13,25),(7,25),(12,24),(6,24),(14,26),(8,26),(16,28),(10,28),(17,29),(11,29)]
abbrev br:=[(19,31),(22,34),(21,33),(23,35),(20,32),(18,30),(1,31),(4,34),(3,33),(5,35),(2,32),(0,30)]
abbrev bs:=[(12,15),(17,15),(30,33),(35,33),(24,27),(29,27),(18,21),(23,21),(0,3),(5,3),(6,9),(11,9)]
abbrev bt:=[(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(0,3),(18,21),(24,27),(12,15),(6,9),(30,33)]
abbrev bu:=[(8,26),(9,27),(10,28),(6,24),(7,25),(11,29)]
abbrev bv:=[(30,31),(24,25),(18,19),(12,13),(6,7),(0,1)]
abbrev bw:=[(11,7),(13,29),(16,28),(15,27),(17,25),(14,26),(12,24),(35,31),(23,19),(5,1)]
abbrev bx:=[(33,27),(31,25),(2,0),(20,18),(26,30),(14,12),(8,6),(32,24),(34,28),(35,29)]
abbrev bz:=[(12,15),(30,33),(18,21),(0,3),(8,26),(9,24),(10,28),(6,27),(7,25),(11,29)]
abbrev bL:=[(2,20),(5,23),(0,18),(25,28),(13,16),(19,4),(31,34),(7,10),(1,22),(3,21)]
abbrev bR:=[(21,3),(0,19),(18,1),(24,25),(12,13),(6,7),(30,31),(20,2),(22,4),(23,5)]
abbrev ca:=[(29444015835,10)]
abbrev cb:=[(33,21),(31,19),(30,18),(32,20),(34,22),(35,23)]
abbrev cc:=[(4,2),(16,14),(28,26),(22,20),(10,8),(34,32)]
abbrev cd:=[(25,28),(13,16),(19,22),(31,34),(7,10),(1,4)]
abbrev ce:=[(14,16),(32,34),(26,28),(20,22),(2,4),(8,10)]
abbrev cf:=[(7,8),(13,14),(1,2),(25,26),(31,32),(19,20)]
abbrev cg:=[(62159588928,9)]
abbrev ch:=F 2047
abbrev ci:=F 4094
abbrev cj:=F 4031
abbrev ck:=F 3839
abbrev cl:=F 4093
abbrev cm:=F 4079
abbrev cn:=F 3071
abbrev co:=F 4087
abbrev cp:=F 4063
abbrev cq:=F 3967
abbrev cr:=F 3583
abbrev cs:=F 4091
abbrev ct:=F 3837
abbrev cu:=F 3807
abbrev cv:=F 4029
abbrev cw:=F 3831
abbrev cx:=F 3966
abbrev cy:=F 2015
abbrev cz:=F 3935
abbrev da:=F 3999
abbrev db:=F 2031
abbrev dc:=F 4027
abbrev dd:=F 4015
abbrev de:=F 4030
abbrev df:=F 3835
abbrev dg:=F 3823
abbrev dh:=F 3963
abbrev di:=F 3582
abbrev dj:=F 2046
abbrev dk:=F 3579
abbrev dl:=F 2045
abbrev dm:=F 2039
abbrev dn:=F 3838
abbrev dp:=F 3070
abbrev dq:=F 2043
abbrev dr:=0x7fffffffffffffff
abbrev ds:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev dt:=0x7ffffffffffffffffffffffff
abbrev du:=0x3fffffffffffffffffffffffffffffffffffff
abbrev dv:=1056964608
abbrev dw:=67645734912
abbrev dx:=0xffffffffffffffffffffffff
abbrev dy:=1090785345
abbrev dz:=0xffffffffffffffff
abbrev ea:=2181570690
abbrev eb:=0x820820820820820820
abbrev ec:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev ed:=34905131040
abbrev ee:=55616679987
abbrev ef:=64356093691
abbrev eg:=17452565520
abbrev eh:=8726282760
abbrev ei:=59978772535
abbrev ej:=29444126427
abbrev ek:=54761045235
abbrev el:=0x7ffffffff
abbrev em:=0x20820820820820820
abbrev en:=62174531136
abbrev eo:=0x820820820820820
abbrev ep:=54774414579
abbrev er:=0x820820820820
abbrev es:=258048
abbrev et:=39728601408
abbrev eu:=31625172800
abbrev ev:=0xfffffffffffffffffffffffff
abbrev ew:=0xfffffffffffffff
abbrev ex:=16515072
abbrev ey:=0x20820820820820820820
abbrev ez:=42530402343
abbrev fa:=62159822400
abbrev fb:=51552193536
abbrev fc:=0xfffffffff
abbrev fd:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fe:=54245460496
abbrev ff:=29444015835
abbrev fg:=49073544000
abbrev fh:=0x20820820820820
abbrev fj:=63351013115
abbrev fk:=19344175632
abbrev fl:=57811619840
abbrev fm:=39728599040
abbrev fo:=0x820820820
abbrev fp:=58535735316
abbrev fq:=0x20820820820
abbrev fr:=55629840435
abbrev fs:=13847808
abbrev ft:=58541537812
abbrev fu:=0x820820820820820820820
abbrev fv:=0x20820820
abbrev fw:=52613550129
abbrev fx:=10110633195
abbrev fy:=57797726208
abbrev fz:=0x820820820820820820820820
abbrev f0:=38168309795
abbrev f2:=10099950795
abbrev f4:=0x20820820820820820820820
abbrev f6:=855850227
abbrev ga:=40349356032
abbrev gb:=20719861779
abbrev gc:=10177938923
abbrev gf:=0x820820820820820820820820820820820820
abbrev gg:=66537905984
abbrev gh:=55848422656
abbrev gi:=62159588928
abbrev gj:=40359057728
abbrev gk:=0x820820
abbrev gl:=53691824144
abbrev gm:=53687105552
abbrev gn:=52613553216
abbrev gp:=1443037219
abbrev gq:=0xfffff
abbrev gr:=0x20820820820820820820820820820
abbrev gu:=54240751632
abbrev gv:=53435432960
abbrev gw:=39258832896
abbrev gx:=13110450
abbrev gy:=869010675
abbrev gz:=62277267130
abbrev ia:=38177341440
abbrev ib:=37581109475
abbrev ic:=35987263488
abbrev ie:=13634816
abbrev ig:=53687138832
abbrev ii:=52097452544
abbrev ij:=52093295104
abbrev ik:=41355866116
abbrev il:=40349358400
abbrev im:=39208409600
abbrev io:=37581107235
abbrev ip:=27917289114
abbrev iq:=7633661959
abbrev ir:=318844947
abbrev it:=62292233914
abbrev iu:=59056029175
abbrev iv:=49085156160
abbrev iw:=46903593664
abbrev ix:=38654855424
abbrev iy:=37590138915
abbrev iz:=29444126400
abbrev ja:=25082032151
abbrev jb:=22548665664
abbrev jc:=216320
abbrev jd:=0x20820
abbrev je:=971247168
abbrev jf:=687868480
abbrev jg:=453097179
abbrev jh:=0xffffffffffffff
abbrev ji:=0x7fffffffffffff
abbrev jj:=62159588985
abbrev jk:=56922427392
abbrev jl:=47256177408
abbrev jm:=40359055360
abbrev jn:=40358906176
abbrev jo:=22900985856
abbrev jp:=903306560
abbrev jq:=817892352
abbrev jr:=0x8a4a27a28a28a249249249249249249249249259659659659659659659659659659659659659659659659a69a28e38e38e3924
abbrev js:=56393486336
abbrev jt:=54539059250
abbrev ju:=54245457936
abbrev jv:=53435436096
abbrev jw:=45108169344
abbrev jx:=40349204480
abbrev jy:=37581109440
abbrev jz:=21491667456
abbrev ka:=20719939603
abbrev kb:=851968050
abbrev kc:=805503024
abbrev kd:=620908544
abbrev ke:=14646775
abbrev kf:=14114112
abbrev kg:=13315250
abbrev kh:=886263040
abbrev kk:=755161920
abbrev kl:=61218463296
abbrev km:=14176748352
abbrev kn:=10737459840
abbrev ko:=0x824924924924924921
abbrev kp:=7633633287
abbrev kq:=1375928355
abbrev kr:=1082590435
abbrev ks:=1073939683
abbrev kt:=0x3ffff
abbrev ku:=732695232
abbrev kv:=637689894
abbrev kw:=587345920
abbrev kx:=352407573
abbrev ky:=323747859
abbrev kz:=63250341946
abbrev la:=61203521145
abbrev lc:=54526156850
abbrev ld:=53448278016
abbrev lf:=53435633664
abbrev lg:=52357496832
abbrev lh:=42540625959
abbrev li:=41439879206
abbrev lj:=37077786624
abbrev lk:=28991141595
abbrev ll:=27917395584
abbrev lm:=24696156183
abbrev ln:=22548664320
abbrev lp:=20719939584
abbrev lq:=20401172499
abbrev lr:=10077078592
abbrev lu:=10066527296
abbrev lv:=903303168
abbrev lw:=889412928
abbrev lx:=766958400
abbrev ly:=553662480
abbrev lz:=419534425
abbrev ma:=9865134400
abbrev mb:=9663874283
abbrev md:=66572251070
abbrev me:=56720834560
abbrev mf:=56393521664
abbrev mg:=5452615680
abbrev mh:=40358903808
abbrev mi:=39268122624
abbrev mj:=38664145152
abbrev ml:=38654728192
abbrev mm:=38177341475
abbrev mo:=37581107200
abbrev mq:=33286125535
abbrev mr:=19344130576
abbrev ms:=19327426578
abbrev mt:=15445690
abbrev mu:=13958644544
abbrev mv:=1174536227
abbrev mw:=1005567739
abbrev mx:=620908581
abbrev my:=0x820820820820820820820820820820820
abbrev mz:=0xffffffff
abbrev nc:=886259712
abbrev nd:=822284337
abbrev nf:=65514495808
abbrev ng:=62159818809
abbrev nh:=596379840
abbrev ni:=53435633713
abbrev nj:=48318569280
abbrev nl:=47244643072
abbrev nm:=40349204517
abbrev nn:=39738300736
abbrev np:=27263080000
abbrev nq:=26843649600
abbrev nr:=20401173715
abbrev ns:=14176747520
abbrev nt:=12884951808
abbrev nv:=11995710155
abbrev nx:=10133505344
abbrev ny:=0x8218e38e4924924924862
abbrev nz:=9963942
abbrev oa:=0x820820820820820820820820820820
abbrev ob:=922975735
abbrev oc:=822086769
abbrev od:=553785408
abbrev oe:=323747840
abbrev og:=151032384
abbrev oh:=1418133504
abbrev oi:=1384382499
abbrev oj:=63265546298
abbrev ol:=60129545784
abbrev oo:=55848209664
abbrev oq:=53448481856
abbrev os:=53435433009
abbrev ot:=52626395136
abbrev ou:=52344913968
abbrev ov:=49073359680
abbrev ow:=44023585344
abbrev ox:=38177484800
abbrev oy:=38168309760
abbrev oz:=37086560256
abbrev o0:=36507224226
abbrev o2:=27262976000
abbrev o4:=22900899840
abbrev o6:=14176801600
abbrev pa:=0x9228e3924924924921
abbrev pb:=0x8239249249249248a2
abbrev pc:=145600
abbrev pd:=0x239249249248618a0
abbrev pe:=0x208e18618a28a28a2
abbrev pf:=630458688
abbrev pg:=604129536
abbrev ph:=302187747
abbrev pi:=0x7ffffffffffffffffffffff
abbrev pj:=9701696
abbrev pk:=64440483840
abbrev pl:=64424755260
abbrev pm:=60129771576
abbrev pn:=57982089236
abbrev po:=57811623232
abbrev pp:=57797726261
abbrev pt:=56388243456
abbrev pu:=55839836160
abbrev pv:=54774411315
abbrev pw:=53448478720
abbrev px:=52613352561
abbrev py:=52093258240
abbrev ra:=49073359725
abbrev rb:=47256357632
abbrev rc:=46182173376
abbrev rd:=46171077355
abbrev re:=45108341376
abbrev rf:=42540466215
abbrev rg:=42530242599
abbrev rh:=39209424896
abbrev ri:=39209404416
abbrev rj:=39208374272
abbrev rk:=37590282275
abbrev rl:=37060882432
abbrev rm:=36507363490
abbrev rn:=23639126036
abbrev ro:=21474856960
abbrev rp:=16357848015
abbrev rq:=10144384320
abbrev rr:=10099885259
abbrev rt:=183040
abbrev ru:=971480640
abbrev rv:=869216307
abbrev rx:=835129344
abbrev ry:=834931776
abbrev rz:=818088960
abbrev r0:=817889328
abbrev r2:=732871360
abbrev r4:=715827840
abbrev r6:=630607872
abbrev sc:=486659933
abbrev sd:=460175040
abbrev se:=419432000
abbrev sf:=9853248
abbrev sg:=9320640
abbrev sh:=4792338
abbrev si:=1073873216
abbrev sj:=1005326075
abbrev sk:=86037
abbrev sl:=56908533813
abbrev sn:=52613553265
abbrev so:=47994555136
abbrev sp:=40349356069
abbrev sq:=38168166435
abbrev sr:=208050
abbrev ss:=20719861760
abbrev su:=13581555
abbrev sv:=13048896
abbrev sw:=11995709440
abbrev sx:=0x9a69249259659659659659659659628a28a2
abbrev sy:=990101243
abbrev s2:=988286650
abbrev s3:=869007411
abbrev s4:=8586496
abbrev s5:=855850176
abbrev s6:=851971250
abbrev s7:=839065600
abbrev s8:=838860850
abbrev s9:=835132480
abbrev ta:=822287424
abbrev tb:=805309488
abbrev tc:=755161965
abbrev td:=6817434
abbrev te:=664694823
abbrev tf:=620910912
abbrev tg:=596379875
abbrev th:=587348195
abbrev ti:=570566784
abbrev tj:=558368784
abbrev tk:=542132224
abbrev tm:=520222687
abbrev tn:=419430425
abbrev tp:=184550080
abbrev tq:=0x9a69a79e79e79e38e59628a28a28e38e3
abbrev tr:=170560
abbrev ts:=104025
abbrev tu:=1022607360
abbrev tv:=77843
abbrev tw:=51130368
abbrev tx:=16822800
abbrev ty:=13048945
abbrev tz:=12848192
abbrev ua:=11983680
abbrev ub:=10385895
abbrev uc:=0x9649629658a38e39249249249218a2
abbrev ud:=0x269a59249249249249249218618a2
abbrev ue:=954207744
abbrev uf:=886046720
abbrev ug:=822287473
abbrev uh:=721599168
abbrev ui:=494262080
abbrev uj:=318767123
abbrev uk:=208000
abbrev ul:=153957
abbrev um:=62277267072
abbrev uo:=61203521088
abbrev uq:=61069069824
abbrev ur:=55834791220
abbrev ut:=54761041971
abbrev uu:=53700201650
abbrev uv:=51539610672
abbrev uw:=49404373934
abbrev ux:=49404185518
abbrev uy:=49073541120
abbrev uz:=46171077312
abbrev va:=44711283264
abbrev vb:=42949839360
abbrev vc:=39738298368
abbrev vd:=39258685476
abbrev ve:=38168166400
abbrev vf:=36507363456
abbrev vg:=32212379550
abbrev vh:=29444124699
abbrev vi:=27917395610
abbrev vj:=27917393946
abbrev vk:=27262977625
abbrev vl:=27262977600
abbrev vm:=22548664341
abbrev vn:=20401172480
abbrev vo:=11995710144
abbrev vp:=10066330688
abbrev vq:=0x8618a2820
abbrev vr:=9961510
abbrev vs:=5797908
abbrev vt:=5261312
abbrev vu:=4728848
abbrev vv:=9865003328
abbrev vw:=237177
abbrev vx:=1442906115
abbrev vy:=1409482752
abbrev vz:=12586032
abbrev wc:=1149632832
abbrev wd:=1149501760
abbrev we:=1140981760
abbrev wf:=1107427363
abbrev wg:=1073939939
abbrev wh:=1073808704
abbrev wi:=1005563904
abbrev wj:=0x9669a69a69a4924924861862
abbrev wk:=0x8649249259628a28a28a28e3
abbrev wl:=0x8249249259628a28a28a28e3
abbrev wm:=0x269a69a69a49249218628a2
abbrev wn:=0x249249259628a28a28a28e3
abbrev wo:=0x238e19249218618a28a28a2
abbrev wp:=956538489
abbrev wq:=956305017
abbrev wr:=906190902
abbrev wt:=715825152
abbrev wu:=698784320
abbrev wv:=637534246
abbrev ww:=613419264
abbrev wx:=587345955
abbrev wy:=460175067
abbrev wz:=452986587
abbrev xc:=436274379
abbrev xd:=344130816
abbrev xe:=323825664
abbrev xf:=318846144
abbrev xg:=310641891
abbrev xh:=302063634
abbrev xi:=119275527
abbrev xj:=0x8619249218618a28a28a2
abbrev xk:=0x8228e4924924924924862
abbrev xl:=9054336
abbrev xm:=203840
abbrev xn:=108186
abbrev xo:=0x249248a38e38e38e3861
abbrev xp:=0x228e4924924924924862
abbrev xq:=0x219249218618a28a28a2
abbrev xr:=0x218e38e4924924924862
abbrev xt:=0x208e3924924924924862
lemma d9:J.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true:=by decide +kernel
lemma e3:J.Nodup:=by decide +kernel
abbrev Ov:List (ℕ×ℕ):=[]
abbrev Ow:=[(ln,4)]
abbrev Ox:=[(io,6)]
abbrev Oy:List (ℕ×ℕ):=[]
abbrev Nf:List (ℕ×ℕ):=[]
abbrev Ng:List (ℕ×ℕ):=[]
abbrev Nh:List (ℕ×ℕ):=[]
abbrev Ni:List (ℕ×ℕ):=[]
abbrev Hl:=[(gx,7),(13315200,7),(sr,6),(xl,4),(vz,4),(3250,5),(uk,5),(199728,5)]
abbrev Hm:=[(gx,7),(13315200,7),(sr,6),(xl,4),(vz,4),(3250,5),(uk,5)]
abbrev Nj:=[(153920,4)]
abbrev Nk:=[(45097331370,9),(241338,9),(pm,7),(ip,7),(229432,5),(1690,5),(vj,6),(ol,6),(25769902104,4),(25769805336,4)]
abbrev Nl:=[(mu,5)]
abbrev Nm:List (ℕ×ℕ):=[]
abbrev Nn:=[(ie,4)]
abbrev No:=[(ir,7),(ms,5),(xh,5),(gb,6)]
abbrev Np:=[(839065650,8),(ka,9),(f0,9),(ms,5),(gb,6),(io,6),(204850,5)]
abbrev Nq:List (ℕ×ℕ):=[]
abbrev Nr:List (ℕ×ℕ):=[]
abbrev Nx:=[(gv,4)]
abbrev Ns:=[(tf,7),(et,7),(od,5),(ic,5),(kd,5),(fm,5),(gw,5),(ix,5),(40349206848,6)]
abbrev Nt:=[(mh,7),(5452595520,5),(jx,5),(mj,5),(mi,5)]
abbrev Nu:List (ℕ×ℕ):=[]
abbrev Nv:List (ℕ×ℕ):=[]
abbrev Nw:=[(3195648,5),(pj,5),(3408704,5),(11537152,5),(9850880,4)]
abbrev Ny:=[(ie,4)]
abbrev Nz:=[(vc,6),(22554169344,5)]
abbrev Oa:=[(o0,4)]
abbrev El:=[(954204160,5),(tz,5),(ry,6),(ue,6)]
abbrev Ob:=[(rb,9),(7722816,9),(ua,9),(jl,7),(pk,8),(jk,8),(pj,5),(mj,5),(15974400,6),(vc,6),(fs,6),(kf,8)]
abbrev Oc:=[(241338,9)]
abbrev Od:=[(sr,8)]
abbrev Bz:=[(jy,7)]
abbrev Cl:=[(sf,7),(fs,7),(pj,5),(tz,5),(xm,5),(jc,5)]
abbrev Hh:=[(jy,7),(ib,8),(3250,5),(vf,5),(pc,5),(uk,5),(mo,5),(3185,5),(xm,5),(uv,5),(fw,6),(gn,6),(sn,9)]
abbrev Hi:=[(jy,7),(ib,8),(3250,5),(vf,5),(pc,5),(uk,5),(mo,5),(3185,5),(xm,5),(uv,5),(fw,6),(gn,6)]
abbrev Ca:=[(ek,10)]
abbrev Cb:=[(203889,8)]
abbrev Cc:=[(kg,9),(ek,10)]
abbrev Cd:=[(ln,4)]
abbrev Cg:List (ℕ×ℕ):=[]
abbrev Ce:=[(tf,6),(ta,5),(352408896,4)]
abbrev Hk:=[(ir,6),(nd,6),(oc,6),(th,7),(s5,7),(tv,4),(ti,4),(pc,4),(tb,4),(ug,9)]
abbrev Hy:=[(ir,6),(nd,6),(oc,6),(th,7),(s5,7),(tv,4),(ti,4),(pc,4),(tb,4),(od,5),(uk,5),(s7,5)]
abbrev Ij:=[(ir,6),(nd,6),(oc,6),(th,7),(s5,7),(tv,4),(ti,4),(pc,4),(tb,4),(204850,5)]
abbrev Ik:=[(ir,6),(nd,6),(oc,6),(th,7),(s5,7),(tv,4),(ti,4),(pc,4),(tb,4)]
abbrev Cf:List (ℕ×ℕ):=[]
abbrev Ch:=[(io,5),(9318435,4),(iy,4)]
abbrev Ci:=[(sh,5),(lq,6),(fw,6),(rk,7),(iy,4),(io,5),(13578291,7)]
abbrev Hj:=[(lq,6),(jy,6),(fw,6),(gn,6),(nr,7),(ib,7),(tv,4),(pc,4),(px,5),(ib,8)]
abbrev Hx:=[(lq,6),(jy,6),(fw,6),(gn,6),(nr,7),(ib,7),(tv,4),(pc,4),(px,5),(70737,5),(74898,5),(ms,5)]
abbrev Il:=[(lq,6),(jy,6),(fw,6),(gn,6),(nr,7),(ib,7),(tv,4),(pc,4),(px,5),(sn,9)]
abbrev Im:=[(lq,6),(jy,6),(fw,6),(gn,6),(nr,7),(ib,7),(tv,4),(pc,4),(px,5)]
abbrev Cj:=[(fs,6)]
abbrev Ck:=[(su,9),(pv,9),(ek,9),(74898,5),(ms,5),(199728,5),(fw,6),(uu,7),(nr,7),(ib,7)]
abbrev Cm:=[(tp,5),(sw,5)]
abbrev Cn:=[(lz,9),(xn,7),(ir,7),(xh,5),(74898,5),(wz,7)]
abbrev Co:=[(lz,9),(kx,7),(116508,7),(201327372,5),(83906565,5),(83886405,5),(114716,5),(sk,5),(1820,4)]
abbrev Cp:=[(jg,10),(sc,10)]
abbrev Cq:=[(ky,7),(nh,6),(oc,6),(ry,6)]
abbrev Cr:=[(wq,9),(s2,9),(gy,9),(td,6),(ky,6),(kb,6),(gx,6),(wz,7)]
abbrev Cs:=[(sj,11)]
abbrev Ct:=[(ku,9),(je,9)]
abbrev Cu:=[(3185,5),(sv,6),(vz,4)]
abbrev Hb:=[(gb,7),(tn,5),(tp,5),(se,5),(sw,5),(o2,5),(uj,5),(ss,5),(nv,7),(vk,7),(vo,8)]
abbrev Hc:=[(gb,7),(tn,5),(tp,5),(se,5),(sw,5),(o2,5),(uj,5),(ss,5),(nv,7),(vk,7)]
abbrev Cv:=[(ff,10),(iw,10)]
abbrev Cw:=[(vl,8)]
abbrev Cx:=[(o6,9)]
abbrev Cy:=[(ms,5),(lj,5),(54525952050,6)]
abbrev Cz:=[(o6,9)]
abbrev Da:=[(km,8)]
abbrev Db:=[(ns,5),(nt,5),(mu,5),(mg,5),(jb,5),(30534649600,7),(22900987200,7)]
abbrev Dc:=[(jj,10),(iw,10)]
abbrev Dd:=ca
abbrev De:=[(ku,9)]
abbrev Df:=ca
abbrev Dg:=[(td,7),(ip,7),(ol,7),(jw,7),(60144225792,7),(gx,7)]
abbrev Dh:=[(it,10)]
abbrev Di:=[(je,9)]
abbrev Dj:=[(nc,7),(fs,7),(ww,4),(pg,4),(jq,4)]
abbrev Dk:=[(nh,6)]
abbrev Dl:=[(nc,6),(fs,6),(ww,4),(pg,4),(jq,4)]
abbrev Dm:=[(jq,4)]
abbrev Dn:=[(kb,7),(gx,7),(s6,8),(s8,5),(3250,5),(851968000,5),(9177280,5),(13110400,5),(3185,5),(tz,5),(nh,6),(oc,6),(ry,6),(tg,7),(r0,4),(jq,4),(834931825,7),(822083633,4),(579340450,5),(596377600,4)]
abbrev Do:=[(gy,10)]
abbrev Hq:=[(ky,6),(kb,6),(gb,6),(ia,6),(os,6),(ld,6),(mm,7),(jt,7),(s3,7),(oe,4),(r0,4),(iy,4),(kb,7),(ou,5),(oz,5)]
abbrev If:=[(ky,6),(kb,6),(gb,6),(ia,6),(os,6),(ld,6),(mm,7),(jt,7),(s3,7),(oe,4),(r0,4),(iy,4),(ld,7)]
abbrev In:=[(ky,6),(kb,6),(gb,6),(ia,6),(os,6),(ld,6),(mm,7),(jt,7),(s3,7),(oe,4),(r0,4),(iy,4),(gb,7),(ky,7)]
abbrev Io:=[(ky,6),(kb,6),(gb,6),(ia,6),(os,6),(ld,6),(mm,7),(jt,7),(s3,7),(oe,4),(r0,4),(iy,4)]
abbrev Dp:=[(jj,9),(iw,9),(en,9),(it,9),(fr,9),(td,6),(939527736,6),(ip,6),(ol,6),(ue,6),(jw,6),(ky,6),(kb,6),(gx,6),(gb,6),(nh,6),(ia,6),(oc,6),(os,6),(rc,7),(mm,7),(s6,7),(sq,5),(45097159338,5)]
abbrev Dq:=[(vw,9),(ng,10),(oj,11),(ep,11),(tm,11),(ef,12)]
abbrev Dr:=[(nz,7),(158118,7),(sg,7),(ul,7),(sf,7),(9963904,5)]
abbrev Ds:=[(kg,9),(224694,9),(220533,9),(kf,9),(ub,10),(nz,7),(fs,7),(9963904,5),(uk,5),(3185,5)]
abbrev Dt:=[(wq,9)]
abbrev Du:=[(np,9)]
abbrev Dv:=[(tn,5),(og,5),(tp,5),(ir,6),(ts,6)]
abbrev Dw:=[(357912576,6),(r6,6),(rx,6),(nc,6)]
abbrev Dx:=[(vi,8),(nq,6),(lq,6),(ts,6),(nr,7),(18253680657,4)]
abbrev Dy:=[(ff,10),(ll,7),(jg,9),(vh,9),(og,5),(kn,5)]
abbrev Dz:=[(iz,10),(gb,7),(jg,9),(lk,9),(tn,5),(ir,6),(ff,10)]
abbrev Ea:=[(lz,9),(np,9)]
abbrev Eb:=[(jg,10)]
abbrev Ec:=[(iz,10)]
abbrev Ed:=ca
abbrev Ee:=ca
abbrev Ef:=[(np,9)]
abbrev Eg:=cg
abbrev Eh:=cg
abbrev Ei:=cg
abbrev Ej:=[(pj,5),(9586944,5),(mj,5),(ix,5),(sf,7)]
abbrev Ek:=[(61083749888,9)]
abbrev Em:=[(uq,6),(jv,6),(va,6)]
abbrev En:=[(je,8),(gi,8),(lg,5),(fb,5),(va,6),(uq,6),(jv,6)]
abbrev Eo:=[(iz,10)]
abbrev Ep:=[(vi,8),(ka,8),(vh,9),(lk,9),(iz,9),(419532825,6),(xn,6),(ts,6),(vj,6),(ip,6),(ll,6),(nq,6),(ir,6),(gb,6),(lq,6),(lp,6),(419534400,5),(436315776,4),(xf,4)]
abbrev Eq:=[(939757112,9),(ug,9),(jj,10),(tc,10),(ng,10),(la,10),(ej,11),(oj,11),(ep,11)]
abbrev Er:=[(s9,9),(ld,7),(gv,5),(lg,5),(fb,5),(ot,6),(gn,6),(18543280128,4),(18258138176,5)]
abbrev Es:=[(954437120,9),(ku,9),(je,9),(s9,9),(wi,10),(15711936,10),(s2,10),(sd,10),(gy,10),(6923904,7),(xe,7),(988520506,9),(su,9),(409042944,5),(408946176,5),(579338274,5),(8915106,5),(5058560,5),(4527168,5),(852172800,6),(sg,6),(wt,6)]
abbrev Et:=[(419432025,8),(vl,8),(vo,8),(gb,7),(ip,7)]
abbrev Eu:=[(ow,7),(et,7),(vb,5),(tr,5),(rt,5),(47244820480,5),(fm,5),(ix,5)]
abbrev Ev:=[(ox,9),(sp,9),(jm,9),(te,10),(rf,10),(xi,7),(647495718,7),(kv,7),(kp,7),(tw,5),(oz,5),(kw,5),(ve,5),(85196805,5),(613416996,5)]
abbrev Ew:=[(ee,11)]
abbrev Ex:=[(85197120,5),(pj,5)]
abbrev Ey:=[(pm,8)]
abbrev Ez:=[(pf,8)]
abbrev Ho:=[(lf,7),(gn,7),(og,5),(se,5),(jf,5),(o2,5),(tr,5),(od,5),(ic,5),(gv,5),(nq,6),(gi,9)]
abbrev Ib:=[(lf,7),(gn,7),(og,5),(se,5),(jf,5),(o2,5),(tr,5),(od,5),(ic,5),(gv,5),(nq,6),(np,9)]
abbrev Ic:=[(lf,7),(gn,7),(og,5),(se,5),(jf,5),(o2,5),(tr,5),(od,5),(ic,5),(gv,5),(nq,6)]
abbrev Fa:=[(iq,9),(654471207,9),(rg,9),(sp,9),(ee,10),(lp,7),(lf,7),(ss,5)]
abbrev Fb:=[(mg,5),(jx,5),(gw,5)]
abbrev Fc:List (ℕ×ℕ):=[]
abbrev Fd:=[(ou,5),(oz,5),(36516134946,4),(lg,5)]
abbrev Fe:=[(ix,5)]
abbrev Ff:=[(fw,8),(ga,8),(iq,9),(mx,7),(jo,7)]
abbrev Fg:=[(nl,5),(mj,5),(11537152,5)]
abbrev Fh:=[(lq,6),(vm,5)]
abbrev Fi:=[(lp,8),(rg,9),(55616471091,9),(ut,9),(fy,9),(gv,5),(nm,6),(lm,7)]
abbrev Fj:=[(fs,7),(ix,5),(fb,5)]
abbrev Fk:=[(gb,7),(kx,7),(jo,7),(iq,8),(ka,8),(vn,5),(sk,5),(o4,5)]
abbrev Fl:List (ℕ×ℕ):=[]
abbrev Fm:=[(oy,6),(wx,5),(sq,5),(io,5)]
abbrev He:=[(kv,7),(li,8),(wv,5),(lj,5),(kw,5),(mo,5),(ic,5),(kd,5),(fm,5),(vd,5),(gw,5),(mx,6),(f0,7),(sp,9)]
abbrev Hf:=[(kv,7),(li,8),(wv,5),(lj,5),(kw,5),(mo,5),(ic,5),(kd,5),(fm,5),(vd,5),(gw,5),(mx,6),(f0,7)]
abbrev Fn:=[(kk,9),(749912064,7),(sf,7),(766774080,8)]
abbrev Fo:=[(fy,9),(ja,10),(ez,10),(ee,10),(kp,7),(gb,7),(kx,7),(fw,7),(jo,7),(uj,5),(vn,5),(352321557,5),(sk,5),(o4,5),(gv,5),(nm,6)]
abbrev Fp:=[(km,8)]
abbrev Fq:=[(221512512,8),(jl,8),(ov,9),(mj,5)]
abbrev Fr:=[(wr,9),(988520448,9),(jm,9),(460064475,10),(iw,10),(kb,7),(xi,7),(lh,12)]
abbrev Fs:=[(187478720,9),(uh,9),(11184768,7),(596520960,7),(174720,5),(kw,5),(sg,6),(xl,4),(wt,6),(579477504,4),(tw,5),(2663040,5)]
abbrev Ft:=[(il,9),(sf,7),(pj,5),(mi,5),(r6,6)]
abbrev Hd:=[(ni,8),(s8,5),(lj,5),(kw,5),(s7,5),(mo,5),(ic,5),(ou,5),(nd,6),(fw,6),(f0,7),(ve,5)]
abbrev Hu:=[(ni,8),(s8,5),(lj,5),(kw,5),(s7,5),(mo,5),(ic,5),(ou,5),(nd,6),(fw,6),(f0,7),(gv,5)]
abbrev Hv:=[(ni,8),(s8,5),(lj,5),(kw,5),(s7,5),(mo,5),(ic,5),(ou,5),(nd,6),(fw,6),(f0,7)]
abbrev Fu:=[(44711451200,9)]
abbrev Fv:=[(ka,8),(ni,8),(lp,6),(ir,6),(lf,6),(fw,6),(nd,6),(oy,6),(gb,6),(f0,7),(io,5),(wx,5),(sq,5)]
abbrev Fw:=[(gv,5),(ln,5),(jo,6),(lf,6)]
abbrev Hg:=[(kk,8),(ns,5),(nt,5),(mu,5),(nl,5),(mg,5),(jx,5),(gw,5),(ix,5),(rt,5),(kd,5),(ov,9)]
abbrev Hw:=[(kk,8),(ns,5),(nt,5),(mu,5),(nl,5),(mg,5),(jx,5),(gw,5),(ix,5),(rt,5),(kd,5),(o6,9)]
abbrev Ii:=[(kk,8),(ns,5),(nt,5),(mu,5),(nl,5),(mg,5),(jx,5),(gw,5),(ix,5),(rt,5),(kd,5),(ga,8)]
abbrev Ip:=[(kk,8),(ns,5),(nt,5),(mu,5),(nl,5),(mg,5),(jx,5),(gw,5),(ix,5),(rt,5),(kd,5),(uy,9)]
abbrev Iq:=[(kk,8),(ns,5),(nt,5),(mu,5),(nl,5),(mg,5),(jx,5),(gw,5),(ix,5),(rt,5),(kd,5)]
abbrev Gb:=[(ga,8),(jo,7),(ln,5),(jx,5),(mg,5),(gw,5),(o4,4),(fm,5)]
abbrev Gc:=[(jm,10)]
abbrev Hp:=[(rb,9),(jm,9),(so,10),(gj,10),(ui,10),(lx,10),(iv,10),(eu,10),(fg,10),(jl,7),(mh,7),(tu,8),(pk,8),(kf,8),(jk,8),(gj,11)]
abbrev Id:=[(rb,9),(jm,9),(so,10),(gj,10),(ui,10),(lx,10),(iv,10),(eu,10),(fg,10),(jl,7),(mh,7),(tu,8),(pk,8),(kf,8),(jk,8),(nf,12)]
abbrev Ie:=[(rb,9),(jm,9),(so,10),(gj,10),(ui,10),(lx,10),(iv,10),(eu,10),(fg,10),(jl,7),(mh,7),(tu,8),(pk,8),(kf,8),(jk,8)]
abbrev Fx:=[(ow,7),(44034333248,8),(60144455168,8),(vb,5),(tr,5),(44023582720,5),(tz,5),(xm,5),(fb,5),(ot,6),(gn,6)]
abbrev Fy:=[(uz,9)]
abbrev Fz:=[(kk,9),(uy,9),(mt,10),(rd,10),(iz,10),(rv,10)]
abbrev Ga:=[(16357786575,11)]
abbrev Gk:=[(ka,8),(kp,6),(kx,6),(jo,6),(iq,7),(lm,7),(5452595205,4),(vm,5)]
abbrev Gd:=[(um,9),(fy,9),(kz,10),(ra,10),(iw,10),(eu,10),(ek,10),(ja,9),(vg,9)]
abbrev Ge:=[(ku,9),(re,9),(ox,9),(kz,10),(sd,10),(46892497600,10),(ek,10),(fr,9),(it,9)]
abbrev Gf:=[(956534841,9),(je,9),(15179328,9),(kz,10),(ek,10),(wy,11),(gb,6),(6555200,5)]
abbrev Gg:=[(922972215,10)]
abbrev Gh:=[(wr,9),(ee,10)]
abbrev Hn:=[(nc,7),(pw,8),(ic,5),(kd,5),(fm,5),(mi,5),(uf,5),(gw,5),(lg,5),(r6,6),(rx,6),(ot,6),(me,8),(fy,9)]
abbrev Hz:=[(nc,7),(pw,8),(ic,5),(kd,5),(fm,5),(mi,5),(uf,5),(gw,5),(lg,5),(r6,6),(rx,6),(ot,6),(me,8),(jm,9)]
abbrev Ia:=[(nc,7),(pw,8),(ic,5),(kd,5),(fm,5),(mi,5),(uf,5),(gw,5),(lg,5),(r6,6),(rx,6),(ot,6),(me,8)]
abbrev Gi:=[(ee,10),(pp,10)]
abbrev Gj:=[(fy,9),(ee,10)]
abbrev Hr:=[(kv,6),(kp,6),(oy,6),(mx,6),(nm,6),(ga,6),(iq,7),(f0,7),(li,7),(io,5),(iq,8)]
abbrev Ig:=[(kv,6),(kp,6),(oy,6),(mx,6),(nm,6),(ga,6),(iq,7),(f0,7),(li,7),(io,5),(li,8)]
abbrev Ih:=[(kv,6),(kp,6),(oy,6),(mx,6),(nm,6),(ga,6),(iq,7),(f0,7),(li,7),(io,5)]
abbrev Gl:=[(ee,10),(889409589,8),(ja,9),(ez,9),(kv,6),(kx,6),(mx,6),(nm,6),(ga,6),(872628276,6),(sl,7)]
abbrev Gm:=[(241338,9),(la,10)]
abbrev Gn:=[(uz,9),(sn,9)]
abbrev Go:=[(gz,10),(la,10)]
abbrev Gp:=[(um,9),(ek,10)]
abbrev Gq:=[(gz,10),(uo,8),(lk,9),(ek,9),(ts,6),(nq,6),(ow,6),(jy,6),(fw,6),(gn,6),(61203287673,7)]
abbrev Gr:=[(630610240,8),(lv,8),(ry,6),(fs,6),(357913920,7),(lw,7)]
abbrev Gs:=[(pw,8),(lv,8),(mh,6),(jo,6),(jk,7),(me,7)]
abbrev Gt:=[(426086400,6),(ue,6),(6657600,6),(14913024,6),(rx,6),(ry,6),(wu,7),(956538432,7)]
abbrev Gu:=[(lk,9),(vg,9)]
abbrev Gv:=[(620910949,8),(f6,9)]
abbrev Gw:=[(973319866,9),(wp,9)]
abbrev Hs:=[(ek,9),(ul,6),(et,6),(lm,7),(sl,7),(ur,7),(ek,10)]
abbrev Ht:=[(ek,9),(ul,6),(et,6),(lm,7),(sl,7),(ur,7)]
abbrev Gx:=[(su,9),(nz,6),(ul,6),(fs,6),(6123543,7),(ie,4),(5591061,5)]
abbrev Gy:=[(su,9),(ek,9)]
abbrev Gz:=[(jp,9),(fl,9)]
abbrev Ha:=[(tc,10),(lx,10),(wy,11),(ej,11),(md,11),(ei,11),(64340865083,11),(fj,11),(ef,12),(249660,8),(r4,8),(lv,8),(ra,9),(jj,9),(iz,9),(mt,9),(1006882620,9),(ng,9),(la,9),(988524160,9),(1022611200,9),(62174760960,9),(kl,9),(rv,9),(869219520,9),(889412981,9),(jp,9),(64424759100,9),(62292471424,9),(64440487680,9),(55630049280,9),(pp,9),(fl,9),(wp,9),(ru,9),(49392315310,9),(ez,9),(12250030,9),(ux,9),(it,9),(te,9),(rf,9),(fr,9),(528347167,10),(8255455,10),(33806217247,10),(mq,10),(1005563963,10),(15711995,10),(1040445374,10),(ob,10),(sy,10),(67612434494,10),(iu,10),(1056694334,10),(ke,10),(oj,10),(ep,10),(65431392060,10),(td,6),(fs,6),(ia,6),(jw,6),(ky,6),(me,7),(nz,6),(fa,10),(51266718703,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d8:((((((H [(27,21),(9,15),(33,9),(1,21),(25,19),(7,13),(31,13),(0,27),(18,25),(24,25),(12,31),(6,13),(30,7),(2,9),(20,6),(26,7),(32,8),(4,15),(22,12),(28,13),(16,32),(10,16),(34,14),(5,33),(23,30),(29,31),(17,32),(11,34),(35,32)] ln fb J J)&&(H aw io jb cx ct))&&((H [(1,3),(19,21),(25,33),(13,15),(7,27),(31,9),(0,1),(18,19),(24,31),(12,13),(6,25),(30,7),(8,26),(32,8),(10,28),(34,10),(11,29),(35,11)] 45097331370 f0 di cx)&&(H bd nz fs ch ch)))&&(((H ce gx nz ch ch)&&(H au 13315200 fs ch ch))&&((H bR sr sv ch ch)&&(H [(34,35),(33,34),(32,33),(28,29),(27,28),(26,27),(22,23),(21,22),(20,21),(16,17),(15,16),(14,15),(9,11),(8,10),(5,8),(4,11),(3,10),(2,9),(1,7),(0,6)] 3640 1820 J J))))&&((((H [(16,15),(12,15),(17,13),(34,33),(30,33),(35,31),(28,27),(24,28),(22,21),(18,22),(2,26),(3,28),(4,24),(0,27),(1,29),(5,25),(8,20),(9,22),(10,18),(6,21),(7,23),(11,19)] oe 3640 J J)&&(H [(33,35),(30,35),(2,33),(3,5),(14,30),(17,0),(15,5),(12,5),(16,4),(13,1),(20,35),(23,5),(21,17),(18,23),(22,4),(19,1),(26,34),(29,4),(27,16),(24,22),(8,31),(11,1),(9,13),(6,19),(10,25)] jq oe J J))&&((H [(27,21),(15,27),(9,15),(25,19),(13,25),(7,13),(0,1),(18,19),(24,25),(12,13),(6,7),(30,31),(2,1),(20,25),(26,13),(14,7),(8,19),(32,31),(4,1),(22,13),(28,7),(16,19),(10,25),(34,31),(5,1),(23,7),(29,19),(17,25),(11,13),(35,31)] xl jq J J)&&(H [(27,3),(9,21),(25,1),(7,19),(24,0),(6,18),(26,2),(8,20),(5,28),(23,10),(29,4),(17,16),(11,22),(35,34)] vz jq J J)))&&(((H [(21,3),(27,3),(15,3),(0,13),(18,1),(24,19),(12,25),(6,7),(30,31),(2,25),(20,13),(26,1),(14,19),(8,7),(32,31),(4,19),(22,25),(28,13),(16,1),(10,7),(34,31),(23,5),(29,5),(17,5)] 3250 jc ch ch)&&(H au uk jc ch ch))&&((H [(25,7),(28,10),(27,9),(29,11),(26,8),(24,6)] 199728 kc ci ci)&&(dj.all (fun a=>ch.contains a))))))&&(((((dj.all (fun a=>ci.contains a))&&(ch.all (fun a=>a==63||dj.contains a)))&&(([63].all (fun r=>(63::[]).contains r))&&(H [(24,12),(18,24),(27,15),(21,15),(16,27),(34,33),(28,21),(22,15),(4,9),(10,3),(13,24),(31,30),(25,18),(19,12),(1,6),(7,0),(14,22),(32,34),(26,16),(20,28),(2,4),(8,10),(17,28),(35,34),(29,22),(23,16),(5,10),(11,4)] lz kg cn ch)))&&(((H [(35,29),(23,11),(17,23),(5,29),(9,29),(27,23),(33,11),(21,5),(15,35),(3,17),(6,21),(24,3),(30,27),(18,15),(12,9),(0,33),(25,7),(31,7),(19,31),(13,31),(1,13),(10,27),(28,21),(34,9),(22,3),(16,33),(4,15),(26,8),(32,8),(20,32),(14,32),(2,14)] 61083975680 lz cr cn)&&(H [(18,24),(6,0),(2,18),(14,12),(26,6),(20,18),(8,30),(32,0),(4,14),(28,4),(22,12),(10,4),(34,4),(5,8),(17,10),(29,2),(23,6),(11,2),(35,32),(1,32),(13,34),(25,35),(19,30),(7,2),(31,2),(3,2),(15,4),(27,5),(21,0),(9,1),(33,3)] vw 61083975680 ci cr))&&((H bv 241338 vw ci ci)&&(H [(18,24),(15,30),(21,27),(16,24),(34,27),(22,28),(13,0),(31,3),(25,4),(19,4),(14,18),(32,21),(26,22),(20,22),(2,19),(8,10),(17,6),(35,9),(29,8),(23,10),(5,7)] gx nz cl ch))))&&((((H [(12,16),(17,15),(32,12),(30,34),(26,17),(28,35),(24,33),(29,27),(20,16),(21,28),(22,34),(18,22),(19,31),(23,33),(2,13),(3,25),(4,31),(0,19),(5,3),(8,15),(9,27),(10,33),(6,21),(7,3),(11,9)] ip gx cr cl)&&(H [(20,14),(8,14),(22,16),(10,16),(24,29),(12,11),(18,17),(30,35),(6,23),(0,5),(25,29),(13,23),(19,11),(31,35),(7,17),(1,5),(21,15),(9,15)] pm ip cr cr))&&((H [(21,3),(27,3),(15,3),(9,15),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(0,15),(18,3),(24,21),(12,9),(6,27),(30,33),(2,9),(20,15),(26,3),(14,27),(8,21),(32,33),(4,27),(22,9),(28,15),(16,21),(10,3),(34,33),(5,21),(23,27),(29,9),(17,3),(11,15),(35,33)] 229432 jc cr ch)&&(H [(25,7),(28,10),(27,9),(29,8),(26,6),(24,11),(13,7),(16,10),(15,9),(17,6),(14,11),(12,8),(32,35),(30,32),(20,23),(18,20),(2,5),(0,2)] 70737 kc ci ci)))&&(((H [(32,33),(31,34),(30,33),(29,32),(26,27),(25,28),(23,30),(22,28),(21,24),(20,27),(19,25),(18,27),(17,34),(15,28),(14,22),(13,16),(12,25),(11,31),(10,13),(9,25),(8,19),(7,13),(6,15),(5,33),(4,9),(3,27),(2,21),(1,15),(0,3)] 1690 70737 cr ci)&&(H [(15,21),(33,9),(1,21),(13,19),(0,27),(18,25),(12,25),(30,6),(2,33),(20,7),(26,30),(14,31),(32,8),(4,9),(22,14),(28,6),(16,7),(10,8),(34,10),(5,15),(23,13),(29,12),(17,13),(11,14),(35,16)] 153920 jq J J))&&((H [(27,21),(15,27),(9,21),(25,19),(13,19),(7,25),(24,18),(12,24),(6,18),(2,1),(20,25),(26,19),(14,7),(8,13),(32,31),(28,22),(16,28),(10,22),(5,1),(23,13),(29,7),(17,25),(11,19),(35,31)] ia et J J)&&(H [(11,10),(7,10),(9,6),(17,16),(13,17),(5,4),(1,5),(28,17),(29,13),(26,14),(25,16),(24,15),(27,12),(35,34),(31,34),(33,30),(22,5),(23,1),(20,2),(19,4),(18,3),(21,0)] vj ia J J))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9:((((((H [(16,15),(12,15),(34,33),(30,33),(22,21),(18,21),(2,26),(3,28),(4,24),(0,27),(1,25),(5,29),(8,2),(9,4),(10,0),(6,3),(7,1),(11,5)] jw ia J J)&&(H [(2,20),(4,22),(5,23),(24,28),(12,16),(18,22),(30,34),(6,10),(0,4),(25,28),(13,16),(19,4),(31,34),(7,10),(1,22),(3,21)] ol jw J J))&&((H [(15,21),(13,19),(12,18),(4,2),(22,14),(28,26),(16,20),(10,8),(34,32),(17,23)] pg jq J J)&&(H [(22,21),(18,22),(19,21),(23,22),(20,21),(0,4),(1,3),(5,1),(2,0),(30,34),(31,33),(35,31),(32,30),(16,15),(12,16),(13,15),(17,16),(14,15),(27,0),(28,1),(24,5),(25,2),(29,4),(26,3),(9,30),(10,31),(6,35),(7,32),(11,34),(8,33)] 25769902104 pg J J)))&&(((H [(16,15),(13,15),(32,16),(34,33),(26,12),(27,30),(28,27),(25,27),(20,17),(21,35),(22,21),(18,29),(19,21),(2,15),(3,33),(4,31),(0,27),(1,3),(5,21),(8,13),(9,31),(10,1),(6,25),(7,1),(11,19)] 10740040320 3640 J J)&&(H [(5,35),(16,29),(4,34),(12,35),(24,34),(0,30),(14,5),(26,4),(32,0),(8,6),(20,18),(2,0),(13,23),(25,22),(31,20),(1,18),(15,11),(27,10),(33,8),(21,7),(3,6)] 3670912 10740040320 J J))&&((H [(32,30),(31,35),(12,32),(17,32),(16,31),(15,33),(14,35),(13,34),(0,14),(5,34),(4,31),(3,33),(2,32),(1,2),(18,16),(23,1),(22,1),(21,3),(20,34),(19,4),(24,13),(29,19),(28,1),(27,3),(26,31),(25,1),(6,15),(11,21),(10,27),(8,33),(7,3)] 25769805336 3670912 J J)&&(di.all (fun a=>ci.contains a)))))&&((((di.all (fun a=>cr.contains a))&&(d6 gz 10 14 di))&&((H [(1,3),(19,21),(25,27),(13,33),(7,15),(31,9),(0,3),(18,21),(24,27),(12,15),(6,9),(30,33),(2,3),(20,21),(26,27),(14,9),(8,33),(32,15),(4,0),(22,18),(28,24),(16,6),(10,30),(34,12),(5,2),(23,20),(29,26),(17,8),(11,32),(35,14)] mu jc ck ch)&&(ct.all (fun a=>ck.contains a))))&&(((H [(2,24),(14,18),(26,6),(20,30),(8,0),(32,12),(4,24),(16,18),(28,6),(22,30),(10,0),(34,12),(5,26),(17,20),(29,8),(23,32),(11,2),(35,14),(1,10),(13,34),(25,4),(19,16),(7,28),(31,22),(3,28),(15,22),(27,10),(21,34),(9,4),(33,16)] sr km cx ct)&&(H [(9,27),(10,28),(6,24),(7,25),(11,29),(8,26)] 839065650 sr cx cx))&&((H [(32,14),(33,15),(34,17),(30,16),(31,13),(35,12),(20,14),(21,15),(22,12),(18,17),(19,13),(23,16),(2,26),(3,27),(4,24),(0,29),(1,25),(5,28),(8,2),(9,3),(10,0),(6,5),(7,1),(11,4)] ir gx ci cl)&&(H [(34,35),(33,35),(32,35),(28,29),(27,28),(26,27),(23,27),(22,26),(21,29),(20,28),(19,25),(18,24),(17,28),(16,27),(15,26),(14,29),(13,25),(12,24),(9,11),(8,10),(5,10),(4,9),(3,8),(2,11),(1,7),(0,6)] jf sk cl ci)))))&&(((((H [(35,32),(2,35),(5,33),(3,35),(0,34),(4,31),(1,30),(14,0),(17,30),(15,31),(16,12),(20,1),(23,31),(21,34),(18,16),(22,13),(19,16),(26,4),(29,34),(27,17),(24,22),(28,16),(25,28),(8,5),(11,35),(9,11),(6,23),(10,17),(7,29)] fb jf ch cl)&&(H [(21,3),(9,15),(0,19),(18,1),(24,25),(12,7),(6,13),(30,31),(2,1),(20,19),(26,25),(14,13),(8,7),(32,31),(22,4),(10,16),(5,19),(23,1),(29,25),(17,7),(11,13),(35,31)] ms fb cq ch))&&((H bf xh kc ci ci)&&(H [(15,27),(33,15),(1,27),(13,25),(0,15),(18,19),(24,31),(12,13),(6,7),(30,12),(2,33),(20,18),(26,30),(14,31),(8,6),(32,30),(4,9),(28,8),(16,7),(34,6),(5,21),(29,20),(17,19),(11,22),(35,18)] ie jq J J)))&&(((H bd nz fs J J)&&(H ce gx nz J J))&&((H [(17,12),(20,32),(21,33),(22,34),(18,35),(19,31),(23,30),(5,0),(8,26),(9,27),(10,28),(6,29),(7,25),(11,24)] gb gx J J)&&(cx.all (fun a=>ci.contains a)))))&&((((cx.all (fun a=>cq.contains a))&&(H [(9,7),(11,10),(25,10),(28,7),(27,28),(29,11),(26,8),(24,6),(13,11),(16,7),(15,29),(17,7),(14,8),(12,6),(31,8),(34,14),(33,26),(35,31),(19,6),(22,12),(21,24),(23,19),(20,30),(1,7),(4,13),(3,25),(5,1),(2,31),(0,19)] 204850 kc cq ci))&&((d6 ee 10 14 cx)&&(H [(15,27),(9,27),(13,25),(7,25),(0,3),(18,21),(24,9),(12,27),(6,15),(30,33),(14,26),(8,14),(16,28),(10,16),(5,1),(23,19),(29,7),(17,25),(11,13),(35,31)] ee gz de di)))&&(((d6 ee 10 14 de)&&(H bx tf et ch ch))&&((H [(27,21),(15,27),(33,27),(25,19),(13,25),(31,25),(24,18),(12,18),(30,12),(2,0),(20,30),(26,12),(14,24),(8,6),(32,18),(4,0),(22,12),(28,18),(16,30),(10,6),(34,24),(29,23),(17,29),(35,29)] od fb ch ch)&&(H [(27,21),(15,27),(9,27),(33,27),(25,19),(13,25),(7,25),(31,25),(24,18),(12,24),(6,18),(30,12),(2,0),(20,6),(26,12),(14,30),(8,24),(32,18),(4,0),(22,12),(28,18),(16,6),(10,30),(34,24),(29,23),(17,29),(11,29),(35,29)] ic fb ch ch))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma a9:((((((H [(9,27),(33,27),(7,25),(31,25),(6,24),(30,6),(2,0),(20,18),(26,6),(14,12),(8,30),(32,24),(10,28),(34,28),(11,29),(35,29)] kd fm ch ch)&&(H [(27,21),(15,27),(9,27),(25,19),(13,25),(7,25),(24,18),(12,24),(6,24),(14,26),(8,20),(4,2),(22,14),(28,20),(16,8),(10,26),(34,32),(29,23),(17,29),(11,29)] gw fb ch ch))&&((H [(27,21),(15,27),(25,19),(13,25),(24,18),(12,24),(26,20),(14,20),(4,2),(22,14),(28,20),(16,26),(10,8),(34,32),(29,23),(17,29)] ix fb ch ch)&&(H [(27,21),(15,27),(9,27),(1,21),(25,19),(7,13),(0,15),(18,25),(24,13),(12,25),(6,7),(30,31),(2,9),(20,6),(26,7),(14,25),(8,25),(32,31),(4,27),(22,24),(28,25),(16,26),(10,28),(34,31),(5,33),(23,30),(29,31),(17,32),(11,34)] gv fb J J)))&&(((H [(21,3),(27,3),(15,3),(9,3),(19,1),(25,1),(13,1),(7,1),(18,0),(24,0),(12,0),(6,0),(20,2),(26,2),(14,20),(8,26),(4,26),(22,14),(28,8),(16,2),(10,20),(34,32),(5,20),(23,26),(29,14),(17,8),(11,2),(35,32)] 39728599077 jv ck ch)&&(H [(33,27),(21,9),(15,33),(3,9),(6,5),(24,35),(30,17),(18,11),(12,29),(0,23),(31,25),(19,7),(13,31),(1,7),(34,28),(22,10),(16,34),(4,10),(8,23),(26,17),(32,29),(20,5),(14,35),(2,11)] 40349206848 39728599077 ch ck))&&((H [(15,21),(9,27),(25,19),(13,25),(7,13),(0,3),(18,27),(24,15),(12,9),(6,21),(30,33),(2,1),(20,13),(26,7),(14,19),(8,25),(32,31),(28,22),(16,22),(10,22),(5,1),(23,25),(29,13),(17,7),(11,19),(35,31)] re il cq ch)&&(H [(13,14),(25,26),(31,32),(7,8),(19,20),(1,2)] rb re ck cq))))&&((((H [(27,21),(15,27),(9,21),(25,19),(13,25),(7,19),(24,18),(12,24),(6,18),(26,20),(8,14),(28,22),(16,28),(10,22),(5,2),(23,14),(29,8),(17,26),(11,20),(35,32)] mh et ck ch)&&(H [(9,27),(1,21),(7,25),(0,15),(18,13),(6,24),(2,27),(20,25),(14,24),(8,26),(4,9),(22,7),(28,8),(16,6),(10,8),(34,32),(5,33),(23,31),(29,34),(17,30),(11,32)] 5452595520 jc cp ch))&&((H [(15,27),(13,25),(12,24),(16,28),(5,2),(23,20),(29,14),(17,26),(11,8),(35,32)] jx fm ck ch)&&(H [(9,21),(7,19),(6,18),(8,20),(4,2),(22,20),(28,26),(16,14),(10,8),(34,32),(5,2),(23,8),(29,26),(17,14),(11,20),(35,32)] mj fb ck ch)))&&(((H [(3,18),(4,21),(0,22),(1,23),(5,19),(2,20),(33,22),(34,18),(30,21),(31,19),(35,23),(32,20),(15,18),(16,21),(12,22),(13,19),(17,23),(14,20),(27,16),(28,12),(24,15),(25,17),(29,13),(26,14),(9,22),(10,18),(6,21),(7,23),(11,19),(8,20)] 6922240 jf co cl)&&(H [(11,10),(16,8),(17,11),(14,17),(13,9),(12,7),(15,6),(4,15),(5,7),(2,13),(0,1),(28,2),(29,6),(26,12),(25,3),(24,0),(27,24),(34,26),(35,9),(32,15),(31,27),(30,3),(33,27),(22,14),(23,8),(20,14),(19,32),(18,2),(21,26)] mi 6922240 ck co))&&((cu.all (fun a=>ck.contains a))&&(cu.all (fun a=>cp.contains a))))))&&(((((H [(27,3),(1,27),(19,33),(25,27),(13,15),(7,9),(31,21),(0,7),(24,9),(30,18),(2,19),(26,21),(8,18),(32,20),(4,31),(22,32),(28,33),(16,14),(10,30),(34,32),(5,13),(23,16),(29,15),(11,12),(35,14)] 7722816 jn cw cu)&&(H [(34,30),(31,33),(12,35),(16,35),(14,16),(13,15),(0,32),(5,16),(4,34),(3,31),(2,4),(1,33),(18,3),(23,13),(22,31),(20,1),(19,21),(24,20),(29,15),(28,33),(27,21),(26,3),(25,27),(6,2),(11,14),(10,32),(9,20),(8,2),(7,26)] 3195648 jf ck cl))&&((H [(27,21),(15,21),(9,21),(25,19),(13,19),(7,19),(12,18),(6,24),(14,20),(8,26),(4,0),(22,24),(28,12),(16,6),(10,18),(34,30),(5,2),(23,26),(29,14),(17,8),(11,20),(35,32)] pj jc ck ch)&&(H [(15,21),(9,27),(1,3),(19,27),(25,15),(13,9),(7,21),(31,33),(0,3),(18,9),(24,21),(12,27),(6,15),(30,33),(2,3),(20,27),(26,15),(14,9),(8,21),(32,33),(4,0),(22,24),(28,12),(16,6),(10,18),(34,30),(5,2),(23,26),(29,14),(17,8),(11,20),(35,32)] 3408704 jc ck ch)))&&(((H [(1,3),(19,9),(25,27),(13,15),(7,21),(31,33),(0,3),(18,21),(24,27),(12,15),(6,9),(30,33),(2,3),(20,9),(26,27),(14,15),(8,21),(32,33),(4,2),(22,20),(28,26),(16,14),(10,8),(34,32),(5,2),(23,8),(29,26),(17,14),(11,20),(35,32)] 11537152 ie ck ch)&&(H [(6,0),(2,30),(14,18),(8,24),(32,26),(4,12),(16,6),(28,18),(22,30),(10,6),(34,8),(5,16),(17,16),(29,22),(23,34),(11,12),(35,14),(1,23),(13,22),(25,32),(19,32),(7,18),(31,20),(3,35),(15,34),(27,31),(21,32),(9,30),(33,32)] 9850880 o0 cw cz))&&((cw.all (fun a=>ck.contains a))&&(H an jl et ck ch))))&&((((H [(27,21),(15,21),(9,21),(25,19),(13,19),(7,19),(24,18),(12,18),(6,18),(26,20),(14,26),(8,14),(4,2),(22,14),(28,8),(16,20),(10,26),(34,32),(5,2),(23,26),(29,14),(17,8),(11,20),(35,32)] vc jv ck ch)&&(H [(33,21),(1,27),(31,19),(0,9),(24,7),(30,18),(2,21),(26,19),(8,18),(32,20),(4,33),(22,32),(28,31),(16,14),(10,30),(34,32),(5,15),(23,16),(29,13),(11,12),(35,14)] 22554169344 oo J J))&&((H bt pk jk ck ck)&&(H [(9,3),(33,15),(1,21),(13,21),(7,21),(31,7),(0,27),(18,25),(12,27),(6,27),(30,6),(2,15),(20,7),(26,6),(14,33),(8,9),(32,8),(4,14),(22,31),(28,30),(16,32),(10,33),(34,32),(5,16),(23,13),(29,12),(17,16),(11,15),(35,14)] 15974400 rm cw cz)))&&(((H [(15,21),(9,27),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(0,3),(18,15),(24,9),(12,21),(6,27),(30,33),(2,3),(20,21),(26,27),(14,15),(8,9),(32,33),(4,3),(22,15),(28,9),(16,21),(10,27),(34,33),(17,23),(11,29)] 954204160 jc ch ch)&&(H [(27,21),(15,21),(25,19),(13,19),(2,0),(20,12),(26,18),(14,24),(8,6),(32,30),(4,0),(22,24),(28,12),(16,18),(10,6),(34,30),(29,23),(17,23)] tz jc ch ch))&&((H bn sg fs J J)&&(H [(14,26),(8,20),(16,28),(10,22),(12,24),(6,18),(25,17),(13,29),(19,11),(31,35),(7,23),(1,5),(15,27),(9,21)] nh sg J J))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e1:((((((H [(31,34),(1,4),(13,16),(19,22),(25,28),(7,10)] ry nh J J)&&(H [(30,33),(31,34),(0,3),(1,4),(12,15),(13,16),(18,21),(19,22),(8,26),(11,29),(9,24),(6,27),(10,25),(7,28)] ue nh J J))&&((H [(15,21),(9,27),(1,3),(19,9),(25,21),(13,27),(7,15),(31,33),(0,1),(18,19),(24,25),(12,13),(6,7),(30,31),(2,1),(20,7),(26,19),(14,25),(8,13),(32,31),(4,2),(22,14),(28,8),(16,20),(10,26),(34,32),(5,2),(23,8),(29,20),(17,26),(11,14),(35,32)] kf je ck ch)&&(H ah 65498505085 nf dn cw)))&&(((d6 65498505085 11 14 dn)&&(H [(31,33),(30,35),(27,29),(25,27),(24,27),(23,33),(22,34),(21,30),(20,32),(19,35),(18,31),(17,27),(16,28),(15,24),(14,26),(13,29),(12,25),(11,15),(10,16),(9,12),(8,14),(7,17),(6,13),(3,5),(1,5),(0,1)] ng mt ci ci))&&((H af jy et ch ch)&&(H [(12,35),(0,34),(5,16),(18,32),(23,14),(22,2),(24,31),(29,13),(28,1),(26,19),(6,33),(11,15),(10,3),(8,21),(7,27)] kn jf cr cl))))&&((((H [(30,12),(32,14),(34,16),(31,13),(3,5),(15,35),(27,29),(21,23),(9,11),(33,17)] vf kn ch cr)&&(H [(27,21),(15,27),(25,19),(13,19),(24,18),(12,18),(2,1),(20,13),(26,19),(14,25),(8,7),(32,31),(4,0),(22,12),(28,18),(16,24),(10,6),(34,30),(29,23),(17,29)] pc ie ch ch))&&((H af mo fm ch ch)&&(H [(21,3),(27,3),(15,3),(19,1),(25,1),(13,1),(18,0),(24,18),(12,24),(2,24),(20,12),(26,0),(14,18),(8,6),(32,30),(4,18),(22,24),(28,12),(16,0),(10,6),(34,30),(23,5),(29,5),(17,5)] 3185 jc ch ch)))&&(((H [(2,0),(20,18),(26,24),(14,12),(8,6),(32,30)] xm jc ch ch)&&(H ah uv fb ch ch))&&((H [(31,30),(35,31),(26,14),(27,15),(28,16),(24,17),(25,12),(29,13),(20,32),(21,33),(22,34),(18,31),(19,35),(23,30),(1,0),(5,0),(8,14),(9,15),(10,16),(6,13),(7,17),(11,12)] fw gx J J)&&(H [(25,7),(28,11),(27,9),(29,10),(26,8),(24,6),(17,16),(35,34),(19,7),(22,10),(21,9),(23,11),(20,8),(18,6),(1,7),(4,11),(3,9),(5,10),(2,8),(0,6)] gn fw J J)))))&&(((((H [(15,21),(13,19),(14,20),(4,0),(22,12),(28,24),(16,18),(10,6),(34,30),(17,23)] sf fs ch ch)&&(H [(27,21),(15,21),(25,19),(13,19),(24,18),(12,24),(26,20),(14,20),(4,0),(22,24),(28,12),(16,18),(10,6),(34,30),(29,23),(17,23)] pj jc ch ch))&&((H [(21,3),(9,15),(1,27),(19,1),(13,1),(7,1),(0,3),(18,15),(24,1),(12,9),(6,0),(30,33),(2,33),(20,30),(26,31),(14,30),(8,30),(4,9),(22,12),(28,7),(16,6),(10,6),(34,8),(5,15),(23,16),(29,13),(17,16),(11,12),(35,14)] sn kf cs ch)&&(dq.all (fun a=>ch.contains a))))&&(((dq.all (fun a=>cs.contains a))&&(ch.all (fun a=>a==es||dq.contains a)))&&(([es].all (fun r=>(es::[]).contains r))&&(H [(9,3),(7,1),(6,0),(8,2),(5,10),(23,22),(29,28),(17,16),(11,4),(35,34)] ek ek cn ch))))&&((((dp.all (fun a=>cn.contains a))&&(H [(19,18),(1,0),(31,30),(13,12),(25,24),(7,6)] 203889 sr de cx))&&((H [(20,26),(2,8),(29,22),(17,16),(23,28),(35,34),(11,4),(5,10),(25,18),(13,12),(19,24),(31,30),(7,0),(1,6),(21,27),(3,9)] ir sg J J)&&(H [(6,10),(31,25),(34,24),(33,27),(35,29),(32,26),(30,28),(18,22),(1,13),(4,12),(3,15),(5,17),(2,14),(0,16)] nd fw J J)))&&(((H [(13,12),(17,16),(31,30),(35,34),(20,26),(21,27),(22,29),(18,25),(19,24),(23,28),(8,2),(9,3),(10,5),(6,1),(7,0),(11,4)] oc gx J J)&&(H bx tf et J J))&&((H [(1,21),(0,15),(18,13),(2,27),(20,25),(14,24),(4,9),(22,7),(28,8),(16,6),(5,33),(23,31),(29,32),(17,30),(11,34)] ta jb J J)&&(H [(10,7),(9,10),(11,9),(6,7),(28,25),(27,25),(29,27),(24,27),(13,10),(16,11),(15,7),(17,6),(14,8),(12,9),(31,12),(34,15),(33,17),(35,13),(32,14),(30,16),(19,24),(22,27),(21,29),(23,25),(20,26),(18,28),(1,6),(4,9),(3,11),(5,7),(2,8),(0,10)] xf iy J J))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d2:((((((H [(35,32),(33,32),(30,32),(34,30),(5,2),(3,5),(0,3),(4,3),(14,4),(17,0),(15,2),(12,3),(16,5),(13,1),(20,3),(23,4),(21,0),(18,5),(22,2),(19,1),(26,5),(29,3),(27,4),(24,2),(28,0),(25,1),(11,8),(9,8),(6,8),(10,6)] 1835463 xf J J)&&(H [(35,29),(23,29),(17,29),(5,29),(33,27),(21,27),(15,27),(3,27),(30,24),(18,30),(12,18),(0,12),(7,6),(25,18),(31,12),(19,0),(13,24),(1,30),(10,7),(28,31),(34,19),(22,13),(16,1),(4,25),(8,6),(26,30),(32,18),(20,12),(14,0),(2,24)] 352408896 1835463 J J))&&((H [(20,19),(3,22),(2,1),(33,20),(34,2),(32,31),(15,23),(16,5),(13,35),(14,13),(27,18),(28,0),(25,30),(29,12),(26,25),(9,19),(10,1),(6,25),(7,31),(11,13),(8,7)] th lw J J)&&(H af s5 lw J J)))&&(((H [(34,30),(14,2),(17,5),(15,3),(12,0),(16,4),(13,1),(20,14),(23,17),(21,15),(18,16),(22,12),(19,13),(26,2),(29,5),(27,3),(24,4),(28,0),(25,1),(10,6)] tv oe J J)&&(H [(20,19),(2,1),(32,31),(14,13),(26,25),(8,7)] ti pg J J))&&((H [(33,35),(30,35),(34,30),(3,5),(0,5),(4,0),(12,15),(16,17),(20,14),(23,15),(21,16),(18,17),(22,12),(19,13),(24,27),(28,29),(8,26),(11,27),(9,28),(6,29),(10,24),(7,25)] pc oe J J)&&(H ah tb jq J J))))&&((((H [(21,3),(1,33),(19,27),(31,25),(0,15),(18,0),(24,13),(30,24),(2,27),(20,1),(26,25),(14,24),(8,7),(32,26),(4,9),(22,4),(28,7),(16,6),(34,8),(5,3),(23,5),(29,1),(17,0),(11,4),(35,2)] ug kf ci ch)&&(H bh s7 jc ch ch))&&((J.all (fun a=>a==ea||cq.contains a))&&([63,ea,ed].all (fun r=>(ea::[63,ed]).contains r))))&&(((J.all (fun a=>a==ed||ch.contains a))&&([63,ed].all (fun r=>(ed::[63]).contains r)))&&((J.all (fun a=>a==63||ci.contains a))&&(H [(27,21),(9,3),(0,7),(18,25),(24,19),(12,13),(6,1),(30,31),(26,20),(8,2),(5,10),(23,28),(29,22),(17,16),(11,4),(35,34)] su f6 J J)))))&&(((((H aw lq et J J)&&(H [(20,23),(3,22),(2,5),(33,20),(34,2),(32,35),(15,18),(16,0),(17,30),(14,17),(27,19),(28,1),(24,13),(29,31),(26,29),(9,23),(10,5),(6,17),(7,29),(11,35),(8,11)] io ta J J))&&((H [(6,11),(24,29),(31,13),(34,16),(33,15),(35,12),(32,14),(30,17),(18,23),(0,5)] 9318435 iy J J)&&(H [(15,3),(33,9),(1,9),(19,21),(25,27),(13,3),(7,3),(31,33),(0,33),(18,21),(24,27),(12,31),(6,3),(30,3),(2,21),(14,19),(8,18),(32,2),(4,3),(22,2),(28,27),(16,1),(10,0),(34,4),(5,27),(23,26),(17,25),(11,24),(35,28)] mm lw J J)))&&(((H [(16,15),(12,15),(13,16),(32,17),(34,33),(30,33),(31,34),(26,13),(24,28),(25,27),(29,31),(20,15),(21,27),(22,24),(18,21),(19,28),(23,33),(2,12),(3,24),(4,18),(0,18),(1,22),(5,30),(8,16),(9,28),(10,4),(6,22),(7,10),(11,34)] rc mm J J)&&(H [(20,14),(32,20),(8,14),(2,8),(29,28),(17,22),(23,10),(35,4),(11,34),(5,16),(24,29),(12,35),(18,5),(30,23),(6,17),(0,11),(25,28),(13,34),(19,4),(31,22),(7,16),(1,10),(27,24),(15,30),(21,0),(33,18),(9,12),(3,6)] 13578291 rc J J))&&((H af jy et J J)&&(H [(32,14),(8,20),(28,20),(10,22),(29,32),(23,16),(35,17),(11,34),(24,8),(12,11),(18,10),(30,16),(6,10),(0,4),(25,14),(13,17),(19,12),(31,13),(7,16),(1,5),(27,2),(15,5),(21,0),(33,1),(9,4)] nr rc J J))))&&((((H [(35,31),(26,14),(27,15),(28,16),(24,12),(25,17),(29,13),(5,1),(8,20),(9,21),(10,22),(6,18),(7,23),(11,19)] ib mm J J)&&(H [(21,3),(9,27),(33,15),(1,27),(19,3),(25,3),(13,15),(7,33),(31,9),(0,3),(18,1),(24,33),(12,9),(6,0),(30,15),(2,33),(20,31),(26,6),(14,12),(8,30),(32,6),(4,9),(22,7),(28,8),(16,6),(10,6),(34,12),(5,15),(23,13),(29,14),(17,16),(11,12),(35,17)] px jb J J))&&((H bv 74898 70737 ci ci)&&(H [(19,31),(22,34),(21,33),(23,35),(20,32),(18,30)] ms sh ci ci)))&&(((J.all (fun a=>a==es||cs.contains a))&&([63,es,ed].all (fun r=>(es::[63,ed]).contains r)))&&(([63,ed].all (fun r=>(63::[ed]).contains r))&&([ed].all (fun r=>(ed::[]).contains r)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g5:((((((H [(27,3),(15,3),(25,1),(13,1),(0,1),(18,19),(24,25),(12,13),(6,7),(30,31),(2,13),(20,19),(26,1),(14,25),(8,7),(32,31),(4,25),(22,19),(28,13),(16,1),(10,7),(34,31),(29,5),(17,5)] uu gh J J)&&(ci.all (fun a=>a==ed||dj.contains a)))&&(([dy,ea,eg,ed].all (fun r=>(ed::[dy,ea,eg]).contains r))&&(ci.all (fun a=>a==dy||de.contains a))))&&((([dy,ea,eg].all (fun r=>(dy::[ea,eg]).contains r))&&(ci.all (fun a=>a==eg||dp.contains a)))&&(([ea,eg].all (fun r=>(eg::[ea]).contains r))&&(ci.all (fun a=>a==ea||cx.contains a)))))&&(((([ea].all (fun r=>(ea::[]).contains r))&&(H ac oj ep ci ci))&&((H [(11,9),(13,25),(16,28),(15,29),(17,27),(14,26),(12,24),(35,33),(23,21),(5,3)] lz ug ci ci)&&(H [(15,27),(33,3),(19,27),(13,25),(18,33),(24,1),(12,31),(30,0),(2,12),(20,15),(26,13),(14,13),(8,7),(32,1),(4,6),(22,9),(28,8),(16,7),(34,4),(5,0),(23,3),(29,2),(17,1),(11,4),(35,5)] xn fs ci ch)))&&(((H [(15,27),(9,15),(13,25),(7,13),(12,24),(6,12),(2,3),(20,21),(26,15),(14,9),(8,27),(32,33),(4,1),(22,19),(28,13),(16,7),(10,25),(34,31),(5,0),(23,18),(29,12),(17,6),(11,24),(35,30)] tp jc cj ch)&&(H [(1,3),(19,21),(25,33),(13,9),(7,15),(31,27),(6,12),(30,24),(2,1),(20,19),(26,13),(14,31),(8,25),(32,7),(4,3),(22,21),(28,15),(16,33),(10,27),(34,9),(5,0),(23,18),(29,12),(17,30),(11,24),(35,6)] sw jc cj ch))&&((H [(9,3),(33,27),(25,9),(13,3),(7,1),(31,9),(0,1),(18,19),(24,13),(12,31),(6,0),(30,3),(2,19),(26,21),(14,21),(8,18),(32,21),(4,13),(22,14),(28,33),(16,33),(10,12),(34,15),(5,31),(23,32),(29,34),(17,33),(11,30),(35,33)] wz nv ci cj)&&(H aq ll et cr ch)))))&&(((((H bj jw ll cl cr)&&(H [(16,15),(12,14),(13,16),(17,12),(32,12),(33,16),(34,13),(30,17),(31,15),(35,14),(28,27),(24,26),(25,27),(29,26),(2,18),(3,22),(4,19),(0,23),(1,21),(5,20),(8,0),(9,4),(10,1),(6,5),(7,3),(11,2)] 116508 jw ci cl))&&((H bc kx 116508 ci ci)&&(H [(9,10),(11,10),(8,10),(25,7),(28,8),(27,10),(29,9),(26,11),(24,6),(13,25),(16,26),(15,28),(17,27),(14,29),(12,24),(33,34),(35,33),(32,35),(21,22),(23,21),(20,23),(3,4),(5,3),(2,5)] 201327372 kc ci ci)))&&(((H [(9,7),(11,10),(8,10),(25,7),(28,8),(27,9),(29,10),(26,11),(24,6),(13,9),(16,8),(15,7),(17,10),(14,11),(12,6),(31,13),(34,17),(33,15),(35,14),(32,16),(30,12),(19,15),(22,14),(21,13),(23,16),(20,17),(18,12),(3,1),(5,4),(2,5)] 49932 sh ci ci)&&(H bc 83906565 49932 ci ci))&&((H [(33,34),(32,33),(23,29),(22,27),(21,26),(20,28),(19,25),(18,24),(17,29),(16,26),(15,28),(14,27),(13,25),(12,24),(9,10),(8,9),(3,4),(2,3)] 83886405 70737 ci ci)&&(H [(11,9),(6,9),(29,27),(24,27),(17,15),(12,15),(35,33),(30,33),(23,21),(18,21),(5,3),(0,3)] 114716 sk ci ci))))&&((((H [(21,3),(1,27),(19,1),(0,15),(18,0),(24,13),(2,33),(20,2),(26,31),(14,30),(4,9),(22,4),(28,7),(16,6),(34,8),(5,3),(23,5),(29,1),(17,0),(11,4),(35,2)] wq kg ci ch)&&(H [(32,15),(26,17),(27,35),(20,16),(21,34),(23,28),(2,13),(3,31),(4,19),(5,25),(8,12),(9,30),(10,18),(7,0),(11,24)] ky gx cj cl))&&((H ao s2 gy ci cj)&&(H bk gy gy ci cj)))&&(((H bs td gx J J)&&(H [(17,12),(35,30),(23,18),(5,0),(8,26),(9,27),(10,28),(6,29),(7,25),(11,24)] ky gx J J))&&((H bu kb gx J J)&&(H [(33,35),(32,34),(31,32),(26,28),(25,28),(20,22),(19,22),(17,27),(16,25),(15,29),(14,28),(13,26),(12,24),(9,11),(8,10),(7,8),(5,21),(4,19),(3,23),(2,22),(1,20),(0,18)] ku vw co ci))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5:((((((H [(33,35),(17,27),(16,28),(15,29),(14,26),(13,25),(12,24),(9,11),(5,21),(4,22),(3,23),(2,20),(1,19),(0,18)] je vw co ci)&&(H [(14,26),(20,26),(8,26),(16,28),(22,28),(10,28),(17,29),(23,29),(11,29),(18,24),(6,12),(13,25),(19,25),(7,25),(27,12),(15,18),(21,6),(33,30),(9,24),(3,0)] gb ip cj cr))&&((H [(8,11),(6,8),(25,10),(26,29),(24,26),(13,9),(16,27),(14,17),(12,14),(31,11),(34,29),(33,17),(32,35),(19,8),(22,26),(21,14),(23,30),(20,32),(18,20),(1,6),(4,24),(3,12),(5,18),(2,30),(0,18)] tn kc cj ci)&&(H [(1,3),(19,21),(25,9),(13,27),(7,15),(31,33),(12,24),(6,12),(2,3),(20,21),(26,15),(14,9),(8,27),(32,33),(16,28),(10,28),(5,0),(23,18),(29,12),(17,6),(11,24),(35,30)] se jc cj ch)))&&(((H [(1,3),(19,21),(25,9),(13,27),(7,33),(31,15),(6,12),(30,24),(2,3),(20,21),(26,33),(14,9),(8,15),(32,27),(4,3),(22,21),(28,15),(16,33),(10,27),(34,9),(5,0),(23,18),(29,12),(17,30),(11,24),(35,6)] o2 jc cj ch)&&(H [(21,3),(15,3),(9,27),(7,25),(18,0),(12,18),(2,13),(20,1),(26,25),(14,19),(8,7),(32,31),(4,19),(22,13),(28,7),(16,1),(10,25),(34,31),(5,18),(23,12),(29,6),(17,0),(11,24),(35,30)] uj jc cj ch))&&((H [(27,21),(9,27),(33,9),(7,19),(31,25),(6,18),(30,24),(2,1),(20,31),(26,19),(14,13),(8,25),(32,7),(28,22),(10,28),(34,10),(5,0),(23,30),(29,18),(17,12),(11,24),(35,6)] ss ie cj ch)&&(H [(1,3),(19,27),(25,9),(13,33),(7,15),(31,21),(0,3),(18,33),(24,21),(12,9),(6,27),(30,15),(2,0),(20,12),(26,30),(14,24),(8,18),(32,6),(28,22),(16,28),(10,28),(34,16),(5,0),(23,30),(29,18),(17,6),(11,24),(35,12)] vk ty cj ch))))&&((((H [(30,24),(2,0),(14,12),(26,30),(20,18),(8,6),(32,24),(4,2),(16,14),(28,32),(22,20),(10,8),(34,26),(5,4),(17,16),(29,34),(23,22),(11,10),(35,28),(1,5),(13,17),(25,35),(19,23),(7,11),(31,29),(33,27)] vo km cv ct)&&(cv.all (fun a=>cj.contains a)))&&((cj.all (fun a=>a==4032||cv.contains a))&&([4032].all (fun r=>(4032::[]).contains r))))&&(((H [(7,3),(0,25),(6,27),(2,19),(26,18),(8,21),(4,31),(22,32),(28,30),(10,33),(5,13),(23,14),(29,12),(11,15),(35,16)] ff ff cm cj)&&(H [(27,21),(15,27),(9,21),(33,27),(1,33),(25,19),(31,13),(0,21),(18,13),(24,19),(12,19),(6,18),(30,7),(2,15),(20,13),(26,7),(14,13),(8,12),(32,25),(4,9),(22,8),(28,6),(16,7),(10,6),(34,24),(5,27),(23,26),(29,28),(17,25),(11,24),(35,29)] iw ek cm ch))&&((H [(30,24),(2,0),(14,12),(26,30),(20,18),(8,6),(32,24),(4,2),(16,14),(28,32),(22,20),(10,8),(34,26),(35,29),(31,25),(33,27)] vl km cv ct)&&(H [(9,21),(7,19),(31,3),(0,25),(6,18),(30,27),(2,19),(26,18),(8,20),(32,21),(4,7),(22,8),(28,6),(16,14),(10,8),(34,9),(5,13),(23,16),(29,12),(11,14),(35,15)] o6 gi dg cv)))))&&(((((H [(35,30),(12,33),(17,34),(15,16),(0,17),(5,33),(4,15),(3,15),(2,14),(1,13),(18,32),(23,32),(22,2),(21,14),(24,35),(29,35),(28,5),(27,17),(26,23),(25,31),(6,25),(11,31),(10,1),(9,13),(8,19)] lj jf cq cl)&&(H [(21,3),(1,15),(19,9),(7,13),(0,3),(18,0),(24,27),(12,9),(6,1),(30,33),(2,9),(20,6),(26,25),(14,7),(8,7),(32,31),(4,27),(22,24),(16,26),(10,25),(5,33),(23,30),(29,34),(17,32),(11,31)] 54525952050 jv cp ch))&&((cz.all (fun a=>cq.contains a))&&(cz.all (fun a=>cp.contains a))))&&(((H [(1,21),(19,9),(25,3),(13,33),(7,27),(31,15),(24,18),(6,0),(2,9),(20,27),(26,21),(14,15),(8,3),(32,33),(4,24),(22,0),(28,6),(16,30),(10,18),(34,12),(5,27),(23,3),(29,9),(17,33),(11,21),(35,15)] o6 lc df cz)&&(H [(13,14),(31,32),(25,26),(2,19),(3,21),(4,22),(0,18),(1,20),(5,23),(7,8)] sd sc co ci))&&((H [(31,32),(2,31),(5,35),(3,33),(0,30),(4,34),(1,31),(14,5),(13,35),(20,4),(23,16),(19,34),(26,3),(29,15),(28,21),(25,33),(8,0),(11,12),(9,24),(10,18),(7,30)] en sd cn co)&&(H [(33,21),(25,3),(31,19),(0,7),(24,9),(30,18),(2,19),(26,21),(8,18),(32,20),(4,31),(22,32),(28,33),(16,14),(10,30),(34,32),(5,13),(23,16),(29,15),(11,12),(35,14)] eu en cp cn))))&&((((H [(15,27),(33,9),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(12,24),(30,6),(2,0),(20,18),(26,12),(14,24),(8,30),(32,6),(4,3),(22,21),(28,15),(16,27),(10,33),(34,9),(5,2),(23,20),(29,14),(17,26),(11,32),(35,8)] ns jc ck ch)&&(H [(27,21),(15,21),(9,21),(33,9),(1,3),(19,15),(25,33),(13,9),(7,27),(31,21),(0,3),(18,33),(24,9),(12,21),(6,15),(30,27),(26,20),(14,20),(8,14),(32,26),(4,3),(22,9),(28,21),(16,27),(10,33),(34,15),(5,2),(23,8),(29,20),(17,26),(11,32),(35,14)] nt fb ck ch))&&((H [(27,21),(9,15),(33,15),(25,19),(7,13),(31,13),(6,12),(30,6),(8,14),(32,8),(4,0),(22,24),(28,18),(16,6),(10,30),(34,12),(5,2),(23,26),(29,20),(17,8),(11,32),(35,14)] mg fb ck ch)&&(H [(18,21),(3,19),(0,3),(2,4),(33,23),(30,33),(31,5),(32,34),(15,21),(16,20),(12,15),(13,3),(17,33),(14,22),(27,20),(24,14),(25,2),(29,32),(26,28),(9,22),(10,28),(6,16),(7,4),(11,34),(8,10)] 30534649600 lw J J)))&&(((H [(3,19),(33,23),(31,5),(15,18),(13,0),(17,30),(27,20),(24,14),(25,2),(29,32),(9,22),(6,16),(7,4),(11,34),(8,28)] 22900987200 lw J J)&&(ck.all (fun a=>a==dw||cu.contains a)))&&(([4032,es,dv,dw].all (fun r=>(dw::[4032,es,dv]).contains r))&&(ck.all (fun a=>a==4032||ct.contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e6:(((((([4032,es,dv].all (fun r=>(4032::[es,dv]).contains r))&&(ck.all (fun a=>a==es||df.contains a)))&&(([es,dv].all (fun r=>(es::[dv]).contains r))&&(ck.all (fun a=>a==dv||dg.contains a))))&&((([dv].all (fun r=>(dv::[]).contains r))&&(H [(21,3),(33,3),(19,1),(25,21),(0,7),(18,0),(24,9),(30,0),(2,31),(20,1),(26,33),(14,13),(8,30),(32,1),(4,1),(22,2),(28,3),(16,13),(10,0),(34,4),(5,13),(23,14),(29,15),(11,12),(35,16)] jj eu cp ck))&&((H [(33,3),(25,3),(31,1),(0,7),(24,9),(30,7),(2,31),(20,19),(26,33),(14,13),(8,30),(32,31),(4,20),(28,21),(10,18),(34,19),(5,14),(23,16),(29,15),(11,12),(35,13)] iw eu cp ck)&&(H ac ff ff cr cj))))&&((((H [(34,35),(29,33),(28,29),(26,29),(23,32),(22,35),(21,26),(20,35),(19,31),(18,30),(17,35),(16,23),(15,29),(14,17),(13,31),(12,30),(11,30),(10,18),(9,24),(8,12),(5,31),(4,19),(3,25),(2,13),(0,7)] ku lz cq ci)&&(H bs td gx cl cl))&&((H [(28,32),(29,14),(35,16),(24,20),(12,23),(30,22),(25,2),(13,5),(19,0),(31,4),(27,8),(15,11),(21,6),(33,10),(3,7)] ip ip cl cr)&&(H [(12,16),(13,16),(30,34),(31,34),(24,28),(25,28),(18,22),(19,18),(2,20),(3,21),(4,18),(0,19),(1,22),(5,23),(6,10),(7,10)] ol jw cl cl)))&&(((H [(12,16),(13,16),(30,34),(31,34),(24,28),(25,28),(18,22),(19,22),(0,4),(1,4),(6,10),(7,10)] 60144225792 jw cl cl)&&(H cd je ku cn cq))&&((H [(15,3),(9,27),(0,13),(18,19),(24,7),(12,1),(6,25),(30,31),(2,1),(20,19),(26,25),(14,13),(8,7),(32,31),(4,13),(22,19),(28,7),(16,1),(10,25),(34,31),(17,5),(11,29)] kb fs ch ch)&&(H be nc fs ch ch)))))&&(((((H ar ww jq J J)&&(H ak s6 kh ch ch))&&((H [(21,3),(15,3),(9,27),(19,1),(13,1),(0,1),(18,19),(24,7),(12,13),(6,25),(30,31),(2,13),(20,1),(26,25),(14,19),(8,7),(32,31),(4,19),(22,13),(28,7),(16,1),(10,25),(34,31),(23,5),(17,5),(11,29)] s8 jc ch ch)&&(H [(15,27),(9,27),(0,1),(18,19),(24,7),(12,25),(6,13),(30,31),(2,1),(20,19),(26,13),(14,7),(8,25),(32,31),(16,28),(10,28),(17,29),(11,29)] 851968000 ie ch ch)))&&(((H [(27,21),(15,21),(25,19),(13,25),(24,18),(12,24),(2,1),(20,25),(26,13),(14,19),(8,7),(32,31),(4,0),(22,24),(28,12),(16,18),(10,6),(34,30),(29,23),(17,23)] 9177280 jc ch ch)&&(H au 13110400 ie ch ch))&&((H [(21,3),(27,3),(15,21),(9,21),(19,1),(25,1),(13,19),(7,19),(18,0),(24,0),(12,18),(6,18),(20,2),(26,2),(14,20),(8,20),(22,4),(28,22),(16,22),(10,28),(5,16),(23,28),(29,4),(17,10),(11,22),(35,34)] r0 jq J J)&&(H be nc fs J J))))&&((((H [(21,3),(27,3),(15,21),(9,21),(19,1),(25,1),(13,19),(7,19),(18,0),(24,18),(12,0),(6,12),(2,18),(20,12),(26,6),(14,24),(8,0),(32,30),(4,12),(22,24),(28,0),(16,6),(10,18),(34,30),(5,16),(23,28),(29,4),(17,10),(11,22),(35,34)] 834931825 kh J J)&&(H [(21,3),(1,15),(19,1),(7,25),(0,9),(18,27),(12,7),(6,24),(2,33),(20,2),(26,30),(14,31),(8,26),(4,3),(22,4),(28,0),(16,1),(10,27),(34,2),(5,27),(23,28),(29,24),(17,25),(11,29),(35,26)] 822083633 jq J J))&&((H ak 579340450 rz ch ch)&&(H [(12,15),(13,16),(30,33),(31,34),(20,26),(21,27),(22,28),(18,24),(19,25),(23,29),(2,20),(3,18),(4,19),(0,21),(1,22),(5,23),(8,26),(9,24),(10,25),(6,27),(7,28),(11,29)] 596377600 3640 J J)))&&(((H [(9,3),(33,21),(1,15),(19,33),(25,27),(13,9),(7,33),(31,9),(0,13),(18,13),(24,25),(12,19),(6,21),(30,15),(2,12),(20,13),(26,25),(14,13),(8,15),(32,7),(4,24),(22,26),(16,25),(10,27),(34,10),(5,6),(23,8),(29,10),(17,7),(11,9),(35,11)] iw ek J J)&&(H bL jj iw J J))&&((H cd en iw J J)&&(H [(13,16),(31,34),(25,28),(2,20),(3,21),(4,19),(0,18),(1,22),(5,23),(7,10)] os ia J J))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d0:((((((H [(13,16),(31,34),(25,28),(19,22),(1,4),(7,10)] ld ia J J)&&(H bu jt uu J J))&&((H [(15,3),(9,21),(33,27),(1,9),(19,27),(25,21),(13,3),(7,3),(31,33),(0,33),(18,21),(24,3),(12,31),(6,18),(30,3),(2,21),(20,3),(26,18),(14,19),(8,0),(32,20),(4,3),(22,4),(28,0),(16,1),(10,27),(34,2),(5,27),(23,28),(29,24),(17,25),(11,29),(35,26)] s3 kh J J)&&(H [(21,3),(15,27),(9,27),(19,1),(13,25),(7,25),(18,0),(12,24),(6,24),(20,2),(14,26),(8,26),(22,4),(16,28),(10,28),(23,5),(17,29),(11,29)] ou fb ch ch)))&&(((H [(24,12),(18,24),(6,24),(30,18),(26,14),(20,26),(8,26),(32,20),(28,16),(22,28),(10,28),(34,22),(29,17),(23,29),(11,17),(35,11),(25,13),(19,25),(7,25),(31,19),(3,5),(15,35),(27,17),(21,11),(9,29),(33,23)] oz kn ch cr)&&(H [(27,21),(15,27),(9,21),(25,19),(13,25),(7,19),(24,18),(12,24),(6,18),(26,20),(14,20),(8,26),(4,2),(22,14),(28,8),(16,26),(10,20),(34,32),(5,4),(23,16),(29,10),(17,28),(11,22),(35,34)] ld et cn ch))&&((J.all (fun a=>a==dy||cj.contains a))&&([dy,eg,ed].all (fun r=>(dy::[eg,ed]).contains r)))))&&((((J.all (fun a=>a==eg||cn.contains a))&&([eg,ed].all (fun r=>(eg::[ed]).contains r)))&&((H bz it fr J J)&&(H [(23,11),(17,35),(21,9),(15,33),(6,35),(24,29),(30,23),(18,17),(12,11),(0,5),(7,33),(25,27),(31,21),(19,15),(13,9),(1,3),(34,10),(22,10),(16,10),(32,8),(20,8),(14,8)] 939527736 ir J J)))&&(((H [(12,15),(17,15),(26,32),(27,35),(28,34),(24,33),(25,31),(29,30),(20,32),(21,30),(22,34),(18,35),(19,31),(23,33),(0,3),(5,3),(6,9),(11,9)] ip gx J J)&&(H ak s6 kh J J))&&((H bw sq io J J)&&(H [(22,21),(19,18),(3,18),(4,21),(0,21),(1,19),(5,20),(2,23),(33,20),(34,2),(30,33),(31,23),(32,35),(15,21),(16,3),(12,19),(13,15),(17,33),(14,23),(27,23),(28,5),(24,31),(25,17),(29,35),(26,29),(9,19),(10,1),(6,13),(7,13),(11,31),(8,25)] 45097159338 ta J J)))))&&((((([63,4032,ex,dv,dw,dy,ea,eh,eg,ed].all (fun r=>(ed::[63,4032,ex,dv,dw,dy,ea,eh,eg]).contains r))&&([63,4032,ex,dv,dw,dy,ea,eh,eg].all (fun r=>(eg::[63,4032,ex,dv,dw,dy,ea,eh]).contains r)))&&((J.all (fun a=>a==4032||cl.contains a))&&([63,4032,ex,dv,dw,dy,ea,eh].all (fun r=>(4032::[63,ex,dv,dw,dy,ea,eh]).contains r))))&&((([63,ex,dv,dw,dy,ea,eh].all (fun r=>(dy::[63,ex,dv,dw,ea,eh]).contains r))&&([63,ex,dv,dw,ea,eh].all (fun r=>(ea::[63,ex,dv,dw,eh]).contains r)))&&((J.all (fun a=>a==eh||cr.contains a))&&([63,ex,dv,dw,eh].all (fun r=>(eh::[63,ex,dv,dw]).contains r)))))&&((((J.all (fun a=>a==dw||cp.contains a))&&([63,ex,dv,dw].all (fun r=>(dw::[63,ex,dv]).contains r)))&&((J.all (fun a=>a==dv||cm.contains a))&&([63,ex,dv].all (fun r=>(dv::[63,ex]).contains r))))&&(((J.all (fun a=>a==ex||co.contains a))&&([63,ex].all (fun r=>(ex::[63]).contains r)))&&((dp.all (fun a=>ci.contains a))&&(H bR 224694 kf ch ch))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g6:((((((H ah 220533 kf ch ch)&&(H [(21,3),(15,3),(0,13),(18,1),(24,25),(12,19),(6,7),(30,31),(20,2),(14,2),(4,19),(22,13),(28,25),(16,1),(10,7),(34,31),(23,5),(17,5)] 158118 fs ch ch))&&((H bn sg fs ch ch)&&(H [(21,3),(15,3),(19,1),(13,1),(18,0),(12,18),(20,2),(14,2),(4,18),(22,12),(28,24),(16,0),(10,6),(34,30),(23,5),(17,5)] ul fs ch ch)))&&(((H [(0,1),(18,19),(24,25),(12,13),(6,7),(30,31),(2,1),(20,19),(26,25),(14,13),(8,7),(32,31),(4,2),(22,20),(28,26),(16,14),(10,8),(34,32)] 9963904 ie ch ch)&&(d6 ke 11 14 dj))&&((H [(23,35),(10,35),(22,34),(30,16),(6,17),(18,16),(14,18),(26,28),(32,22),(8,23),(20,22),(2,4),(13,0),(31,2),(7,5),(19,4),(15,24),(33,26),(9,29),(21,28),(3,25)] 939757112 ku ci cq)&&(H [(23,35),(5,35),(21,33),(3,33),(18,30),(0,30),(19,31),(1,31),(22,34),(4,34),(20,32),(2,32)] np lz cn cn))))&&((((H ax tc fa ci cn)&&(H [(25,7),(28,10),(27,6),(29,11),(26,8),(24,9),(12,15),(30,33),(18,21),(0,3)] la ng ci ci))&&((H [(20,23),(4,19),(2,5),(34,23),(31,5),(32,35),(15,33),(16,20),(12,30),(13,2),(17,32),(14,32),(28,21),(25,3),(29,15),(26,33),(9,24),(10,18),(7,0),(11,12),(8,30)] og jf cj cl)&&(H [(29,11),(27,9),(6,27),(24,9),(30,33),(18,21),(12,15),(0,3),(7,24),(25,6),(31,30),(19,18),(13,12),(1,0),(28,10),(26,8)] ts ir J J)))&&(((H ac jg jg cr cj)&&(H [(27,21),(15,21),(9,27),(33,15),(25,19),(13,19),(7,25),(31,13),(24,18),(12,24),(6,12),(30,6),(26,20),(14,20),(8,26),(32,14),(4,0),(22,24),(28,12),(16,6),(10,30),(34,18),(5,0),(23,6),(29,30),(17,18),(11,24),(35,12)] 357912576 et J J))&&((H [(15,27),(9,21),(33,15),(13,25),(7,19),(31,13),(6,18),(2,0),(20,6),(26,30),(14,24),(8,18),(32,12),(16,28),(10,22),(34,16),(5,2),(23,8),(29,32),(17,26),(11,20),(35,14)] r6 et J J)&&(H [(30,35),(31,34),(0,5),(1,4),(18,23),(19,22),(24,29),(25,28),(8,14),(11,12),(9,15),(6,17),(10,13),(7,16)] rx nh J J)))))&&(((((H [(15,3),(1,27),(13,33),(31,25),(0,15),(18,21),(24,13),(12,15),(6,9),(30,27),(2,6),(26,7),(14,9),(32,26),(4,24),(22,19),(28,25),(16,27),(10,26),(34,28),(5,18),(29,19),(17,21),(11,20),(35,22)] r4 lv J J)&&(H [(24,0),(6,18),(30,18),(26,2),(8,20),(32,20),(10,22),(34,10),(5,28),(17,16),(29,4),(23,10),(11,34),(35,22),(7,19),(31,7),(3,25),(15,13),(27,1),(21,7),(9,31),(33,19)] vi r4 J J))&&((H [(18,22),(19,21),(23,21),(0,4),(1,3),(5,3),(31,33),(35,31),(15,31),(16,30),(12,34),(13,35),(17,33),(14,32),(24,28),(25,27),(29,27),(6,10),(7,9),(11,9)] nq gn J J)&&(H [(5,35),(9,29),(3,33),(6,35),(24,33),(0,30),(7,5),(25,3),(31,0),(19,18),(13,12),(1,0),(10,17),(28,15),(34,13),(4,12),(8,23),(26,21),(32,19),(14,22),(2,18)] 18253680657 tv J J)))&&(((H bg vh lk J J)&&(H [(20,26),(32,26),(22,28),(34,28),(23,29),(35,29),(18,24),(30,18),(25,18),(13,12),(19,30),(31,24),(7,6),(1,0),(21,27),(33,27)] og kn cr cr))&&((H [(27,3),(9,27),(25,1),(7,1),(0,27),(18,21),(24,9),(12,15),(6,3),(30,33),(26,2),(8,2),(28,4),(10,28),(5,28),(23,22),(29,10),(17,16),(11,4),(35,34)] kz ek cn ch)&&(H [(9,29),(27,5),(33,17),(21,11),(15,35),(3,23),(6,23),(24,11),(30,17),(18,5),(12,35),(0,29),(25,7),(19,25),(13,31),(1,25),(10,18),(28,6),(34,12),(22,0),(16,30),(4,24),(26,8),(20,26),(14,32),(2,26)] iz kz cj cn))))&&((((H af iz eu cq ck)&&(H [(25,3),(0,7),(24,9),(2,19),(26,21),(8,18),(4,31),(22,32),(28,33),(10,30),(5,13),(23,14),(29,15),(11,12),(35,16)] ff ff cl cj))&&((H [(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(5,35),(4,34),(3,33),(2,32),(1,31),(0,30)] np lz cp ci)&&(H [(27,21),(15,21),(9,15),(1,27),(25,19),(7,13),(0,21),(18,19),(24,7),(12,18),(6,13),(30,31),(2,15),(20,13),(26,6),(14,12),(8,14),(32,30),(4,9),(22,7),(28,8),(16,6),(10,8),(34,32),(5,33),(23,31),(29,34),(17,30),(11,32)] gi lc db cz)))&&(((H [(15,3),(9,21),(1,9),(19,15),(25,27),(13,9),(7,15),(31,33),(0,19),(18,19),(24,25),(12,21),(6,13),(30,31),(2,12),(20,13),(26,27),(14,15),(8,14),(32,33),(4,24),(22,25),(16,27),(10,26),(5,30),(23,31),(29,34),(17,33),(11,32)] gi lc dl cz)&&(H [(27,3),(15,21),(33,9),(1,15),(19,27),(25,33),(13,9),(7,15),(31,27),(0,19),(18,19),(24,21),(12,25),(6,13),(30,7),(2,12),(20,13),(26,15),(14,27),(8,14),(32,26),(4,24),(22,25),(28,27),(16,28),(10,26),(34,9),(5,6),(23,7),(29,9),(17,10),(11,8),(35,11)] gi lc cy cz))&&((H [(33,15),(1,27),(31,13),(0,33),(24,31),(30,12),(2,21),(26,19),(14,18),(32,14),(4,15),(22,14),(28,13),(16,12),(10,6),(34,16),(5,9),(23,8),(29,7),(17,6),(35,10)] 9586944 ie cl ch)&&(H [(27,21),(9,15),(33,9),(1,27),(25,19),(7,13),(31,13),(0,21),(18,19),(24,18),(12,31),(6,13),(30,7),(2,33),(20,31),(26,30),(32,14),(4,15),(22,13),(28,12),(16,14),(10,16),(34,8),(5,9),(23,7),(29,6),(17,8),(11,10),(35,11)] mj fm cl ch))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e0:((((((H [(27,21),(15,27),(9,15),(25,19),(13,25),(7,13),(24,18),(12,24),(6,12),(26,20),(14,20),(8,20),(4,2),(22,14),(28,8),(16,20),(10,26),(34,32),(5,2),(23,8),(29,20),(17,26),(11,14),(35,32)] ix fb ck ch)&&(H [(15,21),(33,21),(1,27),(13,19),(31,19),(0,33),(24,31),(30,12),(2,15),(20,12),(26,13),(14,12),(8,6),(32,18),(4,21),(22,20),(28,19),(16,18),(10,8),(34,22),(5,9),(23,8),(29,7),(17,6),(35,10)] sf fs cl ch))&&((ct.all (fun a=>cl.contains a))&&(H [(27,21),(15,27),(9,15),(1,3),(19,15),(25,9),(13,21),(7,27),(31,33),(0,3),(18,27),(24,15),(12,9),(6,21),(30,33),(26,20),(14,26),(8,14),(4,2),(22,26),(28,14),(16,8),(10,20),(34,32),(5,4),(23,28),(29,16),(17,10),(11,22),(35,34)] 61083749888 nn dm ct)))&&(((H al uq jv ch ch)&&(H [(1,3),(19,21),(25,27),(13,15),(7,33),(31,9),(30,6),(2,3),(20,21),(26,27),(14,15),(8,9),(32,33),(4,3),(22,21),(28,27),(16,15),(10,33),(34,9),(35,11)] va jv ch ch))&&((H bq lg fb ch ch)&&(ch.all (fun a=>a==ex||dm.contains a)))))&&(((([4032,ex,dv,dw].all (fun r=>(ex::[4032,dv,dw]).contains r))&&(ch.all (fun a=>a==dw||cy.contains a)))&&(([4032,dv,dw].all (fun r=>(dw::[4032,dv]).contains r))&&(ch.all (fun a=>a==4032||dl.contains a))))&&((([4032,dv].all (fun r=>(4032::[dv]).contains r))&&(ch.all (fun a=>a==dv||db.contains a)))&&((H [(21,3),(33,3),(25,3),(31,1),(0,7),(18,7),(24,9),(30,7),(2,31),(20,31),(26,21),(14,13),(8,18),(32,19),(4,32),(22,31),(28,33),(16,13),(10,30),(34,31),(5,14),(23,16),(29,15),(11,12),(35,13)] iz en cs ch)&&(H aj ni lv J J)))))&&(((((H bf ka ni J J)&&(H [(33,15),(19,1),(25,19),(31,13),(18,0),(24,0),(2,21),(20,27),(26,3),(14,15),(8,9),(32,33),(4,24),(22,0),(28,18),(16,30),(10,6),(34,12),(5,27),(23,3),(29,21),(17,33),(11,9),(35,15)] iz ek J J))&&((H [(7,9),(25,27),(31,33),(19,21),(13,15),(1,3)] 419532825 ir J J)&&(H bv xn ts J J)))&&(((H aq ll et J J)&&(H [(9,27),(33,15),(6,24),(30,12),(2,1),(20,19),(26,7),(14,31),(8,25),(32,13),(4,0),(22,18),(28,24),(16,12),(10,6),(34,30),(5,0),(23,18),(29,6),(17,30),(11,24),(35,12)] lp et J J))&&((H [(18,21),(19,18),(23,18),(0,3),(1,0),(5,0),(30,33),(31,30),(35,30),(12,15),(13,15),(17,13),(27,13),(28,16),(24,15),(25,17),(29,12),(26,14),(9,25),(10,28),(6,27),(7,29),(11,24),(8,26)] 419534400 ta J J)&&(H [(25,8),(28,7),(27,6),(29,9),(26,10),(24,11),(13,26),(16,25),(15,24),(17,27),(14,28),(12,29),(31,15),(34,17),(33,14),(35,13),(32,12),(30,16),(19,9),(22,11),(21,8),(23,7),(20,6),(18,10),(1,27),(4,29),(3,26),(5,25),(2,24),(0,28)] 436315776 iy J J))))&&(((([63,4032,es,dv,dw,dy,ea,eh,eg].all (fun r=>(es::[63,4032,dv,dw,dy,ea,eh,eg]).contains r))&&([63,4032,dv,dw,dy,ea,eh,eg].all (fun r=>(dw::[63,4032,dv,dy,ea,eh,eg]).contains r)))&&(([63,4032,dv,dy,ea,eh,eg].all (fun r=>(4032::[63,dv,dy,ea,eh,eg]).contains r))&&([63,dv,dy,ea,eh,eg].all (fun r=>(dv::[63,dy,ea,eh,eg]).contains r))))&&((([63,dy,ea,eh,eg].all (fun r=>(ea::[63,dy,eh,eg]).contains r))&&([63,dy,eh,eg].all (fun r=>(63::[dy,eh,eg]).contains r)))&&(([dy,eh,eg].all (fun r=>(eg::[dy,eh]).contains r))&&([dy,eh].all (fun r=>(dy::[eh]).contains r)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g0:(((((([eh].all (fun r=>(eh::[]).contains r))&&(H [(12,0),(2,0),(14,2),(26,24),(20,30),(8,6),(32,18),(4,30),(16,32),(34,22),(5,6),(17,8),(23,10),(35,23),(1,18),(13,20),(25,28),(19,22),(7,23),(31,19),(3,24),(15,26),(21,28),(9,29),(33,25)] 954437120 ku co cq))&&((H [(33,27),(1,33),(31,25),(0,15),(24,13),(30,24),(2,27),(20,19),(26,25),(14,24),(8,7),(32,26),(4,9),(28,7),(16,6),(34,8),(5,21),(29,19),(17,18),(11,22),(35,20)] s9 kf co ch)&&(H [(9,11),(27,17),(33,35),(21,5),(15,29),(3,23),(12,24),(0,18),(13,25),(1,19),(16,28),(4,22),(14,26),(2,20)] s9 lz cn cn)))&&(((H [(15,27),(13,25),(12,24),(14,26),(4,2),(22,20),(28,14),(16,26),(10,8),(34,32),(5,4),(23,22),(29,16),(17,28),(11,10),(35,34)] gv fm cn ch)&&(H [(27,21),(15,21),(9,21),(25,19),(13,19),(7,19),(24,18),(12,18),(6,18),(26,20),(14,20),(8,20),(16,22),(10,28),(5,4),(23,28),(29,16),(17,10),(11,22),(35,34)] lg fb cn ch))&&((H [(9,21),(7,19),(6,18),(8,20),(5,4),(23,10),(29,28),(17,16),(11,22),(35,34)] fb fb cn ch)&&(H [(15,21),(9,15),(33,9),(13,19),(7,13),(31,7),(2,0),(20,12),(26,24),(14,6),(8,30),(32,18),(4,0),(22,6),(28,24),(16,30),(10,18),(34,12),(5,0),(23,30),(29,24),(17,18),(11,12),(35,6)] ot fs J J))))&&((((H [(13,16),(32,15),(31,34),(26,13),(27,31),(25,28),(20,17),(21,35),(22,29),(19,22),(2,12),(3,30),(4,24),(1,4),(5,18),(8,16),(9,34),(10,28),(6,4),(7,10),(11,22)] 18543280128 3640 J J)&&(H [(27,21),(15,27),(9,27),(33,27),(25,19),(13,25),(7,25),(31,25),(24,18),(12,18),(6,12),(30,6),(2,0),(20,30),(26,6),(14,24),(8,18),(32,12),(4,0),(22,12),(28,18),(16,6),(10,30),(34,24),(5,4),(23,16),(29,22),(17,10),(11,34),(35,28)] 18258138176 rz cn ch))&&((H [(9,3),(1,33),(19,21),(25,27),(13,15),(7,9),(31,7),(0,25),(6,27),(30,25),(2,31),(20,19),(26,30),(14,13),(8,33),(32,31),(4,20),(28,18),(10,21),(34,19),(5,14),(23,16),(29,12),(11,15),(35,13)] wi oq co cn)&&(H bi 15711936 wi co co)))&&(((H ao s2 gy co ch)&&(H bk gy gy co ch))&&((H [(27,21),(15,27),(33,9),(1,9),(25,19),(13,19),(31,7),(0,27),(12,24),(6,19),(30,25),(2,15),(20,12),(26,18),(14,12),(8,30),(32,13),(4,33),(22,32),(28,19),(16,30),(10,31),(34,31),(5,21),(23,20),(29,23),(17,18),(11,22),(35,19)] xe et co ch)&&(H bi 6923904 xe co co)))))&&(((((H bz 988520506 su J J)&&(H [(32,33),(31,33),(30,33),(25,27),(24,26),(19,21),(18,20),(14,15),(13,15),(12,15),(11,29),(10,28),(9,26),(8,25),(7,24),(6,27),(5,23),(4,22),(3,20),(2,19),(1,18),(0,21)] 409042944 70737 co ci))&&((H [(11,9),(25,7),(28,10),(27,11),(29,9),(26,8),(24,6),(13,25),(16,28),(15,29),(17,27),(14,26),(12,24),(35,33),(1,19),(4,22),(3,23),(5,21),(2,20),(0,18)] 408946176 kc co ci)&&(H [(10,7),(28,25),(31,16),(34,13),(33,15),(35,17),(32,14),(30,12),(19,34),(22,31),(21,33),(23,35),(20,32),(18,30),(1,22),(4,19),(3,21),(5,23),(2,20),(0,18)] 579338274 kc co ci)))&&(((H [(27,3),(15,21),(33,9),(1,15),(19,33),(25,19),(13,3),(7,13),(31,21),(0,33),(18,3),(24,1),(12,0),(6,31),(30,3),(2,9),(20,6),(26,7),(14,19),(8,7),(32,1),(4,3),(22,0),(28,2),(16,21),(10,1),(34,4),(5,21),(23,18),(29,20),(17,23),(11,19),(35,22)] 8915106 jc co ch)&&(H [(33,35),(34,35),(31,33),(3,5),(4,5),(1,3),(15,17),(13,16),(21,23),(19,22),(26,14),(29,13),(27,16),(24,12),(28,17),(25,15),(8,20),(11,19),(9,22),(6,18),(10,23),(7,21)] 5058560 jf co cl))&&((H [(25,7),(28,10),(27,9),(29,8),(26,6),(24,11),(13,7),(16,10),(15,9),(17,6),(14,11),(12,8),(32,35),(30,32),(20,23),(18,23),(1,19),(4,22),(3,21),(5,18),(2,23),(0,20)] 4527168 kc co ci)&&(H bh 852172800 fs J J))))&&((((H [(3,22),(4,21),(0,19),(1,18),(5,23),(2,20),(33,21),(34,22),(30,18),(31,19),(35,23),(32,20),(15,22),(16,21),(12,19),(13,18),(17,23),(14,20),(27,16),(28,15),(24,13),(25,12),(29,17),(26,14),(9,28),(10,27),(6,25),(7,24),(11,29),(8,26)] 715655808 gn J J)&&(H [(18,24),(6,12),(20,26),(8,14),(22,28),(10,16),(1,5),(13,11),(25,23),(19,29),(7,17),(31,35),(21,27),(9,15)] wt 715655808 J J))&&((d6 mw 12 14 (F 3575))&&((F 3575).all (fun a=>co.contains a))))&&(((d6 mw 12 14 (F 3959))&&((F 3959).all (fun a=>co.contains a)))&&((d6 mw 12 14 (F 4023))&&((F 4023).all (fun a=>co.contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g1:((((((d6 nf 11 14 cw)&&(d6 mw 12 14 (F 3063)))&&(((F 3063).all (fun a=>co.contains a))&&(d6 ke 11 14 dm)))&&(((dm.all (fun a=>ch.contains a))&&(d6 mw 12 14 co))&&((H [(14,26),(2,8),(16,28),(4,10),(29,16),(17,28),(23,22),(35,34),(11,4),(5,10),(24,17),(12,29),(18,23),(30,35),(6,5),(0,11),(25,12),(13,24),(19,18),(31,30),(7,0),(1,6),(27,13),(15,25),(21,19),(33,31),(9,1),(3,7)] 419432025 sr cv cx)&&(cv.all (fun a=>cl.contains a)))))&&((((H [(8,26),(10,28),(11,29),(7,25),(3,0),(15,12),(27,6),(21,18),(9,24),(33,30)] ff ff (F 3567) cv)&&(d6 ff 10 14 (F 3567)))&&((H ag ow et ch ch)&&(H [(6,12),(30,12),(8,14),(32,14),(10,16),(34,16),(1,5),(13,35),(25,29),(19,23),(7,17),(31,11),(3,5),(15,11),(27,29),(21,23),(9,35),(33,17)] vb kn ch cr)))&&(((H ag tr fm ch ch)&&(H [(1,3),(19,21),(25,27),(13,15),(7,33),(31,9),(0,3),(18,21),(24,27),(12,15),(6,9),(30,33),(2,3),(20,21),(26,27),(14,15),(8,33),(32,9),(34,10),(35,11)] rt fm ch ch))&&((H bt 47244820480 fm ch ch)&&(H [(7,25),(31,7),(0,3),(18,21),(24,9),(12,15),(6,33),(30,27),(2,3),(20,21),(26,33),(14,15),(8,27),(32,9),(10,28),(34,10),(11,29),(35,11)] kk nj ch ch)))))&&(((((H [(24,12),(0,18),(15,30),(27,30),(3,21),(9,27),(16,0),(34,3),(28,0),(4,22),(10,18),(13,24),(31,9),(25,6),(19,10),(1,28),(7,24),(14,19),(32,21),(26,18),(20,22),(2,20),(8,28),(17,25),(35,27),(29,24),(23,28),(5,26),(11,29)] ox kk cm ch)&&(H [(15,3),(33,9),(1,21),(25,1),(13,25),(7,1),(31,25),(0,3),(18,1),(24,9),(12,33),(6,0),(30,27),(2,33),(20,31),(26,24),(14,6),(8,30),(32,6),(4,9),(22,7),(28,6),(16,8),(10,6),(34,24),(5,27),(23,25),(29,28),(17,26),(11,24),(35,29)] sp nj cm ch))&&((H cf jm ox cm cm)&&(H [(9,27),(33,15),(7,25),(31,13),(0,3),(18,21),(24,9),(12,33),(6,27),(30,15),(4,2),(22,20),(28,8),(16,32),(10,26),(34,14),(5,0),(23,18),(29,6),(17,30),(11,24),(35,12)] te it cm cl)))&&(((H [(15,27),(9,15),(13,25),(7,25),(0,3),(18,21),(24,15),(12,9),(6,27),(30,33),(14,26),(8,14),(4,2),(22,20),(28,14),(16,8),(10,26),(34,32),(17,29),(11,29)] rf it cm cl)&&(H [(32,14),(16,26),(22,28),(34,20),(29,34),(17,32),(23,26),(35,32),(11,8),(5,2),(24,10),(12,11),(18,24),(30,8),(25,4),(13,5),(19,25),(31,2),(7,0),(27,28),(15,29),(21,27),(33,26),(9,24),(3,25)] xi ip cm cr))&&((H [(15,3),(33,9),(1,9),(19,21),(25,33),(13,3),(7,3),(31,27),(0,33),(18,21),(24,3),(12,31),(6,0),(30,3),(2,21),(26,18),(14,19),(8,26),(32,2),(4,3),(22,2),(28,0),(16,1),(10,27),(34,4),(5,27),(23,26),(29,24),(17,25),(11,29),(35,28)] 647495718 fs cm ch)&&(H [(21,3),(9,27),(33,15),(1,9),(19,33),(25,33),(13,3),(7,3),(31,27),(0,33),(18,1),(24,3),(12,31),(6,0),(30,3),(2,15),(20,13),(26,12),(14,13),(8,25),(32,1),(4,3),(22,2),(28,0),(16,1),(10,27),(34,4),(5,27),(23,26),(29,24),(17,25),(11,29),(35,28)] kv fs cm ch))))&&((((H [(21,3),(33,27),(1,15),(19,1),(25,1),(31,25),(0,9),(18,0),(24,0),(12,7),(30,24),(2,33),(20,3),(26,27),(14,31),(8,30),(32,3),(4,3),(22,2),(28,4),(16,1),(10,0),(34,27),(5,27),(23,26),(29,28),(17,25),(11,24),(35,29)] kp fs cm ch)&&(H [(27,21),(15,27),(9,27),(33,21),(1,9),(25,19),(7,13),(0,21),(18,13),(24,19),(12,19),(6,31),(30,18),(2,15),(20,13),(26,31),(14,13),(8,25),(32,12),(4,33),(22,32),(28,30),(16,31),(10,24),(34,30),(5,27),(23,26),(29,28),(17,25),(11,29),(35,24)] tw fm cm ch))&&((H [(33,27),(1,15),(31,25),(0,21),(12,19),(30,24),(2,33),(20,30),(14,31),(32,26),(4,9),(22,6),(28,8),(16,7),(34,28),(5,27),(23,24),(29,26),(17,25),(11,28),(35,29)] oz fm cm ch)&&(H [(9,27),(33,9),(1,21),(7,25),(31,7),(0,9),(18,7),(30,6),(2,33),(20,31),(26,30),(14,12),(8,24),(32,30),(4,15),(22,13),(28,14),(10,28),(34,12),(5,27),(23,25),(29,26),(17,28),(11,29),(35,24)] kw fb cm ch)))&&(((H [(15,27),(9,15),(33,27),(1,21),(13,25),(7,13),(31,25),(0,15),(18,13),(6,12),(30,24),(2,9),(20,7),(26,6),(14,30),(8,6),(32,24),(4,33),(22,31),(28,32),(16,26),(10,30),(34,26),(5,27),(23,25),(29,26),(17,28),(11,24),(35,29)] ve fb cm ch)&&(H [(15,3),(1,9),(19,33),(13,27),(7,25),(0,33),(18,27),(24,31),(12,1),(6,25),(30,25),(2,3),(20,2),(26,1),(14,21),(8,0),(32,27),(4,21),(22,20),(28,19),(16,22),(10,18),(34,26),(5,27),(23,26),(29,25),(17,28),(11,24),(35,29)] 85196805 ie cm ch))&&((H [(15,3),(33,21),(1,9),(19,27),(13,19),(7,25),(31,1),(0,33),(18,21),(24,31),(12,3),(6,19),(30,3),(2,3),(20,2),(26,1),(14,0),(8,27),(32,21),(4,21),(22,20),(28,19),(16,18),(10,26),(34,22),(5,27),(23,26),(29,25),(17,24),(11,29),(35,28)] 613416996 ie cm ch)&&(d6 lh 11 14 (F 3951)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b7:(((((((F 3951).all (fun a=>cm.contains a))&&(H [(15,21),(9,27),(33,21),(1,15),(13,19),(7,25),(0,33),(18,31),(24,25),(12,19),(6,7),(30,19),(2,27),(20,25),(14,24),(8,26),(32,7),(4,9),(22,7),(28,8),(16,6),(10,8),(34,20),(5,21),(23,19),(29,22),(17,18),(11,20),(35,23)] 85197120 jc co ch))&&((cw.all (fun a=>co.contains a))&&(H [(1,9),(19,3),(25,15),(13,21),(7,33),(31,27),(0,33),(18,9),(24,21),(12,3),(6,27),(30,15),(2,21),(20,15),(26,33),(14,27),(8,3),(32,9),(4,20),(22,14),(28,32),(16,26),(10,2),(34,8),(5,22),(23,16),(29,34),(17,28),(11,4),(35,10)] pm pf dk cw)))&&(((H [(27,21),(9,15),(33,3),(1,21),(19,21),(25,33),(13,9),(7,3),(31,15),(0,7),(18,9),(24,13),(12,1),(6,1),(30,0),(2,13),(20,15),(26,30),(14,12),(8,0),(32,14),(4,31),(22,33),(28,32),(16,30),(10,2),(34,32),(5,1),(23,3),(29,4),(17,0),(11,5),(35,2)] iq pl dd dk)&&(H [(21,3),(33,15),(1,9),(19,1),(13,1),(31,1),(0,3),(18,15),(24,27),(12,33),(6,1),(30,0),(2,27),(20,24),(14,24),(8,25),(32,24),(4,33),(22,12),(28,32),(16,30),(10,31),(34,30),(5,15),(23,16),(29,14),(17,16),(11,13),(35,12)] 654471207 jn dd cu))&&((H [(21,3),(1,15),(19,9),(7,13),(0,3),(18,0),(24,27),(12,9),(6,1),(30,33),(2,27),(20,24),(14,25),(8,25),(4,9),(22,6),(28,8),(16,7),(10,7),(34,31),(5,33),(23,30),(29,32),(17,34),(11,31)] rg jn dd cw)&&(H [(15,27),(9,15),(33,27),(13,25),(7,13),(31,25),(2,0),(20,18),(26,12),(14,24),(8,30),(32,6),(4,2),(22,20),(28,8),(16,32),(10,14),(34,26),(5,0),(23,18),(29,6),(17,30),(11,12),(35,24)] lf et cj ch))))&&((((H [(27,21),(9,15),(33,27),(25,19),(7,13),(31,25),(6,12),(2,0),(20,24),(26,30),(14,12),(8,6),(32,18),(28,22),(10,16),(34,28),(5,0),(23,30),(29,18),(17,6),(11,12),(35,24)] gn fs cj ch)&&(H [(8,11),(25,10),(26,29),(13,9),(16,27),(14,17),(31,8),(34,26),(33,14),(32,35),(19,11),(22,29),(21,17),(23,35),(20,23),(18,30),(1,6),(4,24),(3,12),(5,30),(2,18)] jf sh cj ci))&&((H [(1,3),(19,21),(25,27),(13,33),(7,15),(31,9),(6,12),(30,6),(2,3),(20,21),(26,27),(14,9),(8,33),(32,15),(10,16),(34,16),(5,0),(23,18),(29,24),(17,6),(11,30),(35,12)] tr fm cj ch)&&(H [(27,21),(15,27),(9,15),(33,27),(25,19),(13,25),(7,13),(31,25),(24,18),(12,18),(6,18),(30,12),(2,0),(20,30),(26,12),(14,18),(8,24),(32,6),(4,0),(22,12),(28,6),(16,24),(10,30),(34,18),(5,0),(23,6),(29,18),(17,30),(11,12),(35,24)] od fb cj ch)))&&(((H [(27,21),(9,15),(33,27),(25,19),(7,13),(31,25),(24,18),(30,24),(2,0),(20,18),(26,24),(14,6),(8,12),(32,30),(4,0),(22,24),(28,30),(16,12),(10,6),(34,18),(5,0),(23,30),(29,18),(17,6),(11,12),(35,24)] ic fb cj ch)&&(H [(15,27),(33,27),(13,25),(31,25),(12,24),(30,24),(2,0),(20,18),(26,30),(14,24),(8,6),(32,12),(4,2),(22,20),(28,14),(16,32),(10,8),(34,26),(5,0),(23,18),(29,12),(17,30),(11,6),(35,24)] gv fm cj ch))&&((da.all (fun a=>cj.contains a))&&(da.all (fun a=>cp.contains a))))))&&(((((cj.all (fun a=>a==dw||da.contains a))&&([4032,dw].all (fun r=>(dw::[4032]).contains r)))&&((H ad ee fa cs cj)&&(H bw ee ee cm cs)))&&(((H bg lp ll cj cr)&&(dd.all (fun a=>cm.contains a)))&&((dd.all (fun a=>cj.contains a))&&(H [(21,3),(27,3),(15,27),(9,3),(33,9),(19,1),(25,1),(13,25),(7,1),(31,7),(24,18),(12,0),(6,24),(30,12),(2,18),(20,12),(26,30),(14,24),(8,0),(32,6),(4,20),(22,14),(28,32),(16,26),(10,2),(34,8),(5,22),(23,16),(29,34),(17,28),(11,4),(35,10)] fw pf dc cw))))&&((((H [(27,21),(9,15),(25,19),(7,13),(24,18),(6,12),(26,20),(8,14),(4,2),(22,20),(28,26),(16,14),(10,8),(34,32),(5,2),(23,26),(29,20),(17,8),(11,14),(35,32)] gw fb ck ch)&&(H [(15,27),(33,15),(13,25),(31,13),(2,0),(20,18),(26,30),(14,24),(8,6),(32,12),(16,28),(34,16),(5,2),(23,20),(29,32),(17,26),(11,8),(35,14)] ga ga dc cu))&&((H [(24,30),(6,30),(15,24),(27,33),(16,6),(34,9),(28,33),(22,21),(4,3),(10,33),(13,18),(31,21),(25,22),(7,31),(14,30),(32,33),(26,34),(20,31),(2,3),(8,32),(17,0),(35,3),(29,4),(23,1),(11,2)] 36516134946 vr cy dn)&&(cy.all (fun a=>ch.contains a))))&&(((H [(32,34),(27,29),(26,28),(24,27),(23,30),(22,32),(21,35),(20,34),(19,31),(18,33),(17,18),(16,20),(15,23),(14,22),(13,19),(12,21),(9,11),(8,10),(6,9),(3,5),(2,4),(0,3)] iq jt dc cy)&&(H [(21,3),(15,27),(9,3),(33,15),(19,1),(13,25),(7,1),(31,13),(2,18),(20,6),(26,30),(14,24),(8,0),(32,12),(22,4),(16,28),(10,4),(34,16),(5,20),(23,8),(29,32),(17,26),(11,2),(35,14)] mx et dc cu))&&((H ay jo et cj ch)&&(dc.all (fun a=>cj.contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4:((((((H [(30,12),(6,30),(34,16),(10,34),(31,13),(7,31),(14,9),(32,15),(26,27),(20,21),(2,3),(8,33),(17,8),(35,14),(29,26),(23,20),(5,2),(11,32)] nl rt ck ch)&&(H [(9,15),(33,15),(1,3),(19,27),(25,21),(13,9),(7,33),(31,15),(6,12),(30,6),(2,0),(20,24),(26,18),(14,6),(8,30),(32,12),(4,1),(22,19),(28,25),(16,31),(10,13),(34,7),(5,1),(23,25),(29,19),(17,7),(11,31),(35,13)] lp jl da ct))&&((H [(31,32),(2,32),(5,34),(3,35),(0,2),(4,33),(1,30),(14,34),(12,4),(16,17),(13,3),(20,35),(23,17),(21,23),(18,5),(22,15),(19,12),(26,33),(29,15),(27,21),(24,3),(28,27),(25,18),(8,30),(11,12),(9,18),(6,0),(10,24),(7,6)] ut nn da ct)&&(H [(15,27),(12,24),(4,2),(22,20),(28,14),(16,26),(10,8),(34,32),(5,1),(23,19),(29,13),(17,25),(11,7),(35,31)] rg ut da da)))&&(((H [(21,3),(9,15),(1,15),(19,3),(25,33),(13,3),(7,9),(31,27),(0,3),(18,1),(24,33),(12,9),(6,0),(30,27),(2,33),(20,31),(14,24),(8,30),(32,26),(4,9),(22,7),(28,8),(16,6),(10,6),(34,24),(5,27),(23,25),(29,26),(17,28),(11,24),(35,29)] 55616471091 nn da ct)&&(H [(15,27),(33,15),(1,21),(13,25),(31,13),(0,27),(18,25),(12,24),(2,15),(20,13),(26,30),(14,12),(8,6),(32,14),(4,9),(22,7),(28,8),(16,6),(34,8),(5,33),(23,31),(29,32),(17,30),(11,34),(35,32)] fy il cp ch))&&((H [(22,21),(4,3),(34,33),(15,33),(16,34),(12,30),(13,31),(17,35),(14,32),(28,27),(9,34),(10,33),(6,30),(7,31),(11,35),(8,32)] gv jf cp cl)&&(H [(7,8),(13,14),(25,26),(31,32),(22,4),(23,5),(20,1),(19,2),(18,0),(21,3)] nm ia J J))))&&((((H [(27,3),(33,9),(1,9),(19,21),(25,3),(13,15),(7,3),(31,33),(0,33),(18,21),(24,31),(12,15),(6,3),(30,3),(2,3),(20,21),(26,1),(14,15),(8,0),(32,2),(4,21),(28,19),(10,18),(34,20),(5,15),(23,16),(29,13),(11,12),(35,14)] 5591061 oo J J)&&(H [(23,35),(21,33),(18,30),(19,31),(22,34),(20,32)] vm 5591061 J J))&&((H [(9,27),(33,15),(1,3),(19,21),(25,9),(13,33),(7,27),(31,15),(0,1),(18,19),(24,25),(12,13),(6,7),(30,31),(8,26),(32,14),(4,1),(22,19),(28,7),(16,31),(10,25),(34,13),(5,0),(23,18),(29,6),(17,30),(11,24),(35,12)] fy nj cj ch)&&(H [(25,10),(13,8),(16,26),(31,9),(34,27),(32,15),(19,11),(22,29),(21,35),(20,17),(1,6),(4,24),(3,30),(5,18),(2,12)] kx kx cj ci)))&&(((H ap iq gh cj ch)&&(H [(33,15),(30,12),(2,1),(20,19),(26,25),(14,31),(8,7),(32,13),(4,0),(22,18),(28,24),(16,12),(10,6),(34,30),(5,0),(23,18),(29,24),(17,30),(11,6),(35,12)] vn fm cj ch))&&((H [(33,34),(30,34),(29,33),(27,28),(23,31),(22,25),(21,22),(18,22),(17,32),(16,26),(15,16),(13,20),(12,16),(11,34),(10,28),(9,24),(8,16),(7,22),(6,10),(5,30),(4,24),(3,6),(2,12),(1,18),(0,6)] sk 49932 cj ci)&&(H [(27,21),(9,27),(33,9),(25,19),(7,25),(31,7),(6,18),(30,24),(26,20),(8,26),(32,8),(28,22),(10,28),(34,10),(5,0),(23,30),(29,18),(17,12),(11,24),(35,6)] o4 ie cj ch)))))&&(((((H az kv nz ch ch)&&(H ai li gh ch ch))&&((H ai wv jc ch ch)&&(H [(18,24),(6,24),(30,12),(20,26),(8,26),(32,14),(22,28),(10,28),(34,16),(23,29),(11,23),(19,25),(7,25),(31,13),(3,5),(15,35),(27,23),(21,11),(9,29),(33,17)] lj kn ch cr)))&&(((H [(9,27),(33,27),(0,1),(18,19),(24,7),(12,13),(6,31),(30,25),(2,0),(20,18),(26,6),(14,12),(8,30),(32,24),(10,28),(34,28),(11,29),(35,29)] kw fm ch ch)&&(H [(21,3),(15,27),(9,27),(19,1),(13,25),(7,25),(18,0),(12,24),(6,24),(14,26),(8,14),(4,20),(22,2),(28,14),(16,8),(10,26),(34,32),(23,5),(17,29),(11,29)] vd fb ch ch))&&((H [(7,8),(6,11),(25,26),(24,29),(34,16),(35,12),(32,13),(31,14),(30,17),(33,15),(22,4),(23,0),(20,1),(19,2),(18,5),(21,3)] mx ia J J)&&(H af oy ga J J))))&&((((H [(11,7),(6,11),(13,24),(16,28),(15,27),(17,25),(14,26),(12,29),(31,12),(34,16),(33,15),(35,13),(32,14),(30,17),(23,19),(18,23),(5,1),(0,5)] wx io J J)&&(db.all (fun a=>ch.contains a)))&&((db.all (fun a=>cm.contains a))&&(H [(33,15),(31,13),(32,14),(34,16),(5,0),(23,18),(29,24),(17,30),(11,6),(35,12)] ez ez cj ch)))&&(((H [(1,3),(19,15),(25,9),(13,21),(7,27),(31,33),(0,3),(18,21),(24,27),(12,15),(6,9),(30,33),(14,20),(8,26),(4,3),(22,15),(28,9),(16,21),(10,27),(34,33),(17,23),(11,29)] 749912064 fs ch ch)&&(H ar 766774080 je ch ch))&&((H [(9,15),(33,15),(1,21),(19,3),(25,27),(13,33),(7,15),(31,9),(6,12),(30,12),(8,14),(32,14),(4,20),(22,2),(28,26),(16,32),(10,14),(34,8),(5,18),(23,0),(29,24),(17,30),(11,12),(35,6)] ee lx cj ch)&&(H [(21,3),(27,3),(15,3),(9,27),(33,9),(25,1),(13,19),(7,13),(31,25),(24,0),(12,18),(6,12),(30,24),(20,2),(26,2),(14,2),(8,26),(32,8),(4,19),(22,31),(28,13),(16,1),(10,25),(34,7),(5,18),(23,30),(29,12),(17,0),(11,24),(35,6)] kp fs cj ch))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e5:((((((H [(16,15),(17,14),(32,15),(34,33),(31,16),(35,15),(26,17),(27,35),(28,31),(24,12),(25,17),(29,13),(20,28),(21,34),(22,34),(18,30),(19,35),(23,16),(2,29),(3,23),(4,35),(0,12),(1,17),(5,17),(8,24),(9,18),(10,30),(7,0),(11,12)] fw gx cj cl)&&(H [(21,3),(15,27),(9,27),(19,1),(13,25),(7,25),(12,24),(6,12),(20,2),(14,26),(8,26),(22,4),(16,28),(10,28),(5,18),(23,0),(29,12),(17,6),(11,24),(35,30)] 352321557 ie cj ch))&&(([63,es,dv,dw].all (fun r=>(dw::[63,es,dv]).contains r))&&(cj.all (fun a=>a==es||dc.contains a))))&&((([63,es,dv].all (fun r=>(es::[63,dv]).contains r))&&(cj.all (fun a=>a==dv||dd.contains a)))&&(([63,dv].all (fun r=>(dv::[63]).contains r))&&(cj.all (fun a=>a==63||de.contains a)))))&&((((d6 ei 11 14 dd)&&(d6 lh 11 14 dg))&&((dg.all (fun a=>cm.contains a))&&(H [(15,21),(33,21),(13,19),(31,19),(12,18),(30,18),(14,20),(32,20),(16,22),(34,22),(17,23),(35,23)] 221512512 km ct ct)))&&(((H [(7,25),(0,3),(18,21),(24,9),(12,15),(6,27),(30,33),(4,2),(22,20),(28,8),(16,14),(10,26),(34,32),(11,29)] en iv (F 3055) ct)&&(d6 en 10 14 (F 3055)))&&((d6 lh 11 14 db)&&(H [(34,35),(32,33),(30,31),(23,28),(22,29),(21,26),(20,27),(19,24),(18,25),(16,17),(14,15),(12,13),(11,29),(10,28),(9,27),(8,26),(7,25),(6,24),(5,28),(4,29),(3,26),(2,27),(1,24),(0,25)] wr vw cm ci)))))&&(((((H [(9,27),(1,21),(7,25),(0,9),(18,7),(6,24),(2,33),(20,31),(26,30),(8,26),(4,15),(22,13),(28,12),(10,28),(34,14),(5,27),(23,25),(29,24),(17,28),(11,29),(35,26)] 988520448 kg cm ch)&&(H [(30,18),(8,12),(32,20),(16,20),(10,18),(34,22),(5,4),(17,32),(29,28),(23,34),(11,30),(35,34),(13,2),(19,5),(7,0),(31,4),(3,25),(15,26),(21,29),(9,24),(33,28)] 460064475 ff cm cr))&&((H bu kb gx cm cl)&&(H ac md ei cr cj)))&&(((d6 md 11 14 dk)&&(dk.all (fun a=>cr.contains a)))&&((H [(15,27),(9,21),(33,3),(19,1),(25,19),(13,19),(7,13),(31,13),(24,18),(12,0),(6,12),(30,18),(2,9),(20,27),(26,33),(14,3),(8,15),(32,21),(4,24),(22,0),(28,6),(16,18),(10,30),(34,12),(5,27),(23,3),(29,9),(17,21),(11,33),(35,15)] 187478720 lc dh cz)&&(H [(9,21),(33,3),(1,21),(19,33),(25,27),(13,15),(7,19),(31,21),(0,25),(18,27),(6,25),(30,27),(2,7),(20,31),(26,6),(14,13),(8,7),(32,9),(4,32),(22,33),(28,30),(16,15),(10,31),(34,33),(5,14),(23,16),(29,12),(11,13),(35,15)] uh il cs ch))))&&((((H [(6,18),(30,6),(8,20),(32,8),(10,22),(34,22),(5,4),(17,16),(29,28),(23,34),(11,22),(35,10),(7,19),(31,19),(3,1),(15,13),(27,25),(21,31),(9,19),(33,7)] 11184768 ll cq cr)&&(H [(32,26),(8,20),(29,34),(17,16),(23,10),(35,28),(11,22),(5,4),(30,24),(6,18),(25,30),(13,12),(19,6),(31,24),(7,18),(1,0),(27,31),(15,13),(21,7),(33,25),(9,19),(3,1)] 596520960 ll cq cr))&&((H [(2,24),(4,18),(28,20),(5,30),(29,32),(23,34),(1,6),(25,8),(19,10),(31,11),(3,12),(27,14),(21,16),(9,13),(33,17)] 174720 kn cs cr)&&(H [(30,35),(34,33),(31,34),(0,5),(4,3),(1,4),(12,17),(20,14),(23,17),(21,16),(18,12),(22,13),(19,15),(24,29),(28,27),(25,28),(8,14),(11,12),(9,13),(6,17),(10,15),(7,16)] kw jf cs cl)))&&(((H [(3,21),(4,22),(0,18),(1,23),(5,20),(2,19),(33,21),(34,22),(30,18),(31,20),(35,19),(32,23),(15,21),(16,22),(12,18),(13,23),(17,20),(14,19),(27,21),(28,22),(24,18),(25,20),(29,19),(26,23),(9,15),(10,16),(6,12),(7,14),(11,13),(8,17)] 579477504 pg J J)&&(H [(18,24),(30,6),(2,0),(14,12),(26,6),(20,30),(8,18),(32,24),(4,0),(16,12),(28,24),(22,18),(10,6),(34,30),(5,0),(17,12),(29,30),(23,6),(11,24),(35,18),(1,0),(13,12),(25,6),(19,30),(7,18),(31,24),(3,1),(15,13),(27,7),(21,31),(9,19),(33,25)] tw kn cq cr))&&((H [(6,18),(30,6),(8,20),(32,8),(10,22),(34,10),(11,23),(35,11),(7,19),(31,19),(3,1),(15,13),(27,25),(21,31),(9,19),(33,7)] 2663040 kn cq cr)&&(dh.all (fun a=>cs.contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6:((((((dh.all (fun a=>cq.contains a))&&(d6 r2 10 14 dh))&&((d6 ei 11 14 dc)&&(H bl jm il ck ch)))&&(((H [(15,27),(9,27),(13,25),(7,25),(12,24),(6,24),(14,26),(8,14),(4,2),(22,20),(28,14),(16,8),(10,26),(34,32),(17,29),(11,29)] mi fb ch ch)&&(H an so gj ck ch))&&((H bl gj gj ck ch)&&(H cb ui eu ck ck))))&&((((cy.all (fun a=>cp.contains a))&&([dv,dw].all (fun r=>(dw::[dv]).contains r)))&&((H [(15,27),(12,24),(14,26),(16,28),(5,1),(23,19),(29,13),(17,25),(11,7),(35,31)] ee ee cq ch)&&(H ag 44711451200 il ch ch)))&&(((H ad ee fa cp ch)&&(H ad ee fa ci cn))&&((H [(12,16),(13,16),(30,34),(31,34),(26,32),(27,33),(28,31),(24,34),(25,30),(29,35),(20,14),(21,15),(22,13),(18,16),(19,12),(23,17),(0,4),(1,0),(6,10),(7,6)] lf ia J J)&&([63,es,dv,dw,dy,ea,ed].all (fun r=>(63::[es,dv,dw,dy,ea,ed]).contains r))))))&&((((([es,dv,dw,dy,ea,ed].all (fun r=>(dv::[es,dw,dy,ea,ed]).contains r))&&([es,dw,dy,ea,ed].all (fun r=>(dw::[es,dy,ea,ed]).contains r)))&&(([es,dy,ea,ed].all (fun r=>(es::[dy,ea,ed]).contains r))&&([dy,ea,ed].all (fun r=>(ed::[dy,ea]).contains r))))&&((([dy,ea].all (fun r=>(ea::[dy]).contains r))&&([dy].all (fun r=>(dy::[]).contains r)))&&((H [(9,15),(33,9),(1,21),(19,3),(25,27),(13,9),(7,33),(31,15),(6,12),(30,6),(8,14),(32,8),(4,20),(22,2),(28,26),(16,8),(10,32),(34,14),(5,18),(23,0),(29,24),(17,6),(11,30),(35,12)] lx ee J J)&&(H ar iv en ck cn))))&&((((H [(5,4),(23,22),(29,28),(17,16),(11,10),(35,34)] ln fm cn ch)&&(H ay jo et J J))&&((H [(9,15),(33,15),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(6,12),(30,6),(2,3),(20,21),(26,27),(14,9),(8,33),(32,15),(4,2),(22,20),(28,26),(16,8),(10,32),(34,14),(5,0),(23,18),(29,24),(17,6),(11,30),(35,12)] kk fy ck cn)&&(H [(6,12),(9,15),(10,16),(7,13),(17,8),(35,32),(29,26),(23,20),(5,2),(11,14)] rt rt ck ch)))&&(((H [(15,27),(9,15),(33,15),(13,25),(7,13),(31,13),(12,24),(6,24),(30,6),(2,0),(20,18),(26,6),(14,24),(8,30),(32,12),(16,28),(10,16),(34,16),(5,2),(23,20),(29,8),(17,26),(11,32),(35,14)] kd fm ck ch)&&(dg.all (fun a=>ck.contains a)))&&((H [(26,27),(25,27),(23,35),(22,34),(21,31),(20,33),(19,32),(18,30),(14,15),(13,15),(11,35),(10,34),(9,32),(8,31),(7,33),(6,30),(2,3),(1,3)] uy uh cs cs)&&(df.all (fun a=>ck.contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f5:((((((df.all (fun a=>cs.contains a))&&([4032,es,dv,dw].all (fun r=>(es::[4032,dv,dw]).contains r)))&&(([4032,dv].all (fun r=>(dv::[4032]).contains r))&&(H [(27,21),(9,15),(25,19),(7,13),(2,0),(20,24),(26,18),(14,6),(8,12),(32,30),(4,2),(22,20),(28,26),(16,14),(10,8),(34,32),(5,2),(23,26),(29,20),(17,8),(11,14),(35,32)] tu je ck ch)))&&(((H br jo kx cp ci)&&(H br ln sk cp ci))&&((H [(22,21),(19,22),(20,19),(4,3),(1,4),(2,1),(34,33),(31,33),(32,33),(15,31),(16,32),(12,30),(13,33),(17,35),(14,34),(28,27),(25,28),(26,25),(9,32),(10,33),(6,30),(7,34),(11,35),(8,31)] jx jf cp cl)&&(H [(19,22),(20,22),(3,19),(1,4),(33,23),(34,5),(31,34),(32,34),(15,18),(16,0),(13,16),(17,30),(14,16),(27,22),(28,4),(24,16),(25,2),(29,34),(26,28),(9,20),(10,2),(6,14),(7,26),(11,32),(8,26)] o4 pg J J))))&&((((H [(9,10),(11,9),(27,28),(29,27),(15,16),(17,15),(19,31),(22,33),(21,35),(23,34),(20,32),(18,30),(1,31),(4,35),(3,34),(5,33),(2,32),(0,30)] fm sk cp ci)&&(H [(9,21),(1,9),(7,19),(0,27),(18,25),(6,18),(2,33),(20,31),(26,30),(8,20),(4,21),(22,19),(28,18),(16,13),(10,22),(34,20),(5,15),(23,13),(29,12),(11,16),(35,14)] jm fy cu cu))&&((ck.all (fun a=>a==ex||cw.contains a))&&([ex,dw].all (fun r=>(ex::[dw]).contains r))))&&((([dw].all (fun r=>(dw::[]).contains r))&&(d6 gg 12 14 df))&&((H [(27,21),(9,27),(33,21),(1,21),(7,25),(31,19),(0,9),(18,31),(24,25),(12,13),(6,31),(30,7),(2,15),(20,12),(26,13),(8,26),(32,13),(4,27),(22,24),(28,31),(16,26),(10,28),(34,25),(5,33),(23,30),(29,31),(17,32),(11,34),(35,31)] ek iv (F 3067) ct)&&(d6 ek 10 14 (F 3067))))))&&(((((d6 ke 11 14 dq)&&(H [(33,3),(1,33),(19,33),(25,27),(13,15),(7,9),(31,21),(0,25),(18,27),(30,27),(2,7),(20,9),(26,6),(32,9),(4,31),(22,33),(28,30),(16,15),(10,32),(34,33),(5,13),(23,16),(29,12),(11,14),(35,15)] kk il cs ch))&&((H bp 44034333248 ib ch ch)&&(H [(32,26),(28,20),(34,20),(4,34),(29,14),(23,16),(35,14),(5,35),(24,32),(12,5),(18,4),(30,2),(6,8),(0,32),(25,30),(13,35),(19,34),(31,32),(7,8),(1,31),(27,6),(15,11),(21,10),(33,8),(3,7)] uo r4 J J)))&&(((H [(0,19),(30,21),(31,3),(15,34),(12,22),(13,4),(27,32),(28,14),(24,20),(25,2),(9,35),(10,17),(6,23),(7,5),(8,29)] 60144455168 uo J J)&&(H [(33,9),(1,3),(19,27),(25,15),(13,21),(7,9),(31,33),(24,18),(12,18),(2,3),(20,15),(26,21),(14,27),(8,33),(32,9),(4,0),(22,12),(28,18),(16,24),(10,30),(34,6),(29,23),(17,29),(35,11)] 44023582720 ie ch ch))&&((H [(15,27),(33,21),(1,3),(19,9),(25,33),(13,27),(7,25),(31,27),(18,1),(24,3),(12,1),(6,1),(30,3),(2,30),(20,15),(26,33),(14,9),(8,31),(32,33),(4,6),(22,13),(28,8),(16,7),(10,7),(34,9),(5,12),(23,16),(29,14),(17,16),(11,13),(35,15)] mt kl cs ch)&&(H [(29,35),(28,34),(27,33),(26,32),(25,30),(24,31),(18,19),(12,13),(6,7),(0,1)] uz uh cs cs))))&&((((H [(21,3),(33,15),(1,9),(19,1),(25,1),(13,25),(31,1),(0,3),(18,15),(24,33),(12,27),(6,1),(30,0),(2,33),(20,12),(26,30),(14,24),(8,31),(32,30),(4,27),(22,14),(28,26),(16,28),(10,25),(34,24),(5,15),(23,16),(29,14),(17,16),(11,13),(35,12)] rv kl cs ch)&&(d6 md 11 14 (F 3581)))&&(((F 3581).all (fun a=>cr.contains a))&&(H ac uw lh cl cm)))&&(((d6 uw 11 14 (F 3965))&&((F 3965).all (fun a=>cl.contains a)))&&((H cc 16357786575 ff cv cv)&&(d6 rp 11 14 cv))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g2:((((((d6 iv 10 14 ct)&&(H ar en iv (F 3069) ct))&&((d6 en 10 14 (F 3069))&&(d6 ke 11 14 dl)))&&(((dl.all (fun a=>ch.contains a))&&(d6 uw 11 14 cl))&&((d6 md 11 14 (F 3551))&&((F 3551).all (fun a=>cr.contains a)))))&&((((H af 38177487040 gj cz cu)&&(d6 38177487040 10 14 cz))&&((d6 ei 11 14 da)&&(d6 fy 9 14 cu)))&&(((H [(15,27),(33,15),(13,25),(31,25),(0,19),(18,1),(24,13),(12,31),(6,7),(30,25),(2,18),(20,0),(26,12),(14,30),(8,6),(32,24),(4,20),(22,2),(28,14),(16,32),(10,8),(34,26),(5,21),(23,3),(29,15),(17,33),(11,9),(35,27)] gz r2 (F 3039) dh)&&(d6 gz 10 14 (F 3039)))&&((H [(19,22),(23,18),(20,23),(3,22),(1,4),(5,0),(2,0),(33,23),(34,0),(31,5),(32,35),(15,20),(16,31),(12,32),(13,2),(17,30),(14,32),(27,18),(28,13),(24,12),(25,0),(29,24),(26,30),(9,19),(10,1),(6,13),(7,1),(11,25),(8,31)] il fy cy cu)&&(d6 il 9 14 cy)))))&&(((((H bj um re cp cq)&&(H [(27,21),(15,27),(9,15),(33,21),(1,21),(7,25),(31,19),(0,9),(18,31),(24,13),(12,25),(6,31),(30,7),(2,27),(20,24),(26,31),(14,26),(8,25),(32,25),(4,15),(22,12),(28,32),(16,14),(10,16),(34,13),(5,33),(23,30),(29,31),(17,32),(11,34),(35,31)] ek en cp ch))&&((H [(12,15),(30,33),(24,27),(20,26),(21,27),(22,28),(18,24),(19,25),(23,29),(0,3),(8,26),(9,24),(10,28),(6,27),(7,25),(11,29)] kz ek cp cp)&&(H ax ra eu cp ck)))&&(((H [(10,7),(11,7),(8,11),(29,28),(26,25),(13,28),(16,26),(15,27),(17,25),(14,29),(12,24),(34,31),(35,31),(32,35),(22,19),(23,19),(20,23),(4,1),(5,1),(2,5)] kp fw J J)&&(H [(29,20),(17,32),(23,26),(35,14),(11,2),(5,8),(24,28),(12,16),(18,22),(30,34),(6,10),(0,4),(25,18),(13,30),(19,24),(31,12),(7,0),(1,6),(27,22),(15,34),(21,28),(33,16),(9,4),(3,10)] kx jw J J))&&((H ap iq gh J J)&&(H [(21,3),(27,3),(33,9),(19,1),(25,1),(31,7),(18,0),(24,18),(20,2),(26,20),(4,18),(22,24),(28,0),(16,12),(10,30),(34,6),(5,20),(23,26),(29,2),(17,14),(11,32),(35,8)] 5452595205 jq J J))))&&((((H ac vg ja J J)&&(d6 md 11 14 cr))&&((H [(8,26),(10,28),(11,29),(7,25),(27,6),(15,12),(21,18),(33,30),(9,24),(3,0)] ox re cq cq)&&(H [(27,21),(9,3),(1,27),(19,3),(25,9),(13,33),(7,21),(31,15),(0,9),(18,27),(24,21),(12,15),(6,3),(30,33),(2,19),(20,7),(26,1),(14,31),(8,25),(32,13),(4,21),(22,9),(28,3),(16,33),(10,27),(34,15),(5,20),(23,8),(29,2),(17,32),(11,26),(35,14)] kz eu cq ck)))&&(((H [(33,21),(30,18),(2,1),(20,31),(26,25),(14,13),(8,7),(32,19),(34,22),(35,23)] sd eu cq ck)&&(H af 46892497600 fg cq ck))&&((H [(21,3),(27,3),(1,21),(19,27),(25,3),(13,33),(7,9),(31,15),(18,0),(24,18),(2,19),(20,25),(26,1),(14,31),(8,7),(32,13),(4,18),(22,24),(28,0),(16,30),(10,6),(34,12),(5,20),(23,26),(29,2),(17,32),(11,8),(35,14)] ek eu cq ck)&&(d6 ei 11 14 cj))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g3:((((((d6 gg 12 14 ck)&&(H [(20,14),(8,14),(2,8),(10,22),(4,16),(11,23),(5,17),(24,29),(12,23),(18,5),(30,35),(6,17),(0,11),(25,28),(13,22),(19,4),(31,34),(7,16),(1,10),(21,15),(9,15),(3,9)] 956534841 ku cn cq))&&((H [(14,26),(12,24),(25,16),(13,28),(19,22),(31,34),(7,10),(1,4),(27,17),(15,29),(21,23),(33,35),(9,11),(3,5)] 15179328 ku cn cq)&&(H cb wy ej J J)))&&(((H [(11,7),(8,9),(6,10),(25,11),(28,10),(27,11),(29,9),(26,6),(24,8),(13,24),(16,8),(15,11),(17,6),(14,10),(12,11),(31,29),(34,8),(33,17),(35,11),(32,35),(30,10),(19,26),(22,32),(21,14),(23,8),(20,32),(18,34),(1,28),(4,22),(3,16),(5,10),(2,34),(0,4)] 6555200 kc cn ci)&&(d6 ke 11 14 ch))&&((H [(9,15),(33,9),(1,3),(19,21),(25,27),(13,9),(7,33),(31,15),(6,12),(30,6),(8,14),(32,8),(4,2),(22,20),(28,26),(16,8),(10,32),(34,14),(5,0),(23,18),(29,24),(17,6),(11,30),(35,12)] tc ee J J)&&(H aj 922972215 oq ci cn))))&&((((H [(1,19),(4,22),(3,21),(5,23),(2,20),(0,18)] pw ni J J)&&(H bq uf ie ch ch))&&((H be me gh ch ch)&&([dv,dw].all (fun r=>(dv::[dw]).contains r))))&&(((H aj pp fl cs ch)&&(H ah 889409589 lv J J))&&((H az kv nz J J)&&(H ai li gh J J)))))&&((((([dy,ed].all (fun r=>(ed::[dy]).contains r))&&(H [(21,3),(9,27),(19,1),(7,25),(18,0),(6,24),(20,2),(8,26),(22,4),(10,28),(23,5),(11,29)] 872628276 fs J J))&&((H [(21,3),(1,27),(19,1),(0,9),(18,0),(24,7),(2,33),(20,2),(26,31),(8,30),(4,3),(22,4),(28,1),(16,15),(10,0),(34,2),(5,15),(23,16),(29,13),(11,12),(35,14)] sl gh J J)&&(H ac md ei J J)))&&(((H [(21,3),(27,3),(9,21),(33,3),(25,1),(13,21),(7,19),(0,7),(18,25),(24,31),(12,9),(6,7),(30,1),(2,24),(20,0),(26,0),(14,27),(8,25),(32,30),(4,0),(22,2),(28,30),(16,3),(10,1),(34,4),(5,30),(23,32),(29,34),(17,33),(11,31),(35,34)] gz fa cl cj)&&(H [(21,3),(19,1),(31,21),(0,1),(18,0),(24,25),(12,13),(6,7),(30,3),(2,25),(20,24),(32,27),(4,13),(22,12),(28,14),(34,15),(5,7),(23,6),(29,8),(17,10),(35,9)] la kl cl ch))&&((H [(15,12),(3,0),(28,10),(29,11),(26,8),(25,7),(24,9),(27,6),(33,30),(21,18)] gz ee J J)&&(H ag ow et J J))))&&((((H bL 61203287673 rc J J)&&([63,4032,es,dw].all (fun r=>(dw::[63,4032,es]).contains r)))&&(([63,4032,es].all (fun r=>(4032::[63,es]).contains r))&&([63,es].all (fun r=>(es::[63]).contains r))))&&(((H ac 64340865083 fj J J)&&(H ae 249660 lv J J))&&((H [(2,20),(28,26),(16,14),(22,20),(34,32),(10,8),(4,2),(5,23),(0,18),(25,26),(13,14),(19,2),(31,32),(7,8),(1,20),(3,21)] ra iw J J)&&(H [(24,12),(18,24),(6,18),(26,14),(20,26),(8,20),(4,0),(16,18),(28,6),(22,12),(10,24),(34,30),(5,2),(17,26),(29,20),(23,8),(11,14),(35,32),(1,5),(13,29),(25,23),(19,11),(7,17),(31,35),(3,0),(15,24),(27,18),(21,6),(9,12),(33,30)] 630610240 r4 J J))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g4:((((((H [(33,21),(1,33),(31,19),(0,15),(18,13),(30,18),(2,27),(20,25),(14,24),(32,20),(4,9),(22,7),(28,8),(16,6),(34,22),(5,21),(23,19),(29,20),(17,18),(11,22),(35,23)] 357913920 lw J J)&&(H [(1,21),(19,3),(25,9),(13,15),(7,27),(31,33),(0,25),(18,7),(24,19),(12,13),(6,1),(30,31),(2,27),(20,9),(26,21),(14,15),(8,3),(32,33),(22,4),(10,28),(5,28),(23,10),(29,22),(17,16),(11,4),(35,34)] mt jp J J))&&((H ae 1006882620 jp J J)&&(H [(27,21),(9,3),(25,19),(7,1),(0,7),(18,25),(24,19),(12,13),(6,1),(30,31),(2,6),(20,24),(26,18),(14,12),(8,0),(32,30),(5,10),(23,28),(29,22),(17,16),(11,4),(35,34)] rv jp J J)))&&(((H [(23,35),(17,29),(9,11),(27,29),(33,35),(21,23),(15,17),(3,5),(18,30),(12,24),(7,11),(25,17),(31,23),(19,35),(13,29),(1,5),(22,34),(16,28),(20,32),(14,26)] ng rv J J)&&(H [(10,16),(22,34),(12,11),(24,29),(30,23),(6,17),(18,35),(0,5),(14,17),(26,29),(32,35),(8,11),(20,23),(2,5),(13,11),(25,29),(31,23),(7,17),(19,35),(1,5),(9,15),(21,33)] la mt J J))&&((H bo 988524160 jp J J)&&(H al 1022611200 jp J J))))&&((((H [(27,21),(15,27),(9,21),(33,9),(1,3),(19,21),(25,27),(13,15),(7,9),(31,33),(0,3),(18,33),(24,21),(12,9),(6,27),(30,15),(2,0),(20,12),(26,30),(14,24),(8,18),(32,6),(4,3),(22,15),(28,33),(16,27),(10,21),(34,9),(5,4),(23,16),(29,34),(17,28),(11,22),(35,10)] 62174760960 jp J J)&&(H [(33,27),(1,3),(19,9),(25,27),(13,21),(7,15),(31,33),(30,24),(2,3),(20,15),(26,33),(14,9),(8,21),(32,27),(4,0),(22,12),(28,30),(16,6),(10,18),(34,24),(5,4),(23,16),(29,34),(17,10),(11,22),(35,28)] kl jp J J))&&((H af 869219520 jp J J)&&(H ah 889412981 jp J J)))&&(((H cf mh ia J J)&&(H [(1,27),(0,9),(24,7),(2,33),(26,31),(8,30),(4,21),(28,19),(10,18),(34,20),(5,15),(23,16),(29,13),(11,12),(35,14)] jk gh J J))&&((H be me gh J J)&&(H ae 64424759100 fl J J)))))&&(((((H bo 62292471424 fl J J)&&(H al 64440487680 fl J J))&&((H af 55630049280 fl J J)&&(H ah pp fl J J)))&&(((H [(5,23),(0,18),(7,9),(25,27),(31,33),(19,3),(13,15),(1,21),(4,22),(2,20)] 426086400 ir J J)&&(H [(5,23),(4,22),(3,21),(2,20),(1,19),(0,18)] 6657600 ts J J))&&((H [(33,35),(30,35),(31,34),(3,5),(0,5),(1,4),(13,16),(21,23),(18,23),(19,22),(26,14),(29,12),(27,17),(24,15),(28,16),(25,13),(8,14),(11,15),(9,12),(6,17),(10,13),(7,16)] 14913024 nh J J)&&(H bp wu f0 J J))))&&((((H [(31,34),(2,31),(1,4),(14,35),(16,5),(13,16),(20,34),(23,16),(21,3),(18,0),(22,4),(19,22),(26,33),(29,15),(28,3),(25,21),(8,30),(11,12),(9,24),(10,0),(7,18)] 956538432 wu J J)&&(H ah wp ru J J))&&((H ac 49392315310 ez J J)&&(H cc ux it J J)))&&(((H [(30,12),(34,16),(31,13),(32,14),(17,33),(35,15),(29,27),(23,21),(5,3),(11,9)] 12250030 ux J J)&&(H [(34,30),(33,30),(16,12),(15,12),(4,0),(3,0),(22,18),(21,18),(28,24),(27,28),(6,28),(11,29),(10,27),(9,24),(8,26),(7,25)] te 12250030 J J))&&((H ar rf fr J J)&&(H [(27,21),(33,9),(25,19),(7,25),(31,19),(0,3),(18,9),(24,33),(12,15),(6,27),(30,21),(26,20),(8,26),(32,20),(28,22),(10,28),(34,22),(29,23),(11,29),(35,23)] 528347167 mq J J))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j2:(((((H [(27,21),(33,21),(25,19),(31,19),(24,18),(30,18),(26,20),(32,20),(28,22),(34,22),(29,23),(35,23)] 8255455 mq J J)&&(H ac 33806217247 mq J J))&&((H [(8,26),(28,26),(16,14),(22,32),(34,2),(10,8),(4,20),(35,23),(11,29),(5,35),(30,18),(0,18),(25,8),(13,14),(19,2),(31,20),(7,26),(1,32),(27,6),(15,12),(21,0),(33,18),(9,24),(3,30)] 620910949 r4 J J)&&(H [(1,27),(19,9),(25,21),(13,15),(7,3),(31,33),(0,25),(18,7),(24,19),(12,13),(6,1),(30,31),(2,24),(20,6),(26,18),(14,12),(8,0),(32,30),(22,4),(10,28),(5,28),(23,10),(29,22),(17,16),(11,4),(35,34)] 1005563963 ob J J)))&&(((H [(0,7),(18,25),(24,19),(12,13),(6,1),(30,31),(2,9),(20,27),(26,21),(14,15),(8,3),(32,33),(5,10),(23,28),(29,22),(17,16),(11,4),(35,34)] 15711995 ob J J)&&(H ac 1040445374 ob J J))&&((H ac 973319866 f6 J J)&&(H [(34,35),(32,33),(28,29),(26,27),(22,23),(20,21),(16,17),(14,15),(5,10),(4,11),(3,8),(2,9),(1,7),(0,6)] ul ts J J))))&&((((H ah ur gh J J)&&(H ac 67612434494 iu J J))&&((H [(27,21),(9,21),(33,21),(25,19),(7,19),(31,19),(24,18),(6,18),(30,18),(26,20),(8,20),(32,20),(28,22),(10,22),(34,22),(29,23),(11,23),(35,23)] 6123543 lm J J)&&(H ac 1056694334 ke J J)))&&(((H ac oj ep J J)&&(H ae 65431392060 po J J))&&((H [(8,11),(9,7),(16,6),(17,6),(14,16),(15,13),(4,11),(5,10),(2,4),(1,7),(0,16),(3,9),(28,7),(29,9),(26,3),(24,15),(27,25),(34,11),(35,11),(32,5),(31,29),(30,17),(33,7),(22,31),(23,7),(20,1),(19,25),(18,13),(21,19)] fa ee J J)&&(H [(28,26),(16,14),(22,20),(34,32),(10,8),(4,2)] 51266718703 ef J J)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j6:(((((a3 fb 51543803904 8389632 255 0 0 3 Ov)&&(a3 jb ro wh gq 32 33 5 Ow))&&((a3 f0 rl wf fc 32 34 8 Ox)&&(a3 fs vt s4 gq 0 0 6 Oy)))&&(((a3 sv 4200448 8848448 kt 0 0 5 Nf)&&(a3 1820 532 1288 511 0 0 3 Ng))&&((a3 jc 18432 197888 255 0 0 4 Nh)&&(a3 kc 536870928 268632096 255 0 0 4 Ni))))&&((((a3 kg vu 8586402 el er 0x8e38e4922861 8 Hl)&&(a3 kg vu 8586402 el fq 0x238e4922861 8 Hm))&&((a3 et ml si gq 32 33 5 Nj)&&(a3 gz 53687134736 8590132394 dz eo 0x9a69249658e3861 10 Nk)))&&(((a3 km 4311745024 vv kt 32 34 7 Nl)&&(a3 sk 20500 65537 255 0 0 4 Nm))&&((a3 fs vt s4 gq 32 33 5 Nn)&&(a3 ka 19344142352 1375797251 fc gk 0x8a38e1 8 No)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j7:(((((a3 ee gu kq dz fq 0x25924961862 10 Np)&&(a3 et ml si gq 0 0 6 Nq))&&((a3 fm 38654726144 1073872896 255 0 0 4 Nr)&&(a3 jv 52093257728 1342178368 gq 32 33 5 Nx)))&&(((a3 il 39208376320 1140982080 el fh 0x228e38e38e3861 8 Ns)&&(a3 jn ri wd fc fv 0x238e38e1 8 Nt))&&((a3 ie 5244928 8389888 511 0 0 4 Nu)&&(a3 o0 36507224064 162 511 0 0 3 Nv))))&&((((a3 ua 1104384 10879296 fc fv 0x248e38e3 8 Nw)&&(a3 oo 55839819776 8389888 kt 32 32 4 Ny))&&((a3 jk 55839838208 1082589184 el 2080 2209 7 Nz)&&(a3 rm 36507232256 131234 65535 32 33 5 Oa)))&&(((a3 je 557844992 413402176 el gk 0x8618a2 7 El)&&(a3 nf 55839873536 9674622272 ev eb 0x8e59659a68e39228a2 11 Ob))&&((a3 mt 4762128 10683562 dr 32 32 9 Oc)&&(a3 ep gl kr dt 32 34 10 Od)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j8:(((((a3 ib 36507236352 1073873123 el 32 32 7 Bz)&&(a3 kf 5265408 8848704 el fo 0x8e38e3861 8 Cl))&&((a3 ek gm ks dr ey xt 9 Hh)&&(a3 ek gm ks dr eb 0x8e3924924924924862 9 Hi)))&&(((a3 ep gl kr dt 32 32 10 Ca)&&(a3 ep gl kr dt 32 34 10 Cb))&&((a3 ep gl kr dt 2080 2081 10 Cc)&&(a3 jb ro wh gq 32 32 4 Cd))))&&((((a3 iy 36507746304 1082392611 kt 0 0 3 Cg)&&(a3 lw 553670656 335742272 el jd 0x22860 6 Ce))&&((a3 f6 ly ph ew eo 0x7e49249218628a2 8 Hk)&&(a3 f6 ly ph ew eb 0x8e38e49249218628a2 8 Hy)))&&(((a3 f6 ly ph ew eo 0x8e49249218628a2 8 Ij)&&(a3 f6 ly ph ew fh 0x249249218628a2 8 Ik))&&((a3 sh 4726800 65538 255 0 0 4 Cf)&&(a3 rk 36507758592 1082523683 el jd 0x228a1 6 Ch)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j9:(((((a3 pv 53691822096 1082589219 dz fq 0x218e48628a3 8 Ci)&&(a3 ek gm ks dr eo 0x8239248618a28a2 8 Hj))&&((a3 ek gm ks dr eb 0x8e38e39248618a28a2 8 Hx)&&(a3 ek gm ks dr eo 0x7e39248618a28a2 8 Il)))&&(((a3 ek gm ks dr fh 0x239248618a28a2 8 Im)&&(a3 gh pu s4 el 32 32 6 Cj))&&((a3 ep gl kr dt eo 0x8e38e4965961861 10 Ck)&&(a3 nv 2164261376 9831448779 0x7ffffff 2080 2145 6 Cm))))&&((((a3 jg tx xc ew fo 0x8a49228a0 9 Cn)&&(a3 sc 16830996 469828937 dr fh 0x259249249228a0 9 Co))&&((a3 tm 16839188 503383499 dx 2080 2080 10 Cp)&&(a3 gy tj xg ew gk 0x8a28a1 8 Cq)))&&(((a3 sj 558369296 446956779 pi er 0x8e4924921861 10 Cr)&&(a3 ef fe fx du 32 32 11 Cs))&&((a3 ef fe fx du 2080 2210 11 Ct)&&(a3 ty 4200464 8848481 mz jd 0x22821 6 Cu)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k0:(((((a3 ff mr rr ji em 0x218a2924924924922 9 Hb)&&(a3 ff mr rr ji eo 0x8a2924924924922 9 Hc))&&((a3 ef fe fx du 2080 2145 11 Cv)&&(a3 gi py vp fc 32 32 8 Cw)))&&(((a3 eu jz nx dr 32 32 9 Cx)&&(a3 lc 54223970320 302186530 fc jd 0x228e3 8 Cy))&&((a3 eu jz nx dr 32 32 9 Cz)&&(a3 eu jz nx dr 32 33 9 Da))))&&((((a3 eu jz nx dr fq 0x228a4924924 9 Db)&&(a3 ef fe fx du 2080 2145 11 Dc))&&((a3 ef fe fx du 32 33 11 Dd)&&(a3 ef fe fx du 32 34 11 De)))&&(((a3 ef fe fx du 32 33 11 Df)&&(a3 it 53691812368 8600421546 dz fo 0x8a28a28a2 9 Dg))&&((a3 ef fe fx du 32 33 11 Dh)&&(a3 ef fe fx du 32 34 11 Di)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k3:(((((a3 kh tk xd el fv 0x238e3820 7 Dj)&&(a3 tg 554174464 42205411 mz 32 32 6 Dk))&&((a3 kh tk xd el fv 0x228a2820 6 Dl)&&(a3 rz 541067264 277021696 32767 32 32 4 Dm)))&&(((a3 gy tj xg ew oa uc 9 Dn)&&(a3 ef fe fx du 32 33 11 Do))&&((a3 fr ju oi dz f4 wo 8 Hq)&&(a3 fr ju oi dz ey xq 8 If))))&&((((a3 fr ju oi dz fu xj 8 In)&&(a3 fr ju oi dz eb 0x9249218618a28a28a2 8 Io))&&((a3 ef fe fx du gf sx 11 Dp)&&(a3 a7 ft gc ds fo 0x8a38e3925 14 Dq)))&&(((a3 ub 1603588 8782307 dr fo 0x9228a28a2 9 Dr)&&(a3 ke vs 8848867 dt eo 0x9a69a49218a28a2 11 Ds))&&((a3 jj 52093258256 10066330729 dr 32 32 9 Dt)&&(a3 fa ij lu dz 32 32 9 Du)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k4:(((((a3 jg tx xc ew fv 0x228a38e3 8 Dv)&&(a3 lv 558911488 344391680 fc gk 0x861861 7 Dw))&&((a3 lk 19327398416 9663743179 dr fo 0x9218a28a0 8 Dx)&&(a3 ej fk f2 dx fo 0x9658618e0 10 Dy)))&&(((a3 ej fk f2 dx fq 0x209258618e0 10 Dz)&&(a3 ej fk f2 dx 2080 2145 10 Ea))&&((a3 ej fk f2 dx 32 32 10 Eb)&&(a3 ej fk f2 dx 32 32 10 Ec))))&&((((a3 ej fk f2 dx 32 32 10 Ed)&&(a3 ej fk f2 dx 32 32 10 Ee))&&((a3 ej fk f2 dx 32 33 10 Ef)&&(a3 en ii lr dr 32 32 9 Eg)))&&(((a3 en ii lr dr 32 32 9 Eh)&&(a3 en ii lr dr 32 32 9 Ei))&&((a3 nn 38655776768 1082523968 fc fv 0x218e38e3 8 Ej)&&(a3 en ii lr dr 32 32 9 Ek)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k5:(((((a3 gi py vp fc jd 0x21861 7 Em)&&(a3 en ii lr dr fq 0x238e3924861 9 En))&&((a3 ej fk f2 dx 32 32 10 Eo)&&(a3 ej fk f2 dx gr ud 10 Ep)))&&(((a3 a7 ft gc ds fh 0x238e3924924965 14 Eq)&&(a3 oq 52097456128 1351025728 jh fh 0x249638e49248a0 9 Er))&&((a3 mw 558414352 447153387 du my tq 12 Es)&&(a3 ff mr rr ji fv 0x238e28a2 10 Et))))&&((((a3 nj 38654761472 9663807808 el er 0x8e38e38e3861 8 Eu)&&(a3 lh 41357438980 1183186979 dt f4 wm 11 Ev))&&((a3 ei fp gp dt 32 32 11 Ew)&&(a3 pf 554698752 75759936 gq 2080 2210 7 Ex)))&&(((a3 pl 55834624020 8590131240 el 32 32 8 Ey)&&(a3 jn ri wd fc 32 32 8 Ez))&&((a3 fa ij lu dz eb pb 9 Ho)&&(a3 fa ij lu dz eb pb 9 Ib)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k6:(((((a3 fa ij lu dz em 0x239249249249248a2 9 Ic)&&(a3 ei fp gp dt er 0x9a49218a28a2 11 Fa))&&((a3 ga rj we kt jd 0x228a2 7 Fb)&&(a3 vr 1572868 8388642 511 0 0 3 Fc)))&&(((a3 jt 54228680720 310378530 el gk 0x8e48e3 8 Fd)&&(a3 et ml si gq 32 33 6 Fe))&&((a3 ei fp gp dt fv 0x249228e3 11 Ff)&&(a3 jl 38655756800 8600420608 gq jd 0x228a2 7 Fg))))&&((((a3 lm 23622348820 1073807363 mz 2080 2144 6 Fh)&&(a3 ei fp gp dt er 0x9259a28a28a3 11 Fi))&&((a3 gh pu s4 el jd 0x228a0 7 Fj)&&(a3 ja rn vx dr er 0x9249218628a2 9 Fk)))&&(((a3 ga rj we kt 0 0 5 Fl)&&(a3 f0 rl wf fc gk 0x861860 6 Fm))&&((a3 ez ik mv dr fu xk 9 He)&&(a3 ez ik mv dr ey xp 9 Hf)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k7:(((((a3 lx 554752512 212205888 dz gk 0x8628a0 9 Fn)&&(a3 ei fp gp dt fz wj 11 Fo))&&((a3 ov 39208356352 vv fc 32 32 8 Fp)&&(a3 iv 39209404928 9875751232 dr gk 0x9618a2 10 Fq)))&&(((a3 a7 ft gc ds er 0x8a79e4925965 14 Fr)&&(a3 r2 554220032 178651328 dz eb 0x9659a49a49658e3861 10 Fs))&&((a3 gj rh wc jh fv 0x239248a0 9 Ft)&&(a3 ee gu kq dz eb pa 9 Hd))))&&((((a3 ee gu kq dz eb pa 9 Hu)&&(a3 ee gu kq dz em 0x228e3924924924921 9 Hv))&&((a3 fa ij lu dz 32 32 9 Fu)&&(a3 ee gu kq dz ey xo 9 Fv)))&&(((a3 fy pt vy el gk 0x8618a2 7 Fw)&&(a3 fg im ma dr eb ko 9 Hg))&&((a3 fg im ma dr eb ko 9 Hw)&&(a3 fg im ma dr eb 0x864924924924924921 9 Ii)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j3:(((((a3 fg im ma dr eb ko 9 Ip)&&(a3 fg im ma dr em 0x24924924924924921 9 Iq))&&((a3 fy pt vy el er 0x9259249248a1 9 Gb)&&(a3 gj rh wc jh 32 32 10 Gc)))&&(((a3 gg mf rq fd fz wk 12 Hp)&&(a3 gg mf rq fd fz wl 12 Id))&&((a3 gg mf rq fd f4 wn 12 Ie)&&(a3 kl 51543841280 9674622016 dr em 0x238e4924924921862 9 Fx))))&&((((a3 rd 36507269632 9663807723 dr 32 32 9 Fy)&&(a3 a7 ft gc ds fo 0x924924965 14 Fz))&&((a3 rp 6459290116 9898557899 dt 32 32 11 Ga)&&(a3 ja rn vx dr er 0x8e48618a28a0 8 Gk)))&&(((a3 a7 ft gc ds fh 0x25964924924965 14 Gd)&&(a3 a7 ft gc ds fh 0x25964924925965 14 Ge))&&((a3 a7 ft gc ds er 0xa688e4925965 14 Gf)&&(a3 ei fp gp dt 32 32 10 Gg)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j4:(((((a3 ei fp gp dt 2080 2081 10 Gh)&&(a3 fl js oh dr fu ny 9 Hn))&&((a3 fl js oh dr fu ny 9 Hz)&&(a3 fl js oh dr ey xr 9 Ia)))&&(((a3 ei fp gp dt 2080 2080 10 Gi)&&(a3 ei fp gp dt 2080 2081 10 Gj))&&((a3 ez ik mv dr em pe 8 Hr)&&(a3 ez ik mv dr em pe 8 Ig))))&&((((a3 ez ik mv dr eo 0x8e18618a28a28a2 8 Ih)&&(a3 ei fp gp dt em pd 10 Gl))&&((a3 fj ig mb dt 2080 2081 10 Gm)&&(a3 fj ig mb dt 2080 2145 10 Gn)))&&(((a3 fj ig mb dt 2080 2080 10 Go)&&(a3 fj ig mb dt 2080 2081 10 Gp))&&((a3 fj ig mb dt em pd 10 Gq)&&(a3 jp 558913536 344393024 dr fo vq 8 Gr)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:((((a3 fl js oh dr fo vq 8 Gs)&&(a3 ru 557881856 413598784 dr er 0x8618a28a28a2 8 Gt))&&((a3 mq 23622382100 9663743435 ev 2080 2080 9 Gu)&&((a3 ob 553678868 369296867 dx 2080 2081 9 Gv)&&(a3 sy 553695760 436405483 dx 2080 2080 9 Gw))))&&(((a3 iu pn wg ev fq 0x1f8a28a38e0 9 Hs)&&((a3 iu pn wg ev fo 0x8a28a38e0 9 Ht)&&(a3 ke vs 8848867 dt fq 0x249628e38e0 9 Gx)))&&((a3 ep gl kr dt 2080 2080 9 Gy)&&((a3 po 56393488384 1418134848 ev 2080 2080 9 Gz)&&(a3 a7 ft gc ds ec jr 14 Ha)))))=true:=by decide +kernel
abbrev q89:=a2 fb 51543803904 Ov J
abbrev q8d (k:ℕ) (s:O):=!a1 fb 51543803904 8389632 255 0 k true s.ls s.pz s.ws
abbrev c7:List O:=a5 255 0 0 3 [] fb q89
lemma q8h:c7.all (q8d 3)=true:=by decide +kernel
lemma s0:Z fb 3:=h7 (E (E (E (E j6)))) a4 q8h
lemma s1:Z ln 3:=a6 (I (E (E (E (E (E d8))))) (V s0))
abbrev q8a:=a2 jb ro Ow ct
abbrev q8e (k:ℕ) (s:O):=!a1 jb ro wh gq 32 k true s.ls s.pz s.ws
abbrev p6:List O:=a5 gq 32 33 5 [] jb q8a
lemma q8i:p6.all (q8e 5)=true:=by decide +kernel
lemma f8:N jb ct 5:=b4 (B (E (E (E j6)))) (G (U 3837 s1) a4) q8i
lemma Oz:N io cx 5:=I (B (E (E (E (E d8))))) f8
abbrev q8b:=a2 f0 rl Ox cx
abbrev q8f (k:ℕ) (s:O):=!a1 f0 rl wf fc 32 k true s.ls s.pz s.ws
abbrev q8l:List O:=a5 fc 32 34 8 [] f0 q8b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8j:q8l.all (q8f 8)=true:=by decide +kernel
lemma Pa:N f0 cx 8:=b4 (E (B (E (E j6)))) (G Oz a4) q8j
lemma q8n:N 45097331370 di 8:=I (E (B (E (E (E d8))))) Pa
abbrev q8c:=a2 fs vt Oy ch
abbrev q8g (k:ℕ) (s:O):=!a1 fs vt s4 gq 0 k true s.ls s.pz s.ws
abbrev q8m:List O:=a5 gq 0 0 6 [] fs q8c
lemma q8k:q8m.all (q8g 6)=true:=by decide +kernel
lemma i7:N fs ch 6:=b4 (B (B (E (E j6)))) a4 q8k
lemma H9:N nz ch 6:=I (B (B (E (E (E d8))))) i7
lemma Z1:N gx ch 6:=I (E (E (B (E (E d8))))) H9
lemma Pb:N 13315200 ch 6:=I (B (E (B (E (E d8))))) i7
abbrev q67:=a2 sv 4200448 Nf ch
abbrev q6w (k:ℕ) (s:O):=!a1 sv 4200448 8848448 kt 0 k true s.ls s.pz s.ws
abbrev q7k:List O:=a5 kt 0 0 5 [] sv q67
lemma q6V:q7k.all (q6w 5)=true:=by decide +kernel
lemma Oe:N sv ch 5:=b4 (E (E (B (E j6)))) a4 q6V
lemma Of:N sr ch 5:=I (E (B (B (E (E d8))))) Oe
abbrev q68:=a2 1820 532 Ng J
abbrev q6x (k:ℕ) (s:O):=!a1 1820 532 1288 511 0 k true s.ls s.pz s.ws
abbrev q7l:List O:=a5 511 0 0 3 [] 1820 q68
lemma q6W:q7l.all (q6x 3)=true:=by decide +kernel
lemma Og:Z 1820 3:=h7 (B (E (B (E j6)))) a4 q6W
lemma P2:Z 3640 3:=a6 (I (B (B (B (E (E d8))))) (V Og))
lemma y2:Z oe 3:=a6 (I (E (E (E (B (E d8))))) (V P2))
lemma m1:Z jq 3:=a6 (I (B (E (E (B (E d8))))) (V y2))
lemma Y3:Z xl 3:=a6 (I (E (B (E (B (E d8))))) (V m1))
lemma Y4:Z vz 3:=a6 (I (B (B (E (B (E d8))))) (V m1))
abbrev q69:=a2 jc 18432 Nh ch
abbrev q6y (k:ℕ) (s:O):=!a1 jc 18432 197888 255 0 k true s.ls s.pz s.ws
abbrev q7m:List O:=a5 255 0 0 4 [] jc q69
lemma q6X:q7m.all (q6y 4)=true:=by decide +kernel
lemma h8:N jc ch 4:=b4 (E (B (B (E j6)))) a4 q6X
lemma D9:N 3250 ch 4:=I (E (E (B (B (E d8))))) h8
lemma A6:N uk ch 4:=I (B (E (B (B (E d8))))) h8
abbrev q6a:=a2 kc 536870928 Ni ci
abbrev q6z (k:ℕ) (s:O):=!a1 kc 536870928 268632096 255 0 k true s.ls s.pz s.ws
abbrev q7n:List O:=a5 255 0 0 4 [] kc q6a
lemma q6Y:q7n.all (q6z 4)=true:=by decide +kernel
lemma q1:N kc ci 4:=b4 (B (B (B (E j6)))) a4 q6Y
lemma Iw:N 199728 ci 4:=I (E (B (B (B (E d8))))) q1
abbrev Zh:=a2 kg vu Hl dj
abbrev gB (k:ℕ) (s:O):=!a1 kg vu 8586402 el er k true s.ls s.pz s.ws
abbrev tT:List O:=a5 el er 0x8e38e4922861 8 [] kg Zh
lemma nE:tT.all (gB 8)=true:=by decide +kernel
lemma q5k:Y kg dj 8 []:=b2 (E (E (E (B j6)))) (G (X (B (B (B (B (E d8))))) Z1) (G (X (B (B (B (B (E d8))))) Pb) (G (X (B (B (B (B (E d8))))) Of) (G (U 2046 Y3) (G (U 2046 Y4) (G (X (B (B (B (B (E d8))))) D9) (G (X (B (B (B (B (E d8))))) A6) (G (X (E (E (E (E (B d8))))) Iw) a4)))))))) nE
abbrev Zi:=a2 kg vu Hm ch
abbrev gC (k:ℕ) (s:O):=!a1 kg vu 8586402 el fq k true s.ls s.pz s.ws
abbrev tU:List O:=a5 el fq 0x238e4922861 8 [63] kg Zi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nF:tU.all (gC 8)=true:=by decide +kernel
lemma q5l:Y kg ch 8 [63]:=b2 (B (E (E (B j6)))) (G Z1 (G Pb (G Of (G (U 2047 Y3) (G (U 2047 Y4) (G D9 (G A6 a4))))))) nF
lemma q5m:Y kg ch 8 []:=b6 63 (B (E (E (E (B d8))))) q5k (b5 (E (B (E (E (B d8))))) q5l)
lemma H3:N kg ch 8:=i3 q5m
lemma P3:N lz cn 8:=I (B (B (E (E (B d8))))) H3
lemma q7J:N 61083975680 cr 8:=I (E (E (B (E (B d8))))) P3
lemma H4:N vw ci 8:=I (B (E (B (E (B d8))))) q7J
lemma Y5:N 241338 ci 8:=I (E (B (B (E (B d8))))) H4
lemma y3:N gx cl 6:=I (B (B (B (E (B d8))))) H9
lemma H5:N ip cr 6:=I (E (E (E (B (B d8))))) y3
lemma q7K:N pm cr 6:=I (B (E (E (B (B d8))))) H5
lemma q7L:N 229432 cr 4:=I (E (B (E (B (B d8))))) h8
lemma H6:N 70737 ci 4:=I (B (B (E (B (B d8))))) q1
lemma q7M:N 1690 cr 4:=I (E (E (B (B (B d8))))) H6
lemma q7N:Z 153920 3:=a6 (I (B (E (B (B (B d8))))) (V m1))
abbrev q6b:=a2 et ml Nj J
abbrev q6A (k:ℕ) (s:O):=!a1 et ml si gq 32 k true s.ls s.pz s.ws
abbrev q7o:List O:=a5 gq 32 33 5 [] et q6b
lemma q6Z:q7o.all (q6A 5)=true:=by decide +kernel
lemma n7:Z et 5:=h7 (E (B (E (B j6)))) (G q7N a4) q6Z
lemma m2:Z ia 5:=a6 (I (E (B (B (B (B d8))))) (V n7))
lemma Oh:Z vj 5:=a6 (I (B (B (B (B (B d8))))) (V m2))
lemma P4:Z jw 5:=a6 (I (E (E (E (E (E c9))))) (V m2))
lemma Oi:Z ol 5:=a6 (I (B (E (E (E (E c9))))) (V P4))
lemma A7:Z pg 3:=a6 (I (E (B (E (E (E c9))))) (V m1))
lemma q4N:Z 25769902104 3:=a6 (I (B (B (E (E (E c9))))) (V A7))
lemma q4O:Z 10740040320 3:=a6 (I (E (E (B (E (E c9))))) (V P2))
lemma q4P:Z 3670912 3:=a6 (I (B (E (B (E (E c9))))) (V q4O))
lemma q4Q:Z 25769805336 3:=a6 (I (E (B (B (E (E c9))))) (V q4P))
abbrev q6c:=a2 gz 53687134736 Nk di
abbrev q6B (k:ℕ) (s:O):=!a1 gz 53687134736 8590132394 dz eo k true s.ls s.pz s.ws
abbrev q7p:List O:=a5 dz eo 0x9a69249658e3861 10 [] gz q6c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q70:q7p.all (q6B 10)=true:=by decide +kernel
lemma Oj:N gz di 10:=b4 (B (B (E (B j6)))) (G q8n (G (X (B (B (B (E (E c9))))) Y5) (G (X (E (E (E (B (E c9))))) q7K) (G (X (E (E (E (B (E c9))))) H5) (G (X (E (E (E (B (E c9))))) q7L) (G (X (E (E (E (B (E c9))))) q7M) (G (U 3582 Oh) (G (U 3582 Oi) (G (U 3582 q4N) (G (U 3582 q4Q) a4)))))))))) q70
lemma q7O:Y a7 di 14 di:=e2 d9 e3 (B (E (E (B (E c9))))) Oj
lemma y4:N mu ck 4:=I (E (B (E (B (E c9))))) h8
abbrev q6d:=a2 km 4311745024 Nl ct
abbrev q6C (k:ℕ) (s:O):=!a1 km 4311745024 vv kt 32 k true s.ls s.pz s.ws
abbrev q7q:List O:=a5 kt 32 34 7 [] km q6d
lemma q71:q7q.all (q6C 7)=true:=by decide +kernel
lemma C0:N km ct 7:=b4 (E (E (B (B j6)))) (G (X (B (B (E (B (E c9))))) y4) a4) q71
lemma P5:N sr cx 7:=I (E (E (B (B (E c9))))) C0
lemma q7P:N 839065650 cx 7:=I (B (E (B (B (E c9))))) P5
lemma Ok:N ir ci 6:=I (E (B (B (B (E c9))))) y3
abbrev q6e:=a2 sk 20500 Nm ci
abbrev q6D (k:ℕ) (s:O):=!a1 sk 20500 65537 255 0 k true s.ls s.pz s.ws
abbrev q7r:List O:=a5 255 0 0 4 [] sk q6e
lemma q72:q7r.all (q6D 4)=true:=by decide +kernel
lemma H7:N sk ci 4:=b4 (B (E (B (B j6)))) a4 q72
lemma q2:N jf cl 4:=I (B (B (B (B (E c9))))) H7
lemma i1:N fb ch 4:=I (E (E (E (E (B c9))))) q2
lemma Y6:N ms cq 4:=I (B (E (E (E (B c9))))) i1
lemma Ol:N xh ci 4:=I (E (B (E (E (B c9))))) q1
lemma Y7:Z ie 3:=a6 (I (B (B (E (E (B c9))))) (V m1))
abbrev q6f:=a2 fs vt Nn J
abbrev q6E (k:ℕ) (s:O):=!a1 fs vt s4 gq 32 k true s.ls s.pz s.ws
abbrev q7s:List O:=a5 gq 32 33 5 [] fs q6f
lemma q73:q7s.all (q6E 5)=true:=by decide +kernel
lemma n8:Z fs 5:=h7 (E (B (B (B j6)))) (G Y7 a4) q73
lemma P6:Z nz 5:=a6 (I (E (E (B (E (B c9))))) (V n8))
lemma t5:Z gx 5:=a6 (I (B (E (B (E (B c9))))) (V P6))
lemma q3:Z gb 5:=a6 (I (E (B (B (E (B c9))))) (V t5))
abbrev q6g:=a2 ka 19344142352 No cx
abbrev q6F (k:ℕ) (s:O):=!a1 ka 19344142352 1375797251 fc gk k true s.ls s.pz s.ws
abbrev q7t:List O:=a5 fc gk 0x8a38e1 8 [] ka q6g
lemma q74:q7t.all (q6F 8)=true:=by decide +kernel
lemma q7Q:N ka cx 8:=b4 (B (B (B (B j6)))) (G (X (B (B (B (E (B c9))))) Ok) (G (X (E (E (E (B (B c9))))) Y6) (G (X (B (B (B (E (B c9))))) Ol) (G (U 3966 q3) a4)))) q74
lemma Nd:N 204850 cq 4:=I (B (E (E (B (B c9))))) q1
abbrev q6h:=a2 ee gu Np cx
abbrev q6G (k:ℕ) (s:O):=!a1 ee gu kq dz fq k true s.ls s.pz s.ws
abbrev q7u:List O:=a5 dz fq 0x25924961862 10 [] ee q6h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q75:q7u.all (q6G 10)=true:=by decide +kernel
lemma q7R:N ee cx 10:=b4 (E (E (E (E j7)))) (G q7P (G q7Q (G Pa (G (X (E (E (E (B (B c9))))) Y6) (G (U 3966 q3) (G Oz (G (X (E (E (E (B (B c9))))) Nd) a4))))))) q75
lemma q7S:Y a7 cx 14 cx:=e2 d9 e3 (E (B (E (B (B c9))))) q7R
lemma Om:N ee de 10:=I (B (B (E (B (B c9))))) Oj
lemma q7T:Y a7 de 14 de:=e2 d9 e3 (E (E (B (B (B c9))))) Om
abbrev q6i:=a2 et ml Nq ch
abbrev q6H (k:ℕ) (s:O):=!a1 et ml si gq 0 k true s.ls s.pz s.ws
abbrev q7v:List O:=a5 gq 0 0 6 [] et q6i
lemma q76:q7v.all (q6H 6)=true:=by decide +kernel
lemma n9:N et ch 6:=b4 (B (E (E (E j7)))) a4 q76
lemma q7U:N tf ch 6:=I (B (E (B (B (B c9))))) n9
lemma On:N od ch 4:=I (E (B (B (B (B c9))))) i1
lemma t6:N ic ch 4:=I (B (B (B (B (B c9))))) i1
abbrev q6j:=a2 fm 38654726144 Nr ch
abbrev q6I (k:ℕ) (s:O):=!a1 fm 38654726144 1073872896 255 0 k true s.ls s.pz s.ws
abbrev q7w:List O:=a5 255 0 0 4 [] fm q6j
lemma q77:q7w.all (q6I 4)=true:=by decide +kernel
lemma i2:N fm ch 4:=b4 (E (B (E (E j7)))) a4 q77
lemma C1:N kd ch 4:=I (E (E (E (E (E a9))))) i2
lemma C2:N gw ch 4:=I (B (E (E (E (E a9))))) i1
lemma Y8:N ix ch 4:=I (E (B (E (E (E a9))))) i1
lemma q81:Z gv 3:=a6 (I (B (B (E (E (E a9))))) (V s0))
abbrev q6p:=a2 jv 52093257728 Nx ch
abbrev q6O (k:ℕ) (s:O):=!a1 jv 52093257728 1342178368 gq 32 k true s.ls s.pz s.ws
abbrev q7C:List O:=a5 gq 32 33 5 [] jv q6p
lemma q7d:q7C.all (q6O 5)=true:=by decide +kernel
lemma y7:N jv ch 5:=b4 (B (B (E (E j7)))) (G (U 2047 q81) a4) q7d
lemma q4I:N 39728599077 ck 5:=I (E (E (B (E (E a9))))) y7
lemma q4J:N 40349206848 ch 5:=I (B (E (B (E (E a9))))) q4I
abbrev q6k:=a2 il 39208376320 Ns ch
abbrev q6J (k:ℕ) (s:O):=!a1 il 39208376320 1140982080 el fh k true s.ls s.pz s.ws
abbrev q7x:List O:=a5 el fh 0x228e38e38e3861 8 [] il q6k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q78:q7x.all (q6J 8)=true:=by decide +kernel
lemma y5:N il ch 8:=b4 (E (E (B (E j7)))) (G q7U (G n9 (G On (G t6 (G C1 (G i2 (G C2 (G Y8 (G q4J a4))))))))) q78
lemma P7:N re cq 8:=I (E (B (B (E (E a9))))) y5
lemma P8:N rb ck 8:=I (B (B (B (E (E a9))))) P7
lemma P9:N mh ck 6:=I (E (E (E (B (E a9))))) n9
lemma q7V:N 5452595520 cp 4:=I (B (E (E (B (E a9))))) h8
lemma y6:N jx ck 4:=I (E (B (E (B (E a9))))) i2
lemma Oo:N mj ck 4:=I (B (B (E (B (E a9))))) i1
lemma q4R:N 6922240 co 4:=I (E (E (B (B (E a9))))) q2
lemma q4S:N mi ck 4:=I (B (E (B (B (E a9))))) q4R
abbrev q6l:=a2 jn ri Nt cu
abbrev q6K (k:ℕ) (s:O):=!a1 jn ri wd fc fv k true s.ls s.pz s.ws
abbrev q7y:List O:=a5 fc fv 0x238e38e1 8 [] jn q6l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q79:q7y.all (q6K 8)=true:=by decide +kernel
lemma Op:N jn cu 8:=b4 (B (E (B (E j7)))) (G (X (E (B (B (B (E a9))))) P9) (G (X (B (B (B (B (E a9))))) q7V) (G (X (E (B (B (B (E a9))))) y6) (G (X (E (B (B (B (E a9))))) Oo) (G (X (E (B (B (B (E a9))))) q4S) a4))))) q79
lemma q7W:N 7722816 cw 8:=I (E (E (E (E (B a9))))) Op
lemma q7X:N 3195648 ck 4:=I (B (E (E (E (B a9))))) q2
lemma Q0:N pj ck 4:=I (E (B (E (E (B a9))))) h8
lemma q7Y:N 3408704 ck 4:=I (B (B (E (E (B a9))))) h8
abbrev q6m:=a2 ie 5244928 Nu ch
abbrev q6L (k:ℕ) (s:O):=!a1 ie 5244928 8389888 511 0 k true s.ls s.pz s.ws
abbrev q7z:List O:=a5 511 0 0 4 [] ie q6m
lemma q7a:q7z.all (q6L 4)=true:=by decide +kernel
lemma n1:N ie ch 4:=b4 (E (B (B (E j7)))) a4 q7a
lemma Oq:N 11537152 ck 4:=I (E (E (B (E (B a9))))) n1
abbrev q6n:=a2 o0 36507224064 Nv cz
abbrev q6M (k:ℕ) (s:O):=!a1 o0 36507224064 162 511 0 k true s.ls s.pz s.ws
abbrev q7A:List O:=a5 511 0 0 3 [] o0 q6n
lemma q7b:q7A.all (q6M 3)=true:=by decide +kernel
lemma Os:N o0 cz 3:=b4 (B (B (B (E j7)))) a4 q7b
lemma q7Z:N 9850880 cw 3:=I (B (E (B (E (B a9))))) Os
abbrev q6o:=a2 ua 1104384 Nw cw
abbrev q6N (k:ℕ) (s:O):=!a1 ua 1104384 10879296 fc fv k true s.ls s.pz s.ws
abbrev q7B:List O:=a5 fc fv 0x248e38e3 8 [] ua q6o
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7c:q7B.all (q6N 8)=true:=by decide +kernel
lemma q80:N ua cw 8:=b4 (E (E (E (B j7)))) (G (X (E (B (B (E (B a9))))) q7X) (G (X (E (B (B (E (B a9))))) Q0) (G (X (E (B (B (E (B a9))))) q7Y) (G (X (E (B (B (E (B a9))))) Oq) (G q7Z a4))))) q7c
lemma Q1:N jl ck 6:=I (B (B (B (E (B a9))))) n9
lemma Ot:N vc ck 5:=I (E (E (E (B (B a9))))) y7
abbrev q6q:=a2 oo 55839819776 Ny J
abbrev q6P (k:ℕ) (s:O):=!a1 oo 55839819776 8389888 kt 32 k true s.ls s.pz s.ws
abbrev q7D:List O:=a5 kt 32 32 4 [] oo q6q
lemma q7e:q7D.all (q6P 4)=true:=by decide +kernel
lemma Ou:Z oo 4:=h7 (B (E (E (B j7)))) (G Y7 a4) q7e
lemma q82:Z 22554169344 4:=a6 (I (B (E (E (B (B a9))))) (V Ou))
abbrev q6r:=a2 jk 55839838208 Nz ck
abbrev q6Q (k:ℕ) (s:O):=!a1 jk 55839838208 1082589184 el 2080 k true s.ls s.pz s.ws
abbrev q7E:List O:=a5 el 2080 2209 7 [] jk q6r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7f:q7E.all (q6Q 7)=true:=by decide +kernel
lemma H8:N jk ck 7:=b4 (E (B (E (B j7)))) (G Ot (G (U 3839 q82) a4)) q7f
lemma Q2:N pk ck 7:=I (E (B (E (B (B a9))))) H8
abbrev q6s:=a2 rm 36507232256 Oa cz
abbrev q6R (k:ℕ) (s:O):=!a1 rm 36507232256 131234 65535 32 k true s.ls s.pz s.ws
abbrev q7F:List O:=a5 65535 32 33 5 [] rm q6s
lemma q7g:q7F.all (q6R 5)=true:=by decide +kernel
lemma q83:N rm cz 5:=b4 (B (B (E (B j7)))) (G Os a4) q7g
lemma q84:N 15974400 cw 5:=I (B (B (E (B (B a9))))) q83
lemma zG:N 954204160 ch 4:=I (E (E (B (B (B a9))))) h8
lemma M0:N tz ch 4:=I (B (E (B (B (B a9))))) h8
lemma K6:Z sg 5:=a6 (I (E (B (B (B (B a9))))) (V n8))
lemma v7:Z nh 5:=a6 (I (B (B (B (B (B a9))))) (V K6))
lemma E5:Z ry 5:=a6 (I (E (E (E (E (E e1))))) (V v7))
lemma U3:Z ue 5:=a6 (I (B (E (E (E (E e1))))) (V v7))
abbrev Wo:=a2 je 557844992 El ch
abbrev dB (k:ℕ) (s:O):=!a1 je 557844992 413402176 el gk k true s.ls s.pz s.ws
abbrev qV:List O:=a5 el gk 0x8618a2 7 [] je Wo
lemma kE:qV.all (dB 7)=true:=by decide +kernel
lemma N3:N je ch 7:=b4 (E (E (B (B j7)))) (G zG (G M0 (G (U 2047 E5) (G (U 2047 U3) a4)))) kE
lemma O4:N kf ck 7:=I (E (B (E (E (E e1))))) N3
abbrev q6t:=a2 nf 55839873536 Ob cw
abbrev q6S (k:ℕ) (s:O):=!a1 nf 55839873536 9674622272 ev eb k true s.ls s.pz s.ws
abbrev q7G:List O:=a5 ev eb 0x8e59659a68e39228a2 11 [] nf q6t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7h:q7G.all (q6S 11)=true:=by decide +kernel
lemma Y9:N nf cw 11:=b4 (B (E (B (B j7)))) (G (X (E (B (B (E (B a9))))) P8) (G q7W (G q80 (G (X (E (B (B (E (B a9))))) Q1) (G (X (E (B (B (E (B a9))))) Q2) (G (X (E (B (B (E (B a9))))) H8) (G (X (E (B (B (E (B a9))))) Q0) (G (X (E (B (B (E (B a9))))) Oo) (G q84 (G (X (E (B (B (E (B a9))))) Ot) (G (U 3831 n8) (G (X (E (B (B (E (B a9))))) O4) a4)))))))))))) q7h
lemma q85:N 65498505085 dn 11:=I (B (B (E (E (E e1))))) Y9
lemma q86:Y a7 dn 14 dn:=e2 d9 e3 (E (E (B (E (E e1))))) q85
abbrev q6u:=a2 mt 4762128 Oc ci
abbrev q6T (k:ℕ) (s:O):=!a1 mt 4762128 10683562 dr 32 k true s.ls s.pz s.ws
abbrev q7H:List O:=a5 dr 32 32 9 [] mt q6u
lemma q7i:q7H.all (q6T 9)=true:=by decide +kernel
lemma q87:N mt ci 9:=b4 (E (B (B (B j7)))) (G Y5 a4) q7i
lemma Z0:N ng ci 9:=I (B (E (B (E (E e1))))) q87
abbrev q6v:=a2 ep gl Od cx
abbrev q6U (k:ℕ) (s:O):=!a1 ep gl kr dt 32 k true s.ls s.pz s.ws
abbrev q7I:List O:=a5 dt 32 34 10 [] ep q6v
lemma q7j:q7I.all (q6U 10)=true:=by decide +kernel
lemma q88:Y ep cx 10 []:=b2 (B (B (B (B j7)))) (G P5 a4) q7j
lemma S7:N jy ch 6:=I (E (B (B (E (E e1))))) n9
abbrev Ud:=a2 ib 36507236352 Bz ch
abbrev aN (k:ℕ) (s:O):=!a1 ib 36507236352 1073873123 el 32 k true s.ls s.pz s.ws
abbrev oK:List O:=a5 el 32 32 7 [] ib Ud
lemma hO:oK.all (aN 7)=true:=by decide +kernel
lemma K3:N ib ch 7:=b4 (E (E (E (E j8)))) (G S7 a4) hO
lemma r8:N kn cr 4:=I (B (B (B (E (E e1))))) q2
lemma Ir:N vf ch 4:=I (E (E (E (B (E e1))))) r8
lemma Is:N pc ch 4:=I (B (E (E (B (E e1))))) n1
lemma w8:N mo ch 4:=I (E (B (E (B (E e1))))) i2
lemma E0:N 3185 ch 4:=I (B (B (E (B (E e1))))) h8
lemma K4:N xm ch 4:=I (E (E (B (B (E e1))))) h8
lemma It:N uv ch 4:=I (B (E (B (B (E e1))))) i1
lemma j5:Z fw 5:=a6 (I (E (B (B (B (E e1))))) (V t5))
lemma p3:Z gn 5:=a6 (I (B (B (B (B (E e1))))) (V j5))
lemma L9:N sf ch 6:=I (E (E (E (E (B e1))))) i7
lemma Iz:N pj ch 4:=I (B (E (E (E (B e1))))) h8
abbrev Up:=a2 kf 5265408 Cl ch
abbrev aZ (k:ℕ) (s:O):=!a1 kf 5265408 8848704 el fo k true s.ls s.pz s.ws
abbrev oW:List O:=a5 el fo 0x8e38e3861 8 [] kf Up
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iE:oW.all (aZ 8)=true:=by decide +kernel
lemma A9:N kf ch 8:=b4 (B (E (E (E j8)))) (G L9 (G i7 (G Iz (G M0 (G K4 (G h8 a4)))))) iE
lemma Y1:N sn cs 8:=I (E (B (E (E (B e1))))) A9
abbrev Zd:=a2 ek gm Hh dq
abbrev fX (k:ℕ) (s:O):=!a1 ek gm ks dr ey k true s.ls s.pz s.ws
abbrev tP:List O:=a5 dr ey xt 9 [] ek Zd
lemma nA:tP.all (fX 9)=true:=by decide +kernel
lemma q5b:Y ek dq 9 []:=b2 (E (B (E (E j8)))) (G (X (B (B (E (E (B e1))))) S7) (G (X (B (B (E (E (B e1))))) K3) (G (X (B (B (E (E (B e1))))) D9) (G (X (B (B (E (E (B e1))))) Ir) (G (X (B (B (E (E (B e1))))) Is) (G (X (B (B (E (E (B e1))))) A6) (G (X (B (B (E (E (B e1))))) w8) (G (X (B (B (E (E (B e1))))) E0) (G (X (B (B (E (E (B e1))))) K4) (G (X (B (B (E (E (B e1))))) It) (G (U 2043 j5) (G (U 2043 p3) (G (X (E (E (B (E (B e1))))) Y1) a4))))))))))))) nA
abbrev Ze:=a2 ek gm Hi ch
abbrev fY (k:ℕ) (s:O):=!a1 ek gm ks dr eb k true s.ls s.pz s.ws
abbrev tQ:List O:=a5 dr eb 0x8e3924924924924862 9 [es] ek Ze
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nB:tQ.all (fY 9)=true:=by decide +kernel
lemma q5c:Y ek ch 9 [es]:=b2 (B (B (E (E j8)))) (G S7 (G K3 (G D9 (G Ir (G Is (G A6 (G w8 (G E0 (G K4 (G It (G (U 2047 j5) (G (U 2047 p3) a4)))))))))))) nB
lemma q5d:Y ek ch 9 []:=b6 es (B (E (B (E (B e1))))) q5b (b5 (E (B (B (E (B e1))))) q5c)
lemma K5:N ek ch 9:=i3 q5d
lemma Iu:N ek cn 9:=I (B (B (B (E (B e1))))) K5
abbrev Ue:=a2 ep gl Ca dp
abbrev aO (k:ℕ) (s:O):=!a1 ep gl kr dt 32 k true s.ls s.pz s.ws
abbrev oL:List O:=a5 dt 32 32 10 [ea] ep Ue
lemma hQ:oL.all (aO 10)=true:=by decide +kernel
lemma vA:Y ep dp 10 [ea]:=b2 (E (E (B (E j8)))) (G (X (E (E (E (B (B e1))))) Iu) a4) hQ
lemma vB:N 203889 de 7:=I (B (E (E (B (B e1))))) P5
abbrev Uf:=a2 ep gl Cb de
abbrev aP (k:ℕ) (s:O):=!a1 ep gl kr dt 32 k true s.ls s.pz s.ws
abbrev oM:List O:=a5 dt 32 34 10 [ea,eg] ep Uf
lemma hU:oM.all (aP 10)=true:=by decide +kernel
lemma vC:Y ep de 10 [ea,eg]:=b2 (B (E (B (E j8)))) (G vB a4) hU
abbrev Ug:=a2 ep gl Cc ch
abbrev aQ (k:ℕ) (s:O):=!a1 ep gl kr dt 2080 k true s.ls s.pz s.ws
abbrev oN:List O:=a5 dt 2080 2081 10 [] ep Ug
lemma hV:oN.all (aQ 10)=true:=by decide +kernel
lemma vD:N ep ch 10:=b4 (E (B (B (E j8)))) (G H3 (G K5 a4)) hV
lemma vE:Y ep dj 10 [dy,ea,eg]:=r7 [dy,ea,eg] (X (B (B (B (B (E d8))))) vD)
lemma n6:Z ir 5:=a6 (I (E (B (E (B (B e1))))) (V K6))
lemma v4:Z nd 5:=a6 (I (B (B (E (B (B e1))))) (V j5))
lemma w9:Z oc 5:=a6 (I (E (E (B (B (B e1))))) (V t5))
lemma vF:Z tf 5:=a6 (I (B (E (B (B (B e1))))) (V n7))
abbrev Uh:=a2 jb ro Cd J
abbrev aR (k:ℕ) (s:O):=!a1 jb ro wh gq 32 k true s.ls s.pz s.ws
abbrev oO:List O:=a5 gq 32 32 4 [] jb Uh
lemma hW:oO.all (aR 4)=true:=by decide +kernel
lemma S8:Z jb 4:=h7 (B (B (B (E j8)))) (G s1 a4) hW
lemma K7:Z ta 4:=a6 (I (E (B (B (B (B e1))))) (V S8))
abbrev Uk:=a2 iy 36507746304 Cg J
abbrev aU (k:ℕ) (s:O):=!a1 iy 36507746304 1082392611 kt 0 k true s.ls s.pz s.ws
abbrev oR:List O:=a5 kt 0 0 3 [] iy Uk
lemma hZ:oR.all (aU 3)=true:=by decide +kernel
lemma t1:Z iy 3:=h7 (E (E (E (B j8)))) a4 hZ
lemma Nb:Z xf 3:=a6 (I (B (B (B (B (B e1))))) (V t1))
lemma q4X:Z 1835463 3:=a6 (I (E (E (E (E (E d2))))) (V Nb))
lemma q4Y:Z 352408896 3:=a6 (I (B (E (E (E (E d2))))) (V q4X))
abbrev Ui:=a2 lw 553670656 Ce J
abbrev aS (k:ℕ) (s:O):=!a1 lw 553670656 335742272 el jd k true s.ls s.pz s.ws
abbrev oP:List O:=a5 el jd 0x22860 6 [] lw Ui
lemma hX:oP.all (aS 6)=true:=by decide +kernel
lemma x0:Z lw 6:=h7 (B (E (E (B j8)))) (G vF (G K7 (G q4Y a4))) hX
lemma K8:Z th 6:=a6 (I (E (B (E (E (E d2))))) (V x0))
lemma K9:Z s5 6:=a6 (I (B (B (E (E (E d2))))) (V x0))
lemma r9:Z tv 3:=a6 (I (E (E (B (E (E d2))))) (V y2))
lemma L1:Z ti 3:=a6 (I (B (E (B (E (E d2))))) (V A7))
lemma v5:Z pc 3:=a6 (I (E (B (B (E (E d2))))) (V y2))
lemma L3:Z tb 3:=a6 (I (B (B (B (E (E d2))))) (V m1))
lemma T2:N ug ci 8:=I (E (E (E (B (E d2))))) A9
abbrev Zg:=a2 f6 ly Hk ci
abbrev gA (k:ℕ) (s:O):=!a1 f6 ly ph ew eo k true s.ls s.pz s.ws
abbrev tS:List O:=a5 ew eo 0x7e49249218628a2 8 [] f6 Zg
lemma nD:tS.all (gA 8)=true:=by decide +kernel
lemma q5h:Y f6 ci 8 []:=b2 (E (B (E (B j8)))) (G (U 4094 n6) (G (U 4094 v4) (G (U 4094 w9) (G (U 4094 K8) (G (U 4094 K9) (G (U 4094 r9) (G (U 4094 L1) (G (U 4094 v5) (G (U 4094 L3) (G T2 a4)))))))))) nD
lemma O1:N s7 ch 4:=I (B (E (E (B (E d2))))) h8
abbrev Zu:=a2 f6 ly Hy ch
abbrev gO (k:ℕ) (s:O):=!a1 f6 ly ph ew eb k true s.ls s.pz s.ws
abbrev uG:List O:=a5 ew eb 0x8e38e49249218628a2 8 [63] f6 Zu
lemma nR:uG.all (gO 8)=true:=by decide +kernel
lemma q5L:Y f6 ch 8 [63]:=b2 (B (B (E (B j8)))) (G (U 2047 n6) (G (U 2047 v4) (G (U 2047 w9) (G (U 2047 K8) (G (U 2047 K9) (G (U 2047 r9) (G (U 2047 L1) (G (U 2047 v5) (G (U 2047 L3) (G On (G A6 (G O1 a4)))))))))))) nR
abbrev aF:=a2 f6 ly Ij cq
abbrev gZ (k:ℕ) (s:O):=!a1 f6 ly ph ew eo k true s.ls s.pz s.ws
abbrev uS:List O:=a5 ew eo 0x8e49249218628a2 8 [63,ed] f6 aF
lemma oC:uS.all (gZ 8)=true:=by decide +kernel
lemma q5Z:Y f6 cq 8 [63,ed]:=b2 (E (E (B (B j8)))) (G (U 3967 n6) (G (U 3967 v4) (G (U 3967 w9) (G (U 3967 K8) (G (U 3967 K9) (G (U 3967 r9) (G (U 3967 L1) (G (U 3967 v5) (G (U 3967 L3) (G Nd a4)))))))))) oC
abbrev aG:=a2 f6 ly Ik J
abbrev hB (k:ℕ) (s:O):=!a1 f6 ly ph ew fh k true s.ls s.pz s.ws
abbrev uT:List O:=a5 ew fh 0x249249218628a2 8 [63,ea,ed] f6 aG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:uT.all (hB 8)=true:=by decide +kernel
lemma q60:Y f6 J 8 [63,ea,ed]:=b2 (B (E (B (B j8)))) (G (V n6) (G (V v4) (G (V w9) (G (V K8) (G (V K9) (G (V r9) (G (V L1) (G (V v5) (G (V L3) a4))))))))) oD
lemma q5M:Y f6 J 8 [63,ed]:=b6 ea (E (B (E (B (E d2))))) q5Z (b5 (B (B (E (B (E d2))))) q60)
lemma q5i:Y f6 J 8 [63]:=b6 ed (E (E (B (B (E d2))))) q5L (b5 (B (E (B (B (E d2))))) q5M)
lemma q5j:Y f6 J 8 []:=b6 63 (E (B (B (B (E d2))))) q5h (b5 (E (B (E (E (B d8))))) q5i)
lemma S9:Z f6 8:=a6 (i3 q5j)
lemma E1:Z su 8:=a6 (I (B (B (B (B (E d2))))) (V S9))
abbrev Uj:=a2 sh 4726800 Cf ci
abbrev aT (k:ℕ) (s:O):=!a1 sh 4726800 65538 255 0 k true s.ls s.pz s.ws
abbrev oQ:List O:=a5 255 0 0 4 [] sh Uj
lemma hY:oQ.all (aT 4)=true:=by decide +kernel
lemma L5:N sh ci 4:=b4 (E (B (B (B j8)))) a4 hY
lemma v6:Z lq 5:=a6 (I (E (E (E (E (B d2))))) (V n7))
lemma t0:Z io 4:=a6 (I (B (E (E (E (B d2))))) (V K7))
lemma vG:Z 9318435 3:=a6 (I (E (B (E (E (B d2))))) (V t1))
abbrev Ul:=a2 rk 36507758592 Ch ci
abbrev aV (k:ℕ) (s:O):=!a1 rk 36507758592 1082523683 el jd k true s.ls s.pz s.ws
abbrev oS:List O:=a5 el jd 0x228a1 6 [] rk Ul
lemma iA:oS.all (aV 6)=true:=by decide +kernel
lemma vH:N rk ci 6:=b4 (B (B (B (B j8)))) (G (U 4094 t0) (G (U 4094 vG) (G (U 4094 t1) a4))) iA
lemma x1:Z mm 6:=a6 (I (B (B (E (E (B d2))))) (V x0))
lemma L7:Z rc 6:=a6 (I (E (E (B (E (B d2))))) (V x1))
lemma q4W:Z 13578291 6:=a6 (I (B (E (B (E (B d2))))) (V L7))
abbrev Um:=a2 pv 53691822096 Ci ci
abbrev aW (k:ℕ) (s:O):=!a1 pv 53691822096 1082589219 dz fq k true s.ls s.pz s.ws
abbrev oT:List O:=a5 dz fq 0x218e48628a3 8 [] pv Um
lemma iB:oT.all (aW 8)=true:=by decide +kernel
lemma vI:N pv ci 8:=b4 (E (E (E (E j9)))) (G L5 (G (U 4094 v6) (G (U 4094 j5) (G vH (G (U 4094 t1) (G (U 4094 t0) (G (U 4094 q4W) a4))))))) iB
lemma E2:Z jy 5:=a6 (I (E (B (B (E (B d2))))) (V n7))
lemma A8:Z nr 6:=a6 (I (B (B (B (E (B d2))))) (V L7))
lemma E3:Z ib 6:=a6 (I (E (E (E (B (B d2))))) (V x1))
lemma L8:Z px 4:=a6 (I (B (E (E (B (B d2))))) (V S8))
abbrev Zf:=a2 ek gm Hj ch
abbrev fZ (k:ℕ) (s:O):=!a1 ek gm ks dr eo k true s.ls s.pz s.ws
abbrev tR:List O:=a5 dr eo 0x8239248618a28a2 8 [] ek Zf
lemma nC:tR.all (fZ 8)=true:=by decide +kernel
lemma q5e:Y ek ch 8 []:=b2 (B (E (E (E j9)))) (G (U 2047 v6) (G (U 2047 E2) (G (U 2047 j5) (G (U 2047 p3) (G (U 2047 A8) (G (U 2047 E3) (G (U 2047 r9) (G (U 2047 v5) (G (U 2047 L8) (G K3 a4)))))))))) nC
lemma T0:N 74898 ci 4:=I (E (B (E (B (B d2))))) H6
lemma Iv:N ms ci 4:=I (B (B (E (B (B d2))))) L5
abbrev Zt:=a2 ek gm Hx ci
abbrev gN (k:ℕ) (s:O):=!a1 ek gm ks dr eb k true s.ls s.pz s.ws
abbrev uF:List O:=a5 dr eb 0x8e38e39248618a28a2 8 [ed] ek Zt
lemma nQ:uF.all (gN 8)=true:=by decide +kernel
lemma q5J:Y ek ci 8 [ed]:=b2 (E (B (E (E j9)))) (G (U 4094 v6) (G (U 4094 E2) (G (U 4094 j5) (G (U 4094 p3) (G (U 4094 A8) (G (U 4094 E3) (G (U 4094 r9) (G (U 4094 v5) (G (U 4094 L8) (G H6 (G T0 (G Iv a4)))))))))))) nQ
abbrev aH:=a2 ek gm Il cs
abbrev hC (k:ℕ) (s:O):=!a1 ek gm ks dr eo k true s.ls s.pz s.ws
abbrev uU:List O:=a5 dr eo 0x7e39248618a28a2 8 [63,ed] ek aH
lemma oE:uU.all (hC 8)=true:=by decide +kernel
lemma q61:Y ek cs 8 [63,ed]:=b2 (B (B (E (E j9)))) (G (U 4091 v6) (G (U 4091 E2) (G (U 4091 j5) (G (U 4091 p3) (G (U 4091 A8) (G (U 4091 E3) (G (U 4091 r9) (G (U 4091 v5) (G (U 4091 L8) (G Y1 a4)))))))))) oE
abbrev aI:=a2 ek gm Im J
abbrev hE (k:ℕ) (s:O):=!a1 ek gm ks dr fh k true s.ls s.pz s.ws
abbrev uV:List O:=a5 dr fh 0x239248618a28a2 8 [63,es,ed] ek aI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oF:uV.all (hE 8)=true:=by decide +kernel
lemma q62:Y ek J 8 [63,es,ed]:=b2 (E (E (B (E j9)))) (G (V v6) (G (V E2) (G (V j5) (G (V p3) (G (V A8) (G (V E3) (G (V r9) (G (V v5) (G (V L8) a4))))))))) oF
lemma q5K:Y ek J 8 [63,ed]:=b6 es (E (E (B (B (B d2))))) q61 (b5 (B (E (B (B (B d2))))) q62)
lemma q5f:Y ek J 8 [ed]:=b6 63 (E (B (B (B (E d2))))) q5J (b5 (E (B (B (B (B d2))))) q5K)
lemma q5g:Y ek J 8 []:=b6 ed (E (E (B (B (E d2))))) q5e (b5 (B (B (B (B (B d2))))) q5f)
lemma x2:Z ek 8:=a6 (i3 q5g)
abbrev Un:=a2 gh pu Cj J
abbrev aX (k:ℕ) (s:O):=!a1 gh pu s4 el 32 k true s.ls s.pz s.ws
abbrev oU:List O:=a5 el 32 32 6 [] gh Un
lemma iC:oU.all (aX 6)=true:=by decide +kernel
lemma x3:Z gh 6:=h7 (B (E (B (E j9)))) (G n8 a4) iC
lemma Ix:Z uu 6:=a6 (I (E (E (E (E (E g5))))) (V x3))
abbrev Uo:=a2 ep gl Ck ci
abbrev aY (k:ℕ) (s:O):=!a1 ep gl kr dt eo k true s.ls s.pz s.ws
abbrev oV:List O:=a5 dt eo 0x8e38e4965961861 10 [dy,ea,eg,ed] ep Uo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iD:oV.all (aY 10)=true:=by decide +kernel
lemma vJ:Y ep ci 10 [dy,ea,eg,ed]:=b2 (E (B (B (E j9)))) (G (U 4094 E1) (G vI (G (U 4094 x2) (G T0 (G Iv (G Iw (G (U 4094 j5) (G (U 4094 Ix) (G (U 4094 A8) (G (U 4094 E3) a4)))))))))) iD
lemma vK:Y ep ci 10 [dy,ea,eg]:=b6 ed (B (E (E (E (E g5))))) vE (b5 (E (B (E (E (E g5))))) vJ)
lemma vL:Y ep ci 10 [ea,eg]:=b6 dy (B (B (E (E (E g5))))) vC (b5 (E (E (B (E (E g5))))) vK)
lemma vM:Y ep ci 10 [ea]:=b6 eg (B (E (B (E (E g5))))) vA (b5 (E (B (B (E (E g5))))) vL)
lemma vN:Y ep ci 10 []:=b6 ea (B (B (B (E (E g5))))) q88 (b5 (E (E (E (B (E g5))))) vM)
lemma T1:N ep ci 10:=i3 vN
lemma Iy:N oj ci 10:=I (B (E (E (B (E g5))))) T1
lemma M1:N lz ci 8:=I (E (B (E (B (E g5))))) T2
lemma vO:N xn ci 6:=I (B (B (E (B (E g5))))) i7
lemma M2:N tp cj 4:=I (E (E (B (B (E g5))))) h8
lemma T3:N sw cj 4:=I (B (E (B (B (E g5))))) h8
abbrev Uq:=a2 nv 2164261376 Cm cj
abbrev bA (k:ℕ) (s:O):=!a1 nv 2164261376 9831448779 0x7ffffff 2080 k true s.ls s.pz s.ws
abbrev oX:List O:=a5 0x7ffffff 2080 2145 6 [] nv Uq
lemma iF:oX.all (bA 6)=true:=by decide +kernel
lemma T4:N nv cj 6:=b4 (B (B (B (E j9)))) (G M2 (G T3 a4)) iF
lemma Ja:N wz ci 6:=I (E (B (B (B (E g5))))) T4
abbrev Ur:=a2 jg tx Cn ci
abbrev bB (k:ℕ) (s:O):=!a1 jg tx xc ew fo k true s.ls s.pz s.ws
abbrev oY:List O:=a5 ew fo 0x8a49228a0 9 [] jg Ur
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iG:oY.all (bB 9)=true:=by decide +kernel
lemma Jb:N jg ci 9:=b4 (E (E (E (B j9)))) (G M1 (G vO (G Ok (G Ol (G T0 (G Ja a4)))))) iG
lemma E4:N ll cr 6:=I (B (B (B (B (E g5))))) n9
lemma M3:N jw cl 6:=I (E (E (E (E (B g5))))) E4
lemma Jc:N 116508 ci 6:=I (B (E (E (E (B g5))))) M3
lemma T5:N kx ci 6:=I (E (B (E (E (B g5))))) Jc
lemma vQ:N 201327372 ci 4:=I (B (B (E (E (B g5))))) q1
lemma Jd:N 49932 ci 4:=I (E (E (B (E (B g5))))) L5
lemma vR:N 83906565 ci 4:=I (B (E (B (E (B g5))))) Jd
lemma vS:N 83886405 ci 4:=I (E (B (B (E (B g5))))) H6
lemma vT:N 114716 ci 4:=I (B (B (B (E (B g5))))) H7
abbrev Us:=a2 sc 16830996 Co ci
abbrev bC (k:ℕ) (s:O):=!a1 sc 16830996 469828937 dr fh k true s.ls s.pz s.ws
abbrev oZ:List O:=a5 dr fh 0x259249249228a0 9 [] sc Us
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iH:oZ.all (bC 9)=true:=by decide +kernel
lemma Je:N sc ci 9:=b4 (B (E (E (B j9)))) (G M1 (G T5 (G Jc (G vQ (G vR (G vS (G vT (G H7 (G (U 4094 Og) a4))))))))) iH
abbrev Ut:=a2 tm 16839188 Cp ci
abbrev bD (k:ℕ) (s:O):=!a1 tm 16839188 503383499 dx 2080 k true s.ls s.pz s.ws
abbrev pA:List O:=a5 dx 2080 2080 10 [] tm Ut
lemma iI:pA.all (bD 10)=true:=by decide +kernel
lemma vU:N tm ci 10:=b4 (E (B (E (B j9)))) (G Jb (G Je a4)) iI
lemma Jf:N wq ci 8:=I (E (E (E (B (B g5))))) H3
lemma Jg:N ky cj 6:=I (B (E (E (B (B g5))))) y3
abbrev Uu:=a2 gy tj Cq cj
abbrev bE (k:ℕ) (s:O):=!a1 gy tj xg ew gk k true s.ls s.pz s.ws
abbrev pB:List O:=a5 ew gk 0x8a28a1 8 [] gy Uu
lemma iJ:pB.all (bE 8)=true:=by decide +kernel
lemma Jh:N gy cj 8:=b4 (B (B (E (B j9)))) (G Jg (G (U 4031 v7) (G (U 4031 w9) (G (U 4031 E5) a4)))) iJ
lemma vV:N s2 ci 8:=I (E (B (E (B (B g5))))) Jh
lemma vW:N gy ci 8:=I (B (B (E (B (B g5))))) Jh
lemma T6:Z td 5:=a6 (I (E (E (B (B (B g5))))) (V t5))
lemma x4:Z ky 5:=a6 (I (B (E (B (B (B g5))))) (V t5))
lemma B0:Z kb 5:=a6 (I (E (B (B (B (B g5))))) (V t5))
abbrev Uv:=a2 sj 558369296 Cr ci
abbrev bF (k:ℕ) (s:O):=!a1 sj 558369296 446956779 pi er k true s.ls s.pz s.ws
abbrev pC:List O:=a5 pi er 0x8e4924921861 10 [] sj Uv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iK:pC.all (bF 10)=true:=by decide +kernel
lemma vX:N sj ci 10:=b4 (E (E (B (B j9)))) (G Jf (G vV (G vW (G (U 4094 T6) (G (U 4094 x4) (G (U 4094 B0) (G (U 4094 t5) (G Ja a4)))))))) iK
abbrev Uw:=a2 ef fe Cs ci
abbrev bG (k:ℕ) (s:O):=!a1 ef fe fx du 32 k true s.ls s.pz s.ws
abbrev pD:List O:=a5 du 32 32 11 [] ef Uw
lemma iL:pD.all (bG 11)=true:=by decide +kernel
lemma vY:Y ef ci 11 []:=b2 (B (E (B (B j9)))) (G vX a4) iL
lemma Ji:N ku co 8:=I (B (B (B (B (B g5))))) H4
lemma Jj:N je co 8:=I (E (E (E (E (E c5))))) H4
abbrev Ux:=a2 ef fe Ct co
abbrev bH (k:ℕ) (s:O):=!a1 ef fe fx du 2080 k true s.ls s.pz s.ws
abbrev pE:List O:=a5 du 2080 2210 11 [63] ef Ux
lemma iM:pE.all (bH 11)=true:=by decide +kernel
lemma vZ:Y ef co 11 [63]:=b2 (E (B (B (B j9)))) (G Ji (G Jj a4)) iM
lemma x5:N gb cj 6:=I (B (E (E (E (E c5))))) H5
lemma M4:N tn cj 4:=I (E (B (E (E (E c5))))) q1
lemma E6:N se cj 4:=I (B (B (E (E (E c5))))) h8
lemma E7:N o2 cj 4:=I (E (E (B (E (E c5))))) h8
lemma T7:N uj cj 4:=I (B (E (B (E (E c5))))) h8
lemma T8:N ss cj 4:=I (E (B (B (E (E c5))))) n1
abbrev Uy:=a2 ty 4200464 Cu ch
abbrev bI (k:ℕ) (s:O):=!a1 ty 4200464 8848481 mz jd k true s.ls s.pz s.ws
abbrev pF:List O:=a5 mz jd 0x22821 6 [] ty Uy
lemma iN:pF.all (bI 6)=true:=by decide +kernel
lemma wB:N ty ch 6:=b4 (B (B (B (B j9)))) (G E0 (G Oe (G (U 2047 Y4) a4))) iN
lemma Jk:N vk cj 6:=I (B (B (B (E (E c5))))) wB
lemma Kw:N vo cv 7:=I (E (E (E (B (E c5))))) C0
abbrev Yx:=a2 ff mr Hb cv
abbrev fR (k:ℕ) (s:O):=!a1 ff mr rr ji em k true s.ls s.pz s.ws
abbrev tJ:List O:=a5 ji em 0x218a2924924924922 9 [] ff Yx
lemma mU:tJ.all (fR 9)=true:=by decide +kernel
lemma q4Z:Y ff cv 9 []:=b2 (E (E (E (E k0)))) (G (X (B (E (E (B (E c5))))) x5) (G (X (B (E (E (B (E c5))))) M4) (G (X (B (E (E (B (E c5))))) M2) (G (X (B (E (E (B (E c5))))) E6) (G (X (B (E (E (B (E c5))))) T3) (G (X (B (E (E (B (E c5))))) E7) (G (X (B (E (E (B (E c5))))) T7) (G (X (B (E (E (B (E c5))))) T8) (G (X (B (E (E (B (E c5))))) T4) (G (X (B (E (E (B (E c5))))) Jk) (G Kw a4))))))))))) mU
abbrev Yy:=a2 ff mr Hc cj
abbrev fS (k:ℕ) (s:O):=!a1 ff mr rr ji eo k true s.ls s.pz s.ws
abbrev tK:List O:=a5 ji eo 0x8a2924924924922 9 [4032] ff Yy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mV:tK.all (fS 9)=true:=by decide +kernel
lemma q50:Y ff cj 9 [4032]:=b2 (B (E (E (E k0)))) (G x5 (G M4 (G M2 (G E6 (G T3 (G E7 (G T7 (G T8 (G T4 (G Jk a4)))))))))) mV
lemma q51:Y ff cj 9 []:=b6 4032 (E (B (E (B (E c5))))) q4Z (b5 (B (B (E (B (E c5))))) q50)
lemma E8:N ff cj 9:=i3 q51
lemma Jl:N ff cm 9:=I (E (E (B (B (E c5))))) E8
lemma Jm:N iw cm 9:=I (B (E (B (B (E c5))))) K5
abbrev Uz:=a2 ef fe Cv cm
abbrev bJ (k:ℕ) (s:O):=!a1 ef fe fx du 2080 k true s.ls s.pz s.ws
abbrev pG:List O:=a5 du 2080 2145 11 [63,ex] ef Uz
lemma iO:pG.all (bJ 11)=true:=by decide +kernel
lemma wC:Y ef cm 11 [63,ex]:=b2 (E (B (E (E k0)))) (G Jl (G Jm a4)) iO
lemma Jn:N vl cv 7:=I (E (B (B (B (E c5))))) C0
abbrev Va:=a2 gi py Cw cv
abbrev bK (k:ℕ) (s:O):=!a1 gi py vp fc 32 k true s.ls s.pz s.ws
abbrev pH:List O:=a5 fc 32 32 8 [] gi Va
lemma iP:pH.all (bK 8)=true:=by decide +kernel
lemma Jo:N gi cv 8:=b4 (B (B (E (E k0)))) (G Jn a4) iP
lemma Jp:N o6 dg 8:=I (B (B (B (B (E c5))))) Jo
abbrev Vb:=a2 eu jz Cx dg
abbrev bM (k:ℕ) (s:O):=!a1 eu jz nx dr 32 k true s.ls s.pz s.ws
abbrev pI:List O:=a5 dr 32 32 9 [] eu Vb
lemma iQ:pI.all (bM 9)=true:=by decide +kernel
lemma wD:Y eu dg 9 []:=b2 (E (E (B (E k0)))) (G Jp a4) iQ
lemma wE:N lj cq 4:=I (E (E (E (E (B c5))))) q2
lemma q4T:N 54525952050 cp 5:=I (B (E (E (E (B c5))))) y7
abbrev Vc:=a2 lc 54223970320 Cy cz
abbrev bN (k:ℕ) (s:O):=!a1 lc 54223970320 302186530 fc jd k true s.ls s.pz s.ws
abbrev pJ:List O:=a5 fc jd 0x228e3 8 [] lc Vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iR:pJ.all (bN 8)=true:=by decide +kernel
lemma E9:N lc cz 8:=b4 (B (E (B (E k0)))) (G (X (E (B (E (E (B c5))))) Y6) (G (X (E (B (E (E (B c5))))) wE) (G (X (B (B (E (E (B c5))))) q4T) a4))) iR
lemma wF:N o6 df 8:=I (E (E (B (E (B c5))))) E9
abbrev Vd:=a2 eu jz Cz df
abbrev bO (k:ℕ) (s:O):=!a1 eu jz nx dr 32 k true s.ls s.pz s.ws
abbrev pK:List O:=a5 dr 32 32 9 [dv] eu Vd
lemma iS:pK.all (bO 9)=true:=by decide +kernel
lemma wG:Y eu df 9 [dv]:=b2 (E (B (B (E k0)))) (G wF a4) iS
abbrev Ve:=a2 eu jz Da ct
abbrev bP (k:ℕ) (s:O):=!a1 eu jz nx dr 32 k true s.ls s.pz s.ws
abbrev pL:List O:=a5 dr 32 33 9 [es,dv] eu Ve
lemma iT:pL.all (bP 9)=true:=by decide +kernel
lemma wH:Y eu ct 9 [es,dv]:=b2 (B (B (B (E k0)))) (G C0 a4) iT
lemma Jq:N sd co 9:=I (B (E (B (E (B c5))))) Je
lemma Jr:N en cn 9:=I (E (B (B (E (B c5))))) Jq
lemma Js:N eu cp 9:=I (B (B (B (E (B c5))))) Jr
lemma wI:Y eu cu 9 [4032,es,dv]:=r7 [4032,es,dv] (X (B (B (B (B (E a9))))) Js)
lemma B1:N ns ck 4:=I (E (E (E (B (B c5))))) h8
lemma B2:N nt ck 4:=I (B (E (E (B (B c5))))) i1
lemma v8:N mg ck 4:=I (E (B (E (B (B c5))))) i1
lemma q4F:Z 30534649600 6:=a6 (I (B (B (E (B (B c5))))) (V x0))
lemma q4G:Z 22900987200 6:=a6 (I (E (E (B (B (B c5))))) (V x0))
abbrev Vf:=a2 eu jz Db ck
abbrev bQ (k:ℕ) (s:O):=!a1 eu jz nx dr fq k true s.ls s.pz s.ws
abbrev pM:List O:=a5 dr fq 0x228a4924924 9 [4032,es,dv,dw] eu Vf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iU:pM.all (bQ 9)=true:=by decide +kernel
lemma wJ:Y eu ck 9 [4032,es,dv,dw]:=b2 (E (E (E (B k0)))) (G B1 (G B2 (G y4 (G v8 (G (U 3839 S8) (G (U 3839 q4F) (G (U 3839 q4G) a4))))))) iU
lemma wK:Y eu ck 9 [4032,es,dv]:=b6 dw (B (E (B (B (B c5))))) wI (b5 (E (B (B (B (B c5))))) wJ)
lemma wL:Y eu ck 9 [es,dv]:=b6 4032 (B (B (B (B (B c5))))) wH (b5 (E (E (E (E (E e6))))) wK)
lemma wM:Y eu ck 9 [dv]:=b6 es (B (E (E (E (E e6))))) wG (b5 (E (B (E (E (E e6))))) wL)
lemma wN:Y eu ck 9 []:=b6 dv (B (B (E (E (E e6))))) wD (b5 (E (E (B (E (E e6))))) wM)
lemma p4:N eu ck 9:=i3 wN
lemma wO:N jj cp 9:=I (B (E (B (E (E e6))))) p4
lemma Jt:N iw cp 9:=I (E (B (B (E (E e6))))) p4
abbrev Vg:=a2 ef fe Dc cp
abbrev bS (k:ℕ) (s:O):=!a1 ef fe fx du 2080 k true s.ls s.pz s.ws
abbrev pN:List O:=a5 du 2080 2145 11 [63,ex,dv] ef Vg
lemma iV:pN.all (bS 11)=true:=by decide +kernel
lemma wP:Y ef cp 11 [63,ex,dv]:=b2 (B (E (E (B k0)))) (G wO (G Jt a4)) iV
lemma T9:N ff cr 9:=I (B (B (B (E (E e6))))) E8
abbrev Vh:=a2 ef fe Dd cr
abbrev bT (k:ℕ) (s:O):=!a1 ef fe fx du 32 k true s.ls s.pz s.ws
abbrev pO:List O:=a5 du 32 33 11 [63,ex,dv,dw] ef Vh
lemma iW:pO.all (bT 11)=true:=by decide +kernel
lemma wQ:Y ef cr 11 [63,ex,dv,dw]:=b2 (E (B (E (B k0)))) (G T9 a4) iW
lemma x6:N ku cq 8:=I (E (E (E (B (E e6))))) M1
abbrev Vi:=a2 ef fe De cq
abbrev bU (k:ℕ) (s:O):=!a1 ef fe fx du 32 k true s.ls s.pz s.ws
abbrev pP:List O:=a5 du 32 34 11 [63,ex,dv,dw,eh] ef Vi
lemma iX:pP.all (bU 11)=true:=by decide +kernel
lemma wR:Y ef cq 11 [63,ex,dv,dw,eh]:=b2 (B (B (E (B k0)))) (G x6 a4) iX
abbrev Vj:=a2 ef fe Df cj
abbrev bV (k:ℕ) (s:O):=!a1 ef fe fx du 32 k true s.ls s.pz s.ws
abbrev pQ:List O:=a5 du 32 33 11 [63,ex,dv,dw,ea,eh] ef Vj
lemma iY:pQ.all (bV 11)=true:=by decide +kernel
lemma wS:Y ef cj 11 [63,ex,dv,dw,ea,eh]:=b2 (E (E (B (B k0)))) (G E8 a4) iY
lemma wT:N td cl 6:=I (B (E (E (B (E e6))))) y3
lemma Ju:N ip cl 6:=I (E (B (E (B (E e6))))) H5
lemma wU:N ol cl 6:=I (B (B (E (B (E e6))))) M3
lemma wV:N 60144225792 cl 6:=I (E (E (B (B (E e6))))) M3
abbrev Vk:=a2 it 53691812368 Dg cl
abbrev bW (k:ℕ) (s:O):=!a1 it 53691812368 8600421546 dz fo k true s.ls s.pz s.ws
abbrev pR:List O:=a5 dz fo 0x8a28a28a2 9 [] it Vk
lemma iZ:pR.all (bW 9)=true:=by decide +kernel
lemma U0:N it cl 9:=b4 (B (E (B (B k0)))) (G wT (G Ju (G wU (G M3 (G wV (G y3 a4)))))) iZ
abbrev Vl:=a2 ef fe Dh cl
abbrev bX (k:ℕ) (s:O):=!a1 ef fe fx du 32 k true s.ls s.pz s.ws
abbrev pS:List O:=a5 du 32 33 11 [63,ex,dv,dw,dy,ea,eh] ef Vl
lemma jA:pS.all (bX 11)=true:=by decide +kernel
lemma wW:Y ef cl 11 [63,ex,dv,dw,dy,ea,eh]:=b2 (E (B (B (B k0)))) (G U0 a4) jA
lemma Jv:N je cn 8:=I (B (E (B (B (E e6))))) x6
abbrev Vm:=a2 ef fe Di cn
abbrev bY (k:ℕ) (s:O):=!a1 ef fe fx du 32 k true s.ls s.pz s.ws
abbrev pT:List O:=a5 du 32 34 11 [63,4032,ex,dv,dw,dy,ea,eh] ef Vm
lemma jB:pT.all (bY 11)=true:=by decide +kernel
lemma wX:Y ef cn 11 [63,4032,ex,dv,dw,dy,ea,eh]:=b2 (B (B (B (B k0)))) (G Jv a4) jB
lemma Jw:N kb ch 6:=I (E (B (B (B (E e6))))) i7
lemma M5:N nc ch 6:=I (B (B (B (B (E e6))))) i7
lemma Jx:Z ww 3:=a6 (I (E (E (E (E (B e6))))) (V m1))
abbrev Vn:=a2 kh tk Dj ch
abbrev bZ (k:ℕ) (s:O):=!a1 kh tk xd el fv k true s.ls s.pz s.ws
abbrev pU:List O:=a5 el fv 0x238e3820 7 [] kh Vn
lemma jC:pU.all (bZ 7)=true:=by decide +kernel
lemma wY:N kh ch 7:=b4 (E (E (E (E k3)))) (G M5 (G i7 (G (U 2047 Jx) (G (U 2047 A7) (G (U 2047 m1) a4))))) jC
lemma wZ:N s6 ch 7:=I (B (E (E (E (B e6))))) wY
lemma M6:N s8 ch 4:=I (E (B (E (E (B e6))))) h8
lemma xA:N 851968000 ch 4:=I (B (B (E (E (B e6))))) n1
lemma xB:N 9177280 ch 4:=I (E (E (B (E (B e6))))) h8
lemma xC:N 13110400 ch 4:=I (B (E (B (E (B e6))))) n1
abbrev Vo:=a2 tg 554174464 Dk ch
abbrev cA (k:ℕ) (s:O):=!a1 tg 554174464 42205411 mz 32 k true s.ls s.pz s.ws
abbrev pV:List O:=a5 mz 32 32 6 [] tg Vo
lemma jD:pV.all (cA 6)=true:=by decide +kernel
lemma xD:N tg ch 6:=b4 (B (E (E (E k3)))) (G (U 2047 v7) a4) jD
lemma F0:Z r0 3:=a6 (I (E (B (B (E (B e6))))) (V m1))
lemma Jy:Z nc 5:=a6 (I (B (B (B (E (B e6))))) (V n8))
abbrev Vp:=a2 kh tk Dl J
abbrev cB (k:ℕ) (s:O):=!a1 kh tk xd el fv k true s.ls s.pz s.ws
abbrev pW:List O:=a5 el fv 0x228a2820 6 [] kh Vp
lemma jE:pW.all (cB 6)=true:=by decide +kernel
lemma U1:Z kh 6:=h7 (E (B (E (E k3)))) (G Jy (G n8 (G Jx (G A7 (G m1 a4))))) jE
lemma xE:Z 834931825 6:=a6 (I (E (E (E (B (B e6))))) (V U1))
lemma xF:Z 822083633 3:=a6 (I (B (E (E (B (B e6))))) (V m1))
abbrev Vq:=a2 rz 541067264 Dm ch
abbrev cC (k:ℕ) (s:O):=!a1 rz 541067264 277021696 32767 32 k true s.ls s.pz s.ws
abbrev pX:List O:=a5 32767 32 32 4 [] rz Vq
lemma jF:pX.all (cC 4)=true:=by decide +kernel
lemma Jz:N rz ch 4:=b4 (B (B (E (E k3)))) (G (U 2047 m1) a4) jF
lemma xG:N 579340450 ch 4:=I (E (B (E (B (B e6))))) Jz
lemma xH:Z 596377600 3:=a6 (I (B (B (E (B (B e6))))) (V P2))
abbrev Vr:=a2 gy tj Dn ch
abbrev cD (k:ℕ) (s:O):=!a1 gy tj xg ew oa k true s.ls s.pz s.ws
abbrev pY:List O:=a5 ew oa uc 9 [] gy Vr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:pY.all (cD 9)=true:=by decide +kernel
lemma U2:N gy ch 9:=b4 (E (E (B (E k3)))) (G Jw (G Z1 (G wZ (G M6 (G D9 (G xA (G xB (G xC (G E0 (G M0 (G (U 2047 v7) (G (U 2047 w9) (G (U 2047 E5) (G xD (G (U 2047 F0) (G (U 2047 m1) (G (U 2047 xE) (G (U 2047 xF) (G xG (G (U 2047 xH) a4)))))))))))))))))))) jG
abbrev Vs:=a2 ef fe Do ch
abbrev cE (k:ℕ) (s:O):=!a1 ef fe fx du 32 k true s.ls s.pz s.ws
abbrev pZ:List O:=a5 du 32 33 11 [63,4032,ex,dv,dw,dy,ea,eh,eg] ef Vs
lemma jH:pZ.all (cE 11)=true:=by decide +kernel
lemma xI:Y ef ch 11 [63,4032,ex,dv,dw,dy,ea,eh,eg]:=b2 (B (E (B (E k3)))) (G U2 a4) jH
lemma M7:Z iw 8:=a6 (I (E (E (B (B (B e6))))) (V x2))
lemma Ka:Z jj 8:=a6 (I (B (E (B (B (B e6))))) (V M7))
lemma xJ:Z en 8:=a6 (I (E (B (B (B (B e6))))) (V M7))
lemma F1:Z os 5:=a6 (I (B (B (B (B (B e6))))) (V m2))
lemma M8:Z ld 5:=a6 (I (E (E (E (E (E d0))))) (V m2))
lemma M9:Z jt 6:=a6 (I (B (E (E (E (E d0))))) (V Ix))
lemma N0:Z s3 6:=a6 (I (E (B (E (E (E d0))))) (V U1))
lemma G2:N ou ch 4:=I (B (B (E (E (E d0))))) i1
lemma Lg:N oz ch 4:=I (E (E (B (E (E d0))))) r8
abbrev Zm:=a2 fr ju Hq ch
abbrev gG (k:ℕ) (s:O):=!a1 fr ju oi dz f4 k true s.ls s.pz s.ws
abbrev tY:List O:=a5 dz f4 wo 8 [] fr Zm
lemma nJ:tY.all (gG 8)=true:=by decide +kernel
lemma q5w:Y fr ch 8 []:=b2 (E (B (B (E k3)))) (G (U 2047 x4) (G (U 2047 B0) (G (U 2047 q3) (G (U 2047 m2) (G (U 2047 F1) (G (U 2047 M8) (G (U 2047 x1) (G (U 2047 M9) (G (U 2047 N0) (G (U 2047 y2) (G (U 2047 F0) (G (U 2047 t1) (G Jw (G G2 (G Lg a4))))))))))))))) nJ
lemma Kr:N ld cn 6:=I (B (E (B (E (E d0))))) n9
abbrev aB:=a2 fr ju If cn
abbrev gV (k:ℕ) (s:O):=!a1 fr ju oi dz ey k true s.ls s.pz s.ws
abbrev uN:List O:=a5 dz ey xq 8 [ed] fr aB
lemma nY:uN.all (gV 8)=true:=by decide +kernel
lemma q5T:Y fr cn 8 [ed]:=b2 (B (B (B (E k3)))) (G (U 3071 x4) (G (U 3071 B0) (G (U 3071 q3) (G (U 3071 m2) (G (U 3071 F1) (G (U 3071 M8) (G (U 3071 x1) (G (U 3071 M9) (G (U 3071 N0) (G (U 3071 y2) (G (U 3071 F0) (G (U 3071 t1) (G Kr a4))))))))))))) nY
abbrev aJ:=a2 fr ju In cj
abbrev hG (k:ℕ) (s:O):=!a1 fr ju oi dz fu k true s.ls s.pz s.ws
abbrev uW:List O:=a5 dz fu xj 8 [eg,ed] fr aJ
lemma oG:uW.all (hG 8)=true:=by decide +kernel
lemma q63:Y fr cj 8 [eg,ed]:=b2 (E (E (E (B k3)))) (G (U 4031 x4) (G (U 4031 B0) (G (U 4031 q3) (G (U 4031 m2) (G (U 4031 F1) (G (U 4031 M8) (G (U 4031 x1) (G (U 4031 M9) (G (U 4031 N0) (G (U 4031 y2) (G (U 4031 F0) (G (U 4031 t1) (G x5 (G Jg a4)))))))))))))) oG
abbrev aK:=a2 fr ju Io J
abbrev hH (k:ℕ) (s:O):=!a1 fr ju oi dz eb k true s.ls s.pz s.ws
abbrev uX:List O:=a5 dz eb 0x9249218618a28a28a2 8 [dy,eg,ed] fr aK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oH:uX.all (hH 8)=true:=by decide +kernel
lemma q64:Y fr J 8 [dy,eg,ed]:=b2 (B (E (E (B k3)))) (G (V x4) (G (V B0) (G (V q3) (G (V m2) (G (V F1) (G (V M8) (G (V x1) (G (V M9) (G (V N0) (G (V y2) (G (V F0) (G (V t1) a4)))))))))))) oH
lemma q5U:Y fr J 8 [eg,ed]:=b6 dy (E (B (B (E (E d0))))) q63 (b5 (B (B (B (E (E d0))))) q64)
lemma q5x:Y fr J 8 [ed]:=b6 eg (E (E (E (B (E d0))))) q5T (b5 (B (E (E (B (E d0))))) q5U)
lemma q5y:Y fr J 8 []:=b6 ed (E (E (B (B (E d2))))) q5w (b5 (B (B (B (B (B d2))))) q5x)
lemma F2:Z fr 8:=a6 (i3 q5y)
lemma N1:Z it 8:=a6 (I (E (B (E (B (E d0))))) (V F2))
lemma xK:Z 939527736 5:=a6 (I (B (B (E (B (E d0))))) (V n6))
lemma Kb:Z ip 5:=a6 (I (E (E (B (B (E d0))))) (V t5))
lemma xL:Z s6 6:=a6 (I (B (E (B (B (E d0))))) (V U1))
lemma W4:Z sq 4:=a6 (I (E (B (B (B (E d0))))) (V t0))
lemma q4E:Z 45097159338 4:=a6 (I (B (B (B (B (E d0))))) (V K7))
abbrev Vt:=a2 ef fe Dp J
abbrev cF (k:ℕ) (s:O):=!a1 ef fe fx du gf k true s.ls s.pz s.ws
abbrev S3:List O:=a5 du gf sx 11 [63,4032,ex,dv,dw,dy,ea,eh,eg,ed] ef Vt
abbrev A4:=S3.flatMap (fun s=>q9 ef du gf 10 (true,s))
abbrev z9 (q:Bool×O):=!a1 ef fe fx du gf 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Td:(A4.take 11).all (z9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Te:((A4.drop 11).take 12).all (z9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tf:(A4.drop 23).all (z9)=true:=by decide +kernel
lemma Tz:A4.all (z9)=true:=D3 A4 z9 11 Td (n3 A4 z9 11 12 Te Tf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jI:S3.all (cF 11)=true:=I1 ef fe fx du gf 8 S3 (by decide +kernel) Tz
lemma xM:Y ef J 11 [63,4032,ex,dv,dw,dy,ea,eh,eg,ed]:=b2 (E (B (E (B k3)))) (G (V Ka) (G (V M7) (G (V xJ) (G (V N1) (G (V F2) (G (V T6) (G (V xK) (G (V Kb) (G (V Oi) (G (V U3) (G (V P4) (G (V x4) (G (V B0) (G (V t5) (G (V q3) (G (V v7) (G (V m2) (G (V w9) (G (V F1) (G (V L7) (G (V x1) (G (V xL) (G (V W4) (G (V q4E) a4)))))))))))))))))))))))) jI
lemma xN:Y ef J 11 [63,4032,ex,dv,dw,dy,ea,eh,eg]:=b6 ed (E (E (B (B (E d2))))) xI (b5 (E (E (E (E (B d0))))) xM)
lemma xO:Y ef J 11 [63,4032,ex,dv,dw,dy,ea,eh]:=b6 eg (E (E (E (B (E d0))))) wX (b5 (B (E (E (E (B d0))))) xN)
lemma xP:Y ef J 11 [63,ex,dv,dw,dy,ea,eh]:=b6 4032 (E (B (E (E (B d0))))) wW (b5 (B (B (E (E (B d0))))) xO)
lemma xQ:Y ef J 11 [63,ex,dv,dw,ea,eh]:=b6 dy (E (B (B (E (E d0))))) wS (b5 (E (E (B (E (B d0))))) xP)
lemma xR:Y ef J 11 [63,ex,dv,dw,eh]:=b6 ea (E (B (E (B (E d2))))) wR (b5 (B (E (B (E (B d0))))) xQ)
lemma xS:Y ef J 11 [63,ex,dv,dw]:=b6 eh (E (B (B (E (B d0))))) wQ (b5 (B (B (B (E (B d0))))) xR)
lemma xT:Y ef J 11 [63,ex,dv]:=b6 dw (E (E (E (B (B d0))))) wP (b5 (B (E (E (B (B d0))))) xS)
lemma xU:Y ef J 11 [63,ex]:=b6 dv (E (B (E (B (B d0))))) wC (b5 (B (B (E (B (B d0))))) xT)
lemma xV:Y ef J 11 [63]:=b6 ex (E (E (B (B (B d0))))) vZ (b5 (B (E (B (B (B d0))))) xU)
lemma xW:Y ef J 11 []:=b6 63 (E (B (B (B (E d2))))) vY (b5 (E (B (E (E (B d8))))) xV)
lemma U4:Z ef 11:=a6 (i3 xW)
abbrev Br:=a2 a7 ft Dq dp
abbrev cG (k:ℕ) (s:O):=!a1 a7 ft gc ds fo k true s.ls s.pz s.ws
abbrev qA:List O:=[⟨0,Nat.sub 0x8a38e3925 (c8 Br),Br⟩]
lemma jJ:qA.all (cG 14)=true:=by decide +kernel
lemma xX:Y a7 dp 14 dp:=t7 (B (B (E (B k3)))) (G (X (E (B (B (B (B d0))))) H4) (G (X (E (B (B (B (B d0))))) Z0) (G (X (E (B (B (B (B d0))))) Iy) (G (X (E (B (B (B (B d0))))) T1) (G (X (E (B (B (B (B d0))))) vU) (G (U 3070 U4) a4)))))) jJ
lemma xY:N 224694 ch 8:=I (B (B (B (B (B d0))))) A9
lemma xZ:N 220533 ch 8:=I (E (E (E (E (E g6))))) A9
lemma yA:N 158118 ch 6:=I (B (E (E (E (E g6))))) i7
lemma yB:N sg ch 6:=I (E (B (E (E (E g6))))) i7
lemma yC:N ul ch 6:=I (B (B (E (E (E g6))))) i7
lemma Kc:N 9963904 ch 4:=I (E (E (B (E (E g6))))) n1
abbrev Vu:=a2 ub 1603588 Dr ch
abbrev cH (k:ℕ) (s:O):=!a1 ub 1603588 8782307 dr fo k true s.ls s.pz s.ws
abbrev qB:List O:=a5 dr fo 0x9228a28a2 9 [] ub Vu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK:qB.all (cH 9)=true:=by decide +kernel
lemma yD:N ub ch 9:=b4 (E (E (B (B k3)))) (G H9 (G yA (G yB (G yC (G L9 (G Kc a4)))))) jK
abbrev Vv:=a2 ke vs Ds ch
abbrev cI (k:ℕ) (s:O):=!a1 ke vs 8848867 dt eo k true s.ls s.pz s.ws
abbrev qC:List O:=a5 dt eo 0x9a69a49218a28a2 11 [] ke Vv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jL:qC.all (cI 11)=true:=by decide +kernel
lemma F3:N ke ch 11:=b4 (B (E (B (B k3)))) (G H3 (G xY (G xZ (G A9 (G yD (G H9 (G i7 (G Kc (G A6 (G E0 a4)))))))))) jL
lemma yE:Y a7 dj 14 dj:=e2 d9 e3 (B (E (B (E (E g6))))) (X (B (B (B (B (E d8))))) F3)
lemma yF:N 939757112 ci 8:=I (E (B (B (E (E g6))))) x6
abbrev Vw:=a2 jj 52093258256 Dt ci
abbrev cJ (k:ℕ) (s:O):=!a1 jj 52093258256 10066330729 dr 32 k true s.ls s.pz s.ws
abbrev qD:List O:=a5 dr 32 32 9 [] jj Vw
lemma jM:qD.all (cJ 9)=true:=by decide +kernel
lemma yG:N jj ci 9:=b4 (E (B (B (B k3)))) (G Jf a4) jM
lemma Kd:N np cn 8:=I (B (B (B (E (E g6))))) P3
abbrev Vx:=a2 fa ij Du cn
abbrev cK (k:ℕ) (s:O):=!a1 fa ij lu dz 32 k true s.ls s.pz s.ws
abbrev qE:List O:=a5 dz 32 32 9 [] fa Vx
lemma jN:qE.all (cK 9)=true:=by decide +kernel
lemma Ke:N fa cn 9:=b4 (B (B (B (B k3)))) (G Kd a4) jN
lemma yH:N tc ci 9:=I (E (E (E (B (E g6))))) Ke
lemma Kf:N la ci 9:=I (B (E (E (B (E g6))))) Z0
lemma N2:N og cj 4:=I (E (B (E (B (E g6))))) q2
lemma x8:Z ts 5:=a6 (I (B (B (E (B (E g6))))) (V n6))
abbrev Vy:=a2 jg tx Dv cj
abbrev cL (k:ℕ) (s:O):=!a1 jg tx xc ew fv k true s.ls s.pz s.ws
abbrev qF:List O:=a5 ew fv 0x228a38e3 8 [] jg Vy
lemma jO:qF.all (cL 8)=true:=by decide +kernel
lemma Kg:N jg cj 8:=b4 (E (E (E (E k4)))) (G M4 (G N2 (G M2 (G (U 4031 n6) (G (U 4031 x8) a4))))) jO
lemma yI:N jg cr 8:=I (E (E (B (B (E g6))))) Kg
lemma yJ:Z 357912576 5:=a6 (I (B (E (B (B (E g6))))) (V n7))
lemma F4:Z r6 5:=a6 (I (E (B (B (B (E g6))))) (V n7))
lemma F5:Z rx 5:=a6 (I (B (B (B (B (E g6))))) (V v7))
abbrev Vz:=a2 lv 558911488 Dw J
abbrev cM (k:ℕ) (s:O):=!a1 lv 558911488 344391680 fc gk k true s.ls s.pz s.ws
abbrev qG:List O:=a5 fc gk 0x861861 7 [] lv Vz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jP:qG.all (cM 7)=true:=by decide +kernel
lemma x7:Z lv 7:=h7 (B (E (E (E k4)))) (G yJ (G F4 (G F5 (G Jy a4)))) jP
lemma F6:Z r4 7:=a6 (I (E (E (E (E (B g6))))) (V x7))
lemma Kh:Z vi 7:=a6 (I (B (E (E (E (B g6))))) (V F6))
lemma B3:Z nq 5:=a6 (I (E (B (E (E (B g6))))) (V p3))
lemma yK:Z 18253680657 3:=a6 (I (B (B (E (E (B g6))))) (V r9))
abbrev Wa:=a2 lk 19327398416 Dx J
abbrev cN (k:ℕ) (s:O):=!a1 lk 19327398416 9663743179 dr fo k true s.ls s.pz s.ws
abbrev qH:List O:=a5 dr fo 0x9218a28a0 8 [] lk Wa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jQ:qH.all (cN 8)=true:=by decide +kernel
lemma F7:Z lk 8:=h7 (E (B (E (E k4)))) (G Kh (G B3 (G v6 (G x8 (G A8 (G yK a4)))))) jQ
lemma Ki:Z vh 8:=a6 (I (E (E (B (E (B g6))))) (V F7))
lemma yL:N og cr 4:=I (B (E (B (E (B g6))))) r8
abbrev Wb:=a2 ej fk Dy cr
abbrev cO (k:ℕ) (s:O):=!a1 ej fk f2 dx fo k true s.ls s.pz s.ws
abbrev qI:List O:=a5 dx fo 0x9658618e0 10 [] ej Wb
lemma jR:qI.all (cO 10)=true:=by decide +kernel
lemma yM:Y ej cr 10 []:=b2 (B (B (E (E k4)))) (G T9 (G E4 (G yI (G (U 3583 Ki) (G yL (G r8 a4)))))) jR
lemma Kj:N kz cn 9:=I (E (B (B (E (B g6))))) K5
lemma yN:N iz cj 9:=I (B (B (B (E (B g6))))) Kj
abbrev Wc:=a2 ej fk Dz cj
abbrev cP (k:ℕ) (s:O):=!a1 ej fk f2 dx fq k true s.ls s.pz s.ws
abbrev qJ:List O:=a5 dx fq 0x209258618e0 10 [eh] ej Wc
lemma jS:qJ.all (cP 10)=true:=by decide +kernel
lemma yO:Y ej cj 10 [eh]:=b2 (E (E (B (E k4)))) (G yN (G x5 (G Kg (G (U 4031 F7) (G M4 (G (U 4031 n6) (G E8 a4))))))) jS
abbrev Wd:=a2 ej fk Ea cn
abbrev cQ (k:ℕ) (s:O):=!a1 ej fk f2 dx 2080 k true s.ls s.pz s.ws
abbrev qK:List O:=a5 dx 2080 2145 10 [dy,eh] ej Wd
lemma jT:qK.all (cQ 10)=true:=by decide +kernel
lemma yP:Y ej cn 10 [dy,eh]:=b2 (B (E (B (E k4)))) (G P3 (G Kd a4)) jT
abbrev We:=a2 ej fk Eb ci
abbrev cR (k:ℕ) (s:O):=!a1 ej fk f2 dx 32 k true s.ls s.pz s.ws
abbrev qL:List O:=a5 dx 32 32 10 [dy,eh,eg] ej We
lemma jU:qL.all (cR 10)=true:=by decide +kernel
lemma yQ:Y ej ci 10 [dy,eh,eg]:=b2 (E (B (B (E k4)))) (G Jb a4) jU
lemma yR:N iz cq 9:=I (E (E (E (B (B g6))))) p4
abbrev Wf:=a2 ej fk Ec cq
abbrev cS (k:ℕ) (s:O):=!a1 ej fk f2 dx 32 k true s.ls s.pz s.ws
abbrev qM:List O:=a5 dx 32 32 10 [63,dy,eh,eg] ej Wf
lemma jV:qM.all (cS 10)=true:=by decide +kernel
lemma yS:Y ej cq 10 [63,dy,eh,eg]:=b2 (B (B (B (E k4)))) (G yR a4) jV
abbrev Wg:=a2 ej fk Ed cm
abbrev cT (k:ℕ) (s:O):=!a1 ej fk f2 dx 32 k true s.ls s.pz s.ws
abbrev qN:List O:=a5 dx 32 32 10 [63,dy,ea,eh,eg] ej Wg
lemma jW:qN.all (cT 10)=true:=by decide +kernel
lemma yT:Y ej cm 10 [63,dy,ea,eh,eg]:=b2 (E (E (E (B k4)))) (G Jl a4) jW
lemma yU:N ff cl 9:=I (B (E (E (B (B g6))))) E8
abbrev Wh:=a2 ej fk Ee cl
abbrev cU (k:ℕ) (s:O):=!a1 ej fk f2 dx 32 k true s.ls s.pz s.ws
abbrev qO:List O:=a5 dx 32 32 10 [63,dv,dy,ea,eh,eg] ej Wh
lemma jX:qO.all (cU 10)=true:=by decide +kernel
lemma yV:Y ej cl 10 [63,dv,dy,ea,eh,eg]:=b2 (B (E (E (B k4)))) (G yU a4) jX
lemma Kk:N np cp 8:=I (E (B (E (B (B g6))))) M1
abbrev Wi:=a2 ej fk Ef cp
abbrev cV (k:ℕ) (s:O):=!a1 ej fk f2 dx 32 k true s.ls s.pz s.ws
abbrev qP:List O:=a5 dx 32 33 10 [63,4032,dv,dy,ea,eh,eg] ej Wi
lemma jY:qP.all (cV 10)=true:=by decide +kernel
lemma yW:Y ej cp 10 [63,4032,dv,dy,ea,eh,eg]:=b2 (E (B (E (B k4)))) (G Kk a4) jY
lemma yX:N gi db 8:=I (B (B (E (B (B g6))))) E9
abbrev Wj:=a2 en ii Eg db
abbrev cW (k:ℕ) (s:O):=!a1 en ii lr dr 32 k true s.ls s.pz s.ws
abbrev qQ:List O:=a5 dr 32 32 9 [] en Wj
lemma jZ:qQ.all (cW 9)=true:=by decide +kernel
lemma yY:Y en db 9 []:=b2 (B (B (E (B k4)))) (G yX a4) jZ
lemma yZ:N gi dl 8:=I (E (E (B (B (B g6))))) E9
abbrev Wk:=a2 en ii Eh dl
abbrev cX (k:ℕ) (s:O):=!a1 en ii lr dr 32 k true s.ls s.pz s.ws
abbrev qR:List O:=a5 dr 32 32 9 [dv] en Wk
lemma kA:qR.all (cX 9)=true:=by decide +kernel
lemma zA:Y en dl 9 [dv]:=b2 (E (E (B (B k4)))) (G yZ a4) kA
lemma zB:N gi cy 8:=I (B (E (B (B (B g6))))) E9
abbrev Wl:=a2 en ii Ei cy
abbrev cY (k:ℕ) (s:O):=!a1 en ii lr dr 32 k true s.ls s.pz s.ws
abbrev qS:List O:=a5 dr 32 32 9 [4032,dv] en Wl
lemma kB:qS.all (cY 9)=true:=by decide +kernel
lemma zC:Y en cy 9 [4032,dv]:=b2 (B (E (B (B k4)))) (G zB a4) kB
lemma zD:N 9586944 cl 4:=I (E (B (B (B (B g6))))) n1
lemma U5:N mj cl 4:=I (B (B (B (B (B g6))))) i2
lemma x9:N ix ck 4:=I (E (E (E (E (E e0))))) i1
lemma q4U:N sf cl 6:=I (B (E (E (E (E e0))))) i7
abbrev Wm:=a2 nn 38655776768 Ej ct
abbrev cZ (k:ℕ) (s:O):=!a1 nn 38655776768 1082523968 fc fv k true s.ls s.pz s.ws
abbrev qT:List O:=a5 fc fv 0x218e38e3 8 [] nn Wm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kC:qT.all (cZ 8)=true:=by decide +kernel
lemma U6:N nn ct 8:=b4 (E (B (B (B k4)))) (G (X (B (B (E (B (E c9))))) Q0) (G (X (E (B (E (E (E e0))))) zD) (G (X (E (B (E (E (E e0))))) U5) (G (X (B (B (E (B (E c9))))) x9) (G (X (E (B (E (E (E e0))))) q4U) a4))))) kC
lemma zE:N 61083749888 dm 8:=I (B (B (E (E (E e0))))) U6
abbrev Wn:=a2 en ii Ek dm
abbrev dA (k:ℕ) (s:O):=!a1 en ii lr dr 32 k true s.ls s.pz s.ws
abbrev qU:List O:=a5 dr 32 32 9 [4032,dv,dw] en Wn
lemma kD:qU.all (dA 9)=true:=by decide +kernel
lemma zF:Y en dm 9 [4032,dv,dw]:=b2 (B (B (B (B k4)))) (G zE a4) kD
lemma Kl:N uq ch 5:=I (E (E (B (E (E e0))))) y7
lemma Km:N va ch 5:=I (B (E (B (E (E e0))))) y7
abbrev Wp:=a2 gi py Em ch
abbrev dC (k:ℕ) (s:O):=!a1 gi py vp fc jd k true s.ls s.pz s.ws
abbrev qW:List O:=a5 fc jd 0x21861 7 [] gi Wp
lemma kF:qW.all (dC 7)=true:=by decide +kernel
lemma zH:N gi ch 7:=b4 (E (E (E (E k5)))) (G Kl (G y7 (G Km a4))) kF
lemma F8:N lg ch 4:=I (E (B (B (E (E e0))))) i1
abbrev Wq:=a2 en ii En ch
abbrev dD (k:ℕ) (s:O):=!a1 en ii lr dr fq k true s.ls s.pz s.ws
abbrev qX:List O:=a5 dr fq 0x238e3924861 9 [4032,ex,dv,dw] en Wq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kG:qX.all (dD 9)=true:=by decide +kernel
lemma zI:Y en ch 9 [4032,ex,dv,dw]:=b2 (B (E (E (E k5)))) (G N3 (G zH (G F8 (G i1 (G Km (G Kl (G y7 a4))))))) kG
lemma zJ:Y en ch 9 [4032,dv,dw]:=b6 ex (B (B (B (E (E e0))))) zF (b5 (E (E (E (B (E e0))))) zI)
lemma zK:Y en ch 9 [4032,dv]:=b6 dw (B (E (E (B (E e0))))) zC (b5 (E (B (E (B (E e0))))) zJ)
lemma zL:Y en ch 9 [dv]:=b6 4032 (B (B (E (B (E e0))))) zA (b5 (E (E (B (B (E e0))))) zK)
lemma zM:Y en ch 9 []:=b6 dv (B (E (B (B (E e0))))) yY (b5 (E (E (B (E (E e6))))) zL)
lemma Kn:N en ch 9:=i3 zM
lemma Ko:N iz cs 9:=I (E (B (B (B (E e0))))) Kn
abbrev Wr:=a2 ej fk Eo cs
abbrev dE (k:ℕ) (s:O):=!a1 ej fk f2 dx 32 k true s.ls s.pz s.ws
abbrev qY:List O:=a5 dx 32 32 10 [63,4032,dv,dw,dy,ea,eh,eg] ej Wr
lemma kH:qY.all (dE 10)=true:=by decide +kernel
lemma zN:Y ej cs 10 [63,4032,dv,dw,dy,ea,eh,eg]:=b2 (E (B (E (E k5)))) (G Ko a4) kH
lemma B4:Z ni 7:=a6 (I (B (B (B (B (E e0))))) (V x7))
lemma N4:Z ka 7:=a6 (I (E (E (E (E (B e0))))) (V B4))
lemma Kp:Z iz 8:=a6 (I (B (E (E (E (B e0))))) (V x2))
lemma zO:Z 419532825 5:=a6 (I (E (B (E (E (B e0))))) (V n6))
lemma zP:Z xn 5:=a6 (I (B (B (E (E (B e0))))) (V x8))
lemma zQ:Z ll 5:=a6 (I (E (E (B (E (B e0))))) (V n7))
lemma Kq:Z lp 5:=a6 (I (B (E (B (E (B e0))))) (V n7))
lemma zR:Z 419534400 4:=a6 (I (E (B (B (E (B e0))))) (V K7))
lemma q4D:Z 436315776 3:=a6 (I (B (B (B (E (B e0))))) (V t1))
abbrev Ws:=a2 ej fk Ep J
abbrev dF (k:ℕ) (s:O):=!a1 ej fk f2 dx gr k true s.ls s.pz s.ws
abbrev S4:List O:=a5 dx gr ud 10 [63,4032,es,dv,dw,dy,ea,eh,eg] ej Ws
abbrev A5:=S4.flatMap (fun s=>q9 ej dx gr 9 (true,s))
abbrev A0 (q:Bool×O):=!a1 ej fk f2 dx gr 9 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tg:(A5.take 8).all (A0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:((A5.drop 8).take 21).all (A0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ti:(A5.drop 29).all (A0)=true:=by decide +kernel
lemma Ua:A5.all (A0)=true:=D3 A5 A0 8 Tg (n3 A5 A0 8 21 Th Ti)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kI:S4.all (dF 10)=true:=I1 ej fk f2 dx gr 7 S4 (by decide +kernel) Ua
lemma zS:Y ej J 10 [63,4032,es,dv,dw,dy,ea,eh,eg]:=b2 (B (B (E (E k5)))) (G (V Kh) (G (V N4) (G (V Ki) (G (V F7) (G (V Kp) (G (V zO) (G (V zP) (G (V x8) (G (V Oh) (G (V Kb) (G (V zQ) (G (V B3) (G (V n6) (G (V q3) (G (V v6) (G (V Kq) (G (V zR) (G (V q4D) (G (V Nb) a4))))))))))))))))))) kI
lemma zT:Y ej J 10 [63,4032,dv,dw,dy,ea,eh,eg]:=b6 es (E (E (B (B (B d2))))) zN (b5 (E (E (E (B (B e0))))) zS)
lemma zU:Y ej J 10 [63,4032,dv,dy,ea,eh,eg]:=b6 dw (E (E (E (B (B d0))))) yW (b5 (B (E (E (B (B e0))))) zT)
lemma zV:Y ej J 10 [63,dv,dy,ea,eh,eg]:=b6 4032 (E (B (E (E (B d0))))) yV (b5 (E (B (E (B (B e0))))) zU)
lemma zW:Y ej J 10 [63,dy,ea,eh,eg]:=b6 dv (E (B (E (B (B d0))))) yT (b5 (B (B (E (B (B e0))))) zV)
lemma zX:Y ej J 10 [63,dy,eh,eg]:=b6 ea (E (B (E (B (E d2))))) yS (b5 (E (E (B (B (B e0))))) zW)
lemma zY:Y ej J 10 [dy,eh,eg]:=b6 63 (E (B (B (B (E d2))))) yQ (b5 (B (E (B (B (B e0))))) zX)
lemma zZ:Y ej J 10 [dy,eh]:=b6 eg (E (E (E (B (E d0))))) yP (b5 (E (B (B (B (B e0))))) zY)
lemma qa:Y ej J 10 [eh]:=b6 dy (E (B (B (E (E d0))))) yO (b5 (B (B (B (B (B e0))))) zZ)
lemma qb:Y ej J 10 []:=b6 eh (E (B (B (E (B d0))))) yM (b5 (E (E (E (E (E g0))))) qa)
lemma U7:Z ej 10:=a6 (i3 qb)
abbrev Bs:=a2 a7 ft Eq ci
abbrev dG (k:ℕ) (s:O):=!a1 a7 ft gc ds fh k true s.ls s.pz s.ws
abbrev qZ:List O:=[⟨0,Nat.sub 0x238e3924924965 (c8 Bs),Bs⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kJ:qZ.all (dG 14)=true:=by decide +kernel
lemma qc:Y a7 ci 14 ci:=t7 (E (E (B (E k5)))) (G yF (G T2 (G yG (G yH (G Z0 (G Kf (G (U 4094 U7) (G Iy (G T1 a4))))))))) kJ
lemma qd:N 954437120 co 8:=I (B (E (E (E (E g0))))) x6
lemma qe:N s9 co 8:=I (E (B (E (E (E g0))))) A9
lemma qf:N s9 cn 8:=I (B (B (E (E (E g0))))) P3
lemma Ks:N gv cn 4:=I (E (E (B (E (E g0))))) i2
lemma qg:N lg cn 4:=I (B (E (B (E (E g0))))) i1
lemma qh:N fb cn 4:=I (E (B (B (E (E g0))))) i1
lemma F9:Z ot 5:=a6 (I (B (B (B (E (E g0))))) (V n8))
lemma qi:Z 18543280128 3:=a6 (I (E (E (E (B (E g0))))) (V P2))
lemma qj:N 18258138176 cn 4:=I (B (E (E (B (E g0))))) Jz
abbrev Wt:=a2 oq 52097456128 Er cn
abbrev dH (k:ℕ) (s:O):=!a1 oq 52097456128 1351025728 jh fh k true s.ls s.pz s.ws
abbrev rA:List O:=a5 jh fh 0x249638e49248a0 9 [] oq Wt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kK:rA.all (dH 9)=true:=by decide +kernel
lemma Kt:N oq cn 9:=b4 (B (E (B (E k5)))) (G qf (G Kr (G Ks (G qg (G qh (G (U 3071 F9) (G (U 3071 p3) (G (U 3071 qi) (G qj a4))))))))) kK
lemma Ku:N wi co 9:=I (E (B (E (B (E g0))))) Kt
lemma qk:N 15711936 co 9:=I (B (B (E (B (E g0))))) Ku
lemma ql:N s2 co 9:=I (E (E (B (B (E g0))))) U2
lemma qm:N gy co 9:=I (B (E (B (B (E g0))))) U2
lemma Kv:N xe co 6:=I (E (B (B (B (E g0))))) n9
lemma qn:N 6923904 co 6:=I (B (B (B (B (E g0))))) Kv
lemma qo:Z 988520506 8:=a6 (I (E (E (E (E (B g0))))) (V E1))
lemma qp:N 409042944 co 4:=I (B (E (E (E (B g0))))) H6
lemma qq:N 408946176 co 4:=I (E (B (E (E (B g0))))) q1
lemma qr:N 579338274 co 4:=I (B (B (E (E (B g0))))) q1
lemma qs:N 8915106 co 4:=I (E (E (B (E (B g0))))) h8
lemma qt:N 5058560 co 4:=I (B (E (B (E (B g0))))) q2
lemma qu:N 4527168 co 4:=I (E (B (B (E (B g0))))) q1
lemma qv:Z 852172800 5:=a6 (I (B (B (B (E (B g0))))) (V n8))
lemma q4H:Z 715655808 5:=a6 (I (E (E (E (B (B g0))))) (V p3))
lemma Nc:Z wt 5:=a6 (I (B (E (E (B (B g0))))) (V q4H))
abbrev Wu:=a2 mw 558414352 Es co
abbrev dI (k:ℕ) (s:O):=!a1 mw 558414352 447153387 du my k true s.ls s.pz s.ws
abbrev rB:List O:=a5 du my tq 12 [] mw Wu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kL:rB.all (dI 12)=true:=by decide +kernel
lemma G0:N mw co 12:=b4 (E (B (B (E k5)))) (G qd (G Ji (G Jj (G qe (G Ku (G qk (G ql (G Jq (G qm (G qn (G Kv (G (U 4087 qo) (G (U 4087 E1) (G qp (G qq (G qr (G qs (G qt (G qu (G (U 4087 qv) (G (U 4087 K6) (G (U 4087 Nc) a4)))))))))))))))))))))) kL
lemma qw:Y a7 (F 3575) 14 (F 3575):=e2 d9 e3 (E (B (E (B (B g0))))) (X (B (B (E (B (B g0))))) G0)
lemma qx:Y a7 (F 3959) 14 (F 3959):=e2 d9 e3 (E (E (B (B (B g0))))) (X (B (E (B (B (B g0))))) G0)
lemma qy:Y a7 (F 4023) 14 (F 4023):=e2 d9 e3 (E (B (B (B (B g0))))) (X (B (B (B (B (B g0))))) G0)
lemma qz:Y a7 cw 14 cw:=e2 d9 e3 (E (E (E (E (E g1))))) Y9
lemma q10:Y a7 (F 3063) 14 (F 3063):=e2 d9 e3 (B (E (E (E (E g1))))) (X (E (B (E (E (E g1))))) G0)
lemma q11:Y a7 dm 14 dm:=e2 d9 e3 (B (B (E (E (E g1))))) (X (E (E (B (E (E g1))))) F3)
lemma q12:Y a7 co 14 co:=e2 d9 e3 (B (E (B (E (E g1))))) G0
lemma q13:N 419432025 cv 7:=I (E (B (B (E (E g1))))) P5
abbrev Wv:=a2 ff mr Et cv
abbrev dJ (k:ℕ) (s:O):=!a1 ff mr rr ji fv k true s.ls s.pz s.ws
abbrev rC:List O:=a5 ji fv 0x238e28a2 10 [] ff Wv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kM:rC.all (dJ 10)=true:=by decide +kernel
lemma Kx:N ff cv 10:=b4 (B (B (B (E k5)))) (G q13 (G Jn (G Kw (G (X (B (E (E (B (E c5))))) x5) (G (X (B (B (B (E (E g1))))) Ju) a4))))) kM
lemma q14:N ff (F 3567) 10:=I (E (E (E (B (E g1))))) Kx
lemma q15:Y a7 (F 3567) 14 (F 3567):=e2 d9 e3 (B (E (E (B (E g1))))) q14
lemma Ky:N ow ch 6:=I (E (B (E (B (E g1))))) n9
lemma Kz:N vb ch 4:=I (B (B (E (B (E g1))))) r8
lemma La:N tr ch 4:=I (E (E (B (B (E g1))))) i2
lemma U8:N rt ch 4:=I (B (E (B (B (E g1))))) i2
lemma q16:N 47244820480 ch 4:=I (E (B (B (B (E g1))))) i2
abbrev Ww:=a2 nj 38654761472 Eu ch
abbrev dK (k:ℕ) (s:O):=!a1 nj 38654761472 9663807808 el er k true s.ls s.pz s.ws
abbrev rD:List O:=a5 el er 0x8e38e38e3861 8 [] nj Ww
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kN:rD.all (dK 8)=true:=by decide +kernel
lemma U9:N nj ch 8:=b4 (E (E (E (B k5)))) (G Ky (G n9 (G Kz (G La (G U8 (G q16 (G i2 (G Y8 a4)))))))) kN
lemma Lb:N kk ch 8:=I (B (B (B (B (E g1))))) U9
lemma Lc:N ox cm 8:=I (E (E (E (E (B g1))))) Lb
lemma V0:N sp cm 8:=I (B (E (E (E (B g1))))) U9
lemma V1:N jm cm 8:=I (E (B (E (E (B g1))))) Lc
lemma q17:N te cm 9:=I (B (B (E (E (B g1))))) U0
lemma q18:N rf cm 9:=I (E (E (B (E (B g1))))) U0
lemma Ld:N xi cm 6:=I (B (E (B (E (B g1))))) H5
lemma q19:N 647495718 cm 6:=I (E (B (B (E (B g1))))) i7
lemma q1a:N kv cm 6:=I (B (B (B (E (B g1))))) i7
lemma q1b:N kp cm 6:=I (E (E (E (B (B g1))))) i7
lemma q1c:N tw cm 4:=I (B (E (E (B (B g1))))) i2
lemma q1d:N oz cm 4:=I (E (B (E (B (B g1))))) i2
lemma q1e:N kw cm 4:=I (B (B (E (B (B g1))))) i1
lemma Le:N ve cm 4:=I (E (E (B (B (B g1))))) i1
lemma q1f:N 85196805 cm 4:=I (B (E (B (B (B g1))))) n1
lemma q1g:N 613416996 cm 4:=I (E (B (B (B (B g1))))) n1
abbrev Wx:=a2 lh 41357438980 Ev cm
abbrev dL (k:ℕ) (s:O):=!a1 lh 41357438980 1183186979 dt f4 k true s.ls s.pz s.ws
abbrev rE:List O:=a5 dt f4 wm 11 [] lh Wx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kO:rE.all (dL 11)=true:=by decide +kernel
lemma G1:N lh cm 11:=b4 (B (E (E (B k5)))) (G Lc (G V0 (G V1 (G q17 (G q18 (G Ld (G q19 (G q1a (G q1b (G q1c (G q1d (G q1e (G Le (G q1f (G q1g a4))))))))))))))) kO
lemma q1h:Y a7 (F 3951) 14 (F 3951):=e2 d9 e3 (B (B (B (B (B g1))))) (X (E (E (E (E (E b7))))) G1)
abbrev Wy:=a2 ei fp Ew de
abbrev dM (k:ℕ) (s:O):=!a1 ei fp gp dt 32 k true s.ls s.pz s.ws
abbrev rF:List O:=a5 dt 32 32 11 [] ei Wy
lemma kP:rF.all (dM 11)=true:=by decide +kernel
lemma q1i:Y ei de 11 []:=b2 (E (B (E (B k5)))) (G Om a4) kP
lemma q1j:N 85197120 co 4:=I (B (E (E (E (E b7))))) h8
abbrev Wz:=a2 pf 554698752 Ex cw
abbrev dN (k:ℕ) (s:O):=!a1 pf 554698752 75759936 gq 2080 k true s.ls s.pz s.ws
abbrev rG:List O:=a5 gq 2080 2210 7 [] pf Wz
lemma kQ:rG.all (dN 7)=true:=by decide +kernel
lemma V2:N pf cw 7:=b4 (B (B (E (B k5)))) (G (X (E (B (E (E (E b7))))) q1j) (G (X (E (B (B (E (B a9))))) Q0) a4)) kQ
lemma q1k:N pm dk 7:=I (B (B (E (E (E b7))))) V2
abbrev Xa:=a2 pl 55834624020 Ey dk
abbrev dO (k:ℕ) (s:O):=!a1 pl 55834624020 8590131240 el 32 k true s.ls s.pz s.ws
abbrev rH:List O:=a5 el 32 32 8 [] pl Xa
lemma kR:rH.all (dO 8)=true:=by decide +kernel
lemma q1l:N pl dk 8:=b4 (E (E (B (B k5)))) (G q1k a4) kR
lemma q1m:N iq dd 8:=I (E (E (B (E (E b7))))) q1l
lemma q1n:N 654471207 dd 8:=I (B (E (B (E (E b7))))) Op
abbrev Xb:=a2 jn ri Ez cw
abbrev dP (k:ℕ) (s:O):=!a1 jn ri wd fc 32 k true s.ls s.pz s.ws
abbrev rI:List O:=a5 fc 32 32 8 [] jn Xb
lemma kS:rI.all (dP 8)=true:=by decide +kernel
lemma q1o:N jn cw 8:=b4 (B (E (B (B k5)))) (G V2 a4) kS
lemma q1p:N rg dd 8:=I (E (B (B (E (E b7))))) q1o
lemma N5:N lf cj 6:=I (B (B (B (E (E b7))))) n9
lemma V3:N gn cj 6:=I (E (E (E (B (E b7))))) i7
lemma V4:N jf cj 4:=I (B (E (E (B (E b7))))) L5
lemma V5:N tr cj 4:=I (E (B (E (B (E b7))))) i2
lemma V6:N od cj 4:=I (B (B (E (B (E b7))))) i1
lemma V7:N ic cj 4:=I (E (E (B (B (E b7))))) i1
lemma N6:N gv cj 4:=I (B (E (B (B (E b7))))) i2
abbrev Zk:=a2 fa ij Ho cv
abbrev gE (k:ℕ) (s:O):=!a1 fa ij lu dz eb k true s.ls s.pz s.ws
abbrev tW:List O:=a5 dz eb pb 9 [] fa Zk
lemma nH:tW.all (gE 9)=true:=by decide +kernel
lemma q5q:Y fa cv 9 []:=b2 (E (B (B (B k5)))) (G (X (B (E (E (B (E c5))))) N5) (G (X (B (E (E (B (E c5))))) V3) (G (X (B (E (E (B (E c5))))) N2) (G (X (B (E (E (B (E c5))))) E6) (G (X (B (E (E (B (E c5))))) V4) (G (X (B (E (E (B (E c5))))) E7) (G (X (B (E (E (B (E c5))))) V5) (G (X (B (E (E (B (E c5))))) V6) (G (X (B (E (E (B (E c5))))) V7) (G (X (B (E (E (B (E c5))))) N6) (G (U 4029 B3) (G Jo a4)))))))))))) nH
abbrev Zx:=a2 fa ij Ib da
abbrev gR (k:ℕ) (s:O):=!a1 fa ij lu dz eb k true s.ls s.pz s.ws
abbrev uJ:List O:=a5 dz eb pb 9 [4032] fa Zx
lemma nU:uJ.all (gR 9)=true:=by decide +kernel
lemma q5P:Y fa da 9 [4032]:=b2 (B (B (B (B k5)))) (G (X (E (B (B (B (E b7))))) N5) (G (X (E (B (B (B (E b7))))) V3) (G (X (E (B (B (B (E b7))))) N2) (G (X (E (B (B (B (E b7))))) E6) (G (X (E (B (B (B (E b7))))) V4) (G (X (E (B (B (B (E b7))))) E7) (G (X (E (B (B (B (E b7))))) V5) (G (X (E (B (B (B (E b7))))) V6) (G (X (E (B (B (B (E b7))))) V7) (G (X (E (B (B (B (E b7))))) N6) (G (U 3999 B3) (G (X (B (B (B (B (E b7))))) Kk) a4)))))))))))) nU
abbrev Zy:=a2 fa ij Ic cj
abbrev gS (k:ℕ) (s:O):=!a1 fa ij lu dz em k true s.ls s.pz s.ws
abbrev uK:List O:=a5 dz em 0x239249249249248a2 9 [4032,dw] fa Zy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:uK.all (gS 9)=true:=by decide +kernel
lemma q5Q:Y fa cj 9 [4032,dw]:=b2 (E (E (E (E k6)))) (G N5 (G V3 (G N2 (G E6 (G V4 (G E7 (G V5 (G V6 (G V7 (G N6 (G (U 4031 B3) a4))))))))))) nV
lemma q5r:Y fa cj 9 [4032]:=b6 dw (E (E (E (E (B b7))))) q5P (b5 (B (E (E (E (B b7))))) q5Q)
lemma q5s:Y fa cj 9 []:=b6 4032 (E (B (E (B (E c5))))) q5q (b5 (B (B (E (B (E c5))))) q5r)
lemma Lf:N fa cj 9:=i3 q5s
lemma V8:N ee cs 9:=I (E (B (E (E (B b7))))) Lf
lemma V9:N ee cm 9:=I (B (B (E (E (B b7))))) V8
lemma q1q:N lp cj 6:=I (E (E (B (E (B b7))))) E4
abbrev Xc:=a2 ei fp Fa dd
abbrev dQ (k:ℕ) (s:O):=!a1 ei fp gp dt er k true s.ls s.pz s.ws
abbrev rJ:List O:=a5 dt er 0x9a49218a28a2 11 [63] ei Xc
lemma kT:rJ.all (dQ 11)=true:=by decide +kernel
lemma q1r:Y ei dd 11 [63]:=b2 (B (E (E (E k6)))) (G q1m (G q1n (G q1p (G (X (B (E (B (E (B b7))))) V0) (G (X (B (E (B (E (B b7))))) V9) (G (X (E (B (B (E (B b7))))) q1q) (G (X (E (B (B (E (B b7))))) N5) (G (X (E (B (B (E (B b7))))) T8) a4)))))))) kT
lemma q1s:N fw dc 7:=I (B (B (B (E (B b7))))) V2
lemma y0:N gw ck 4:=I (E (E (E (B (B b7))))) i1
abbrev Xd:=a2 ga rj Fb cu
abbrev dR (k:ℕ) (s:O):=!a1 ga rj we kt jd k true s.ls s.pz s.ws
abbrev rK:List O:=a5 kt jd 0x228a2 7 [] ga Xd
lemma kU:rK.all (dR 7)=true:=by decide +kernel
lemma W0:N ga cu 7:=b4 (E (B (E (E k6)))) (G (X (E (B (B (B (E a9))))) v8) (G (X (E (B (B (B (E a9))))) y6) (G (X (E (B (B (B (E a9))))) y0) a4))) kU
lemma q1t:N ga dc 7:=I (B (E (E (B (B b7))))) W0
abbrev Xe:=a2 vr 1572868 Fc dn
abbrev dS (k:ℕ) (s:O):=!a1 vr 1572868 8388642 511 0 k true s.ls s.pz s.ws
abbrev rL:List O:=a5 511 0 0 3 [] vr Xe
lemma kV:rL.all (dS 3)=true:=by decide +kernel
lemma q1u:N vr dn 3:=b4 (B (B (E (E k6)))) a4 kV
lemma q1v:N 36516134946 cy 3:=I (E (B (E (B (B b7))))) q1u
abbrev Xf:=a2 jt 54228680720 Fd cy
abbrev dT (k:ℕ) (s:O):=!a1 jt 54228680720 310378530 el gk k true s.ls s.pz s.ws
abbrev rM:List O:=a5 el gk 0x8e48e3 8 [] jt Xf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kW:rM.all (dT 8)=true:=by decide +kernel
lemma q1w:N jt cy 8:=b4 (E (E (B (E k6)))) (G (X (B (B (E (B (B b7))))) G2) (G (X (B (B (E (B (B b7))))) Lg) (G q1v (G (X (B (B (E (B (B b7))))) F8) a4)))) kW
lemma q1x:N iq dc 8:=I (E (E (B (B (B b7))))) q1w
abbrev Xg:=a2 et ml Fe cu
abbrev dU (k:ℕ) (s:O):=!a1 et ml si gq 32 k true s.ls s.pz s.ws
abbrev rN:List O:=a5 gq 32 33 6 [] et Xg
lemma kX:rN.all (dU 6)=true:=by decide +kernel
lemma q1y:N et cu 6:=b4 (B (E (B (E k6)))) (G (X (E (B (B (B (E a9))))) x9) a4) kX
lemma q1z:N mx dc 6:=I (B (E (B (B (B b7))))) q1y
lemma W1:N jo cj 6:=I (E (B (B (B (B b7))))) n9
abbrev Xh:=a2 ei fp Ff dc
abbrev dV (k:ℕ) (s:O):=!a1 ei fp gp dt fv k true s.ls s.pz s.ws
abbrev rO:List O:=a5 dt fv 0x249228e3 11 [63,dv] ei Xh
lemma kY:rO.all (dV 11)=true:=by decide +kernel
lemma q1A:Y ei dc 11 [63,dv]:=b2 (E (B (B (E k6)))) (G q1s (G q1t (G q1x (G q1z (G (X (B (B (B (B (B b7))))) W1) a4))))) kY
lemma B5:N nl ck 4:=I (E (E (E (E (E c4))))) U8
abbrev Xi:=a2 jl 38655756800 Fg ct
abbrev dW (k:ℕ) (s:O):=!a1 jl 38655756800 8600420608 gq jd k true s.ls s.pz s.ws
abbrev rP:List O:=a5 gq jd 0x228a2 7 [] jl Xi
lemma kZ:rP.all (dW 7)=true:=by decide +kernel
lemma Lh:N jl ct 7:=b4 (B (B (B (E k6)))) (G (X (B (B (E (B (E c9))))) B5) (G (X (E (B (E (E (E e0))))) U5) (G (X (B (B (E (B (E c9))))) Oq) a4))) kZ
lemma q1B:N lp da 7:=I (B (E (E (E (E c4))))) Lh
lemma Li:N ut da 8:=I (E (B (E (E (E c4))))) U6
lemma q1C:N rg da 8:=I (B (B (E (E (E c4))))) Li
lemma q1D:N 55616471091 da 8:=I (E (E (B (E (E c4))))) U6
lemma N7:N fy cp 8:=I (B (E (B (E (E c4))))) y5
lemma Lj:N gv cp 4:=I (E (B (B (E (E c4))))) q2
lemma B6:Z nm 5:=a6 (I (B (B (B (E (E c4))))) (V m2))
lemma Lk:Z 5591061 4:=a6 (I (E (E (E (B (E c4))))) (V Ou))
lemma Ll:Z vm 4:=a6 (I (B (E (E (B (E c4))))) (V Lk))
abbrev Xj:=a2 lm 23622348820 Fh J
abbrev dX (k:ℕ) (s:O):=!a1 lm 23622348820 1073807363 mz 2080 k true s.ls s.pz s.ws
abbrev rQ:List O:=a5 mz 2080 2144 6 [] lm Xj
lemma lA:rQ.all (dX 6)=true:=by decide +kernel
lemma G3:Z lm 6:=h7 (E (E (E (B k6)))) (G v6 (G Ll a4)) lA
abbrev Xk:=a2 ei fp Fi da
abbrev dY (k:ℕ) (s:O):=!a1 ei fp gp dt er k true s.ls s.pz s.ws
abbrev rR:List O:=a5 dt er 0x9259a28a28a3 11 [63,es,dv] ei Xk
lemma lB:rR.all (dY 11)=true:=by decide +kernel
lemma q1E:Y ei da 11 [63,es,dv]:=b2 (B (E (E (B k6)))) (G q1B (G q1C (G q1D (G Li (G (X (B (B (B (B (E b7))))) N7) (G (X (B (B (B (B (E b7))))) Lj) (G (U 3999 B6) (G (U 3999 G3) a4)))))))) lB
lemma q1F:N fy cj 8:=I (E (B (E (B (E c4))))) U9
lemma Lm:N kx cj 6:=I (B (B (E (B (E c4))))) T5
abbrev Xl:=a2 gh pu Fj ch
abbrev dZ (k:ℕ) (s:O):=!a1 gh pu s4 el jd k true s.ls s.pz s.ws
abbrev rS:List O:=a5 el jd 0x228a0 7 [] gh Xl
lemma lC:rS.all (dZ 7)=true:=by decide +kernel
lemma W2:N gh ch 7:=b4 (E (B (E (B k6)))) (G i7 (G Y8 (G i1 a4))) lC
lemma Ln:N iq cj 7:=I (E (E (B (B (E c4))))) W2
lemma Lo:N vn cj 4:=I (B (E (B (B (E c4))))) i2
lemma Lp:N sk cj 4:=I (E (B (B (B (E c4))))) Jd
lemma Lq:N o4 cj 4:=I (B (B (B (B (E c4))))) n1
abbrev Xm:=a2 ja rn Fk cj
abbrev eA (k:ℕ) (s:O):=!a1 ja rn vx dr er k true s.ls s.pz s.ws
abbrev rT:List O:=a5 dr er 0x9249218628a2 9 [] ja Xm
lemma lD:rT.all (eA 9)=true:=by decide +kernel
lemma q1G:N ja cj 9:=b4 (B (B (E (B k6)))) (G x5 (G Lm (G W1 (G Ln (G (U 4031 N4) (G Lo (G Lp (G Lq a4)))))))) lD
lemma Lr:N kv ch 6:=I (E (E (E (E (B c4))))) H9
lemma W3:N li ch 7:=I (B (E (E (E (B c4))))) W2
lemma Ls:N wv ch 4:=I (E (B (E (E (B c4))))) h8
lemma G4:N lj ch 4:=I (B (B (E (E (B c4))))) r8
lemma G5:N kw ch 4:=I (E (E (B (E (B c4))))) i2
lemma Lt:N vd ch 4:=I (B (E (B (E (B c4))))) i1
lemma B7:Z mx 5:=a6 (I (E (B (B (E (B c4))))) (V m2))
abbrev Xn:=a2 ga rj Fl J
abbrev eB (k:ℕ) (s:O):=!a1 ga rj we kt 0 k true s.ls s.pz s.ws
abbrev rU:List O:=a5 kt 0 0 5 [] ga Xn
lemma lE:rU.all (eB 5)=true:=by decide +kernel
lemma G6:Z ga 5:=h7 (E (E (B (B k6)))) a4 lE
lemma G7:Z oy 5:=a6 (I (B (B (B (E (B c4))))) (V G6))
lemma Lu:Z wx 4:=a6 (I (E (E (E (B (B c4))))) (V t0))
abbrev Xo:=a2 f0 rl Fm J
abbrev eC (k:ℕ) (s:O):=!a1 f0 rl wf fc gk k true s.ls s.pz s.ws
abbrev rV:List O:=a5 fc gk 0x861860 6 [] f0 Xo
lemma lF:rV.all (eC 6)=true:=by decide +kernel
lemma q0:Z f0 6:=h7 (B (E (B (B k6)))) (G G7 (G Lu (G W4 (G t0 a4)))) lF
abbrev Za:=a2 ez ik He db
abbrev fU (k:ℕ) (s:O):=!a1 ez ik mv dr fu k true s.ls s.pz s.ws
abbrev tM:List O:=a5 dr fu xk 9 [] ez Za
lemma mX:tM.all (fU 9)=true:=by decide +kernel
lemma q55:Y ez db 9 []:=b2 (E (B (B (B k6)))) (G (X (B (E (E (B (B c4))))) Lr) (G (X (B (E (E (B (B c4))))) W3) (G (X (B (E (E (B (B c4))))) Ls) (G (X (B (E (E (B (B c4))))) G4) (G (X (B (E (E (B (B c4))))) G5) (G (X (B (E (E (B (B c4))))) w8) (G (X (B (E (E (B (B c4))))) t6) (G (X (B (E (E (B (B c4))))) C1) (G (X (B (E (E (B (B c4))))) i2) (G (X (B (E (E (B (B c4))))) Lt) (G (X (B (E (E (B (B c4))))) C2) (G (U 2031 B7) (G (U 2031 q0) (G (X (E (B (E (B (B c4))))) V0) a4)))))))))))))) mX
abbrev Zb:=a2 ez ik Hf ch
abbrev fV (k:ℕ) (s:O):=!a1 ez ik mv dr ey k true s.ls s.pz s.ws
abbrev tN:List O:=a5 dr ey xp 9 [dv] ez Zb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY:tN.all (fV 9)=true:=by decide +kernel
lemma q56:Y ez ch 9 [dv]:=b2 (B (B (B (B k6)))) (G Lr (G W3 (G Ls (G G4 (G G5 (G w8 (G t6 (G C1 (G i2 (G Lt (G C2 (G (U 2047 B7) (G (U 2047 q0) a4))))))))))))) mY
lemma q57:Y ez ch 9 []:=b6 dv (B (E (B (B (E e0))))) q55 (b5 (E (E (B (E (E e6))))) q56)
lemma q1H:N ez ch 9:=i3 q57
lemma q1I:N ez cj 9:=I (B (B (E (B (B c4))))) q1H
lemma q1J:N 749912064 ch 6:=I (E (E (B (B (B c4))))) i7
lemma q1K:N 766774080 ch 7:=I (B (E (B (B (B c4))))) N3
abbrev Xp:=a2 lx 554752512 Fn ch
abbrev eD (k:ℕ) (s:O):=!a1 lx 554752512 212205888 dz gk k true s.ls s.pz s.ws
abbrev rW:List O:=a5 dz gk 0x8628a0 9 [] lx Xp
lemma lG:rW.all (eD 9)=true:=by decide +kernel
lemma q1L:N lx ch 9:=b4 (E (E (E (E k7)))) (G Lb (G q1J (G L9 (G q1K a4)))) lG
lemma Lv:N ee cj 9:=I (E (B (B (B (B c4))))) q1L
lemma q1M:N kp cj 6:=I (B (B (B (B (B c4))))) i7
lemma q1N:N fw cj 6:=I (E (E (E (E (E e5))))) y3
lemma q1O:N 352321557 cj 4:=I (B (E (E (E (E e5))))) n1
abbrev Xq:=a2 ei fp Fo cj
abbrev eE (k:ℕ) (s:O):=!a1 ei fp gp dt fz k true s.ls s.pz s.ws
abbrev rX:List O:=a5 dt fz wj 11 [63,es,dv,dw] ei Xq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lH:rX.all (eE 11)=true:=by decide +kernel
lemma q1P:Y ei cj 11 [63,es,dv,dw]:=b2 (B (E (E (E k7)))) (G q1F (G q1G (G q1I (G Lv (G q1M (G x5 (G Lm (G q1N (G W1 (G T7 (G Lo (G q1O (G Lp (G Lq (G N6 (G (U 4031 B6) a4)))))))))))))))) lH
lemma q1Q:Y ei cj 11 [63,es,dv]:=b6 dw (E (E (E (E (B b7))))) q1E (b5 (E (B (E (E (E e5))))) q1P)
lemma q1R:Y ei cj 11 [63,dv]:=b6 es (B (B (E (E (E e5))))) q1A (b5 (E (E (B (E (E e5))))) q1Q)
lemma q1S:Y ei cj 11 [63]:=b6 dv (B (E (B (E (E e5))))) q1r (b5 (E (B (B (E (E e5))))) q1R)
lemma q1T:Y ei cj 11 []:=b6 63 (B (B (B (E (E e5))))) q1i (b5 (E (B (E (E (B d8))))) q1S)
lemma G8:N ei cj 11:=i3 q1T
lemma q1U:Y a7 dd 14 dd:=e2 d9 e3 (E (E (E (B (E e5))))) (X (E (B (B (E (B b7))))) G8)
lemma q1V:Y a7 dg 14 dg:=e2 d9 e3 (B (E (E (B (E e5))))) (X (E (B (E (B (E e5))))) G1)
lemma q1W:N 221512512 ct 7:=I (B (B (E (B (E e5))))) C0
abbrev Xr:=a2 ov 39208356352 Fp ct
abbrev eF (k:ℕ) (s:O):=!a1 ov 39208356352 vv fc 32 k true s.ls s.pz s.ws
abbrev rY:List O:=a5 fc 32 32 8 [] ov Xr
lemma lI:rY.all (eF 8)=true:=by decide +kernel
lemma Lw:N ov ct 8:=b4 (E (B (E (E k7)))) (G C0 a4) lI
abbrev Xs:=a2 iv 39209404928 Fq ct
abbrev eG (k:ℕ) (s:O):=!a1 iv 39209404928 9875751232 dr gk k true s.ls s.pz s.ws
abbrev rZ:List O:=a5 dr gk 0x9618a2 10 [] iv Xs
lemma lJ:rZ.all (eG 10)=true:=by decide +kernel
lemma N8:N iv ct 10:=b4 (B (B (E (E k7)))) (G q1W (G Lh (G Lw (G (X (E (B (E (E (E e0))))) U5) a4)))) lJ
lemma q1X:N en (F 3055) 10:=I (E (E (B (B (E e5))))) N8
lemma q1Y:Y a7 (F 3055) 14 (F 3055):=e2 d9 e3 (B (E (B (B (E e5))))) q1X
lemma q1Z:Y a7 db 14 db:=e2 d9 e3 (E (B (B (B (E e5))))) (X (E (B (E (B (B c4))))) G1)
lemma Lx:N wr cm 8:=I (B (B (B (B (E e5))))) H4
lemma q20:N 988520448 cm 8:=I (E (E (E (E (B e5))))) H3
lemma q21:N 460064475 cm 9:=I (B (E (E (E (B e5))))) T9
lemma q22:N kb cm 6:=I (E (B (E (E (B e5))))) y3
abbrev Bt:=a2 a7 ft Fr cm
abbrev eH (k:ℕ) (s:O):=!a1 a7 ft gc ds er k true s.ls s.pz s.ws
abbrev sB:List O:=[⟨0,Nat.sub 0x8a79e4925965 (c8 Bt),Bt⟩]
lemma lK:sB.all (eH 14)=true:=by decide +kernel
lemma q23:Y a7 cm 14 cm:=t7 (E (E (B (E k7)))) (G Lx (G q20 (G V1 (G q21 (G Jm (G q22 (G Ld (G G1 a4)))))))) lK
lemma N9:N md cr 11:=I (B (B (E (E (B e5))))) G8
lemma q24:Y a7 dk 14 dk:=e2 d9 e3 (E (E (B (E (B e5))))) (X (B (E (B (E (B e5))))) N9)
lemma q25:N 187478720 dh 8:=I (E (B (B (E (B e5))))) E9
lemma W5:N uh cs 8:=I (B (B (B (E (B e5))))) y5
lemma q26:N 11184768 cq 6:=I (E (E (E (B (B e5))))) E4
lemma q27:N 596520960 cq 6:=I (B (E (E (B (B e5))))) E4
lemma q28:N 174720 cs 4:=I (E (B (E (B (B e5))))) r8
lemma q29:N kw cs 4:=I (B (B (E (B (B e5))))) q2
lemma q4K:Z 579477504 3:=a6 (I (E (E (B (B (B e5))))) (V A7))
lemma q4L:N tw cq 4:=I (B (E (B (B (B e5))))) r8
lemma q4M:N 2663040 cq 4:=I (E (B (B (B (B e5))))) r8
abbrev Xt:=a2 r2 554220032 Fs dh
abbrev eI (k:ℕ) (s:O):=!a1 r2 554220032 178651328 dz eb k true s.ls s.pz s.ws
abbrev sC:List O:=a5 dz eb 0x9659a49a49658e3861 10 [] r2 Xt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lL:sC.all (eI 10)=true:=by decide +kernel
lemma Ly:N r2 dh 10:=b4 (B (E (B (E k7)))) (G q25 (G (X (B (B (B (B (B e5))))) W5) (G (X (E (E (E (E (E c6))))) q26) (G (X (E (E (E (E (E c6))))) q27) (G (X (B (B (B (B (B e5))))) q28) (G (X (B (B (B (B (B e5))))) q29) (G (U 3963 K6) (G (U 3963 Y3) (G (U 3963 Nc) (G (U 3963 q4K) (G (X (E (E (E (E (E c6))))) q4L) (G (X (E (E (E (E (E c6))))) q4M) a4)))))))))))) lL
lemma q2a:Y a7 dh 14 dh:=e2 d9 e3 (B (E (E (E (E c6))))) Ly
lemma q2b:Y a7 dc 14 dc:=e2 d9 e3 (E (B (E (E (E c6))))) (X (B (B (B (B (B b7))))) G8)
lemma W6:N jm ck 8:=I (B (B (E (E (E c6))))) y5
lemma O0:N mi ch 4:=I (E (E (B (E (E c6))))) i1
abbrev Xu:=a2 gj rh Ft ch
abbrev eJ (k:ℕ) (s:O):=!a1 gj rh wc jh fv k true s.ls s.pz s.ws
abbrev sD:List O:=a5 jh fv 0x239248a0 9 [] gj Xu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lM:sD.all (eJ 9)=true:=by decide +kernel
lemma Lz:N gj ch 9:=b4 (E (B (B (E k7)))) (G y5 (G L9 (G Iz (G O0 (G (U 2047 F4) a4))))) lM
lemma W7:N so ck 9:=I (B (E (B (E (E c6))))) Lz
lemma W8:N gj ck 9:=I (E (B (B (E (E c6))))) Lz
lemma W9:N ui ck 9:=I (B (B (B (E (E c6))))) p4
lemma q2c:Y ee cj 9 []:=r7 [] Lv
abbrev Yz:=a2 ee gu Hd db
abbrev fT (k:ℕ) (s:O):=!a1 ee gu kq dz eb k true s.ls s.pz s.ws
abbrev tL:List O:=a5 dz eb pa 9 [] ee Yz
lemma mW:tL.all (fT 9)=true:=by decide +kernel
lemma q52:Y ee db 9 []:=b2 (B (B (B (E k7)))) (G (U 2031 B4) (G (X (B (E (E (B (B c4))))) M6) (G (X (B (E (E (B (B c4))))) G4) (G (X (B (E (E (B (B c4))))) G5) (G (X (B (E (E (B (B c4))))) O1) (G (X (B (E (E (B (B c4))))) w8) (G (X (B (E (E (B (B c4))))) t6) (G (X (B (E (E (B (B c4))))) G2) (G (U 2031 v4) (G (U 2031 j5) (G (U 2031 q0) (G (X (E (B (E (B (B c4))))) Le) a4)))))))))))) mW
abbrev Zq:=a2 ee gu Hu cy
abbrev gK (k:ℕ) (s:O):=!a1 ee gu kq dz eb k true s.ls s.pz s.ws
abbrev uC:List O:=a5 dz eb pa 9 [dv] ee Zq
lemma nN:uC.all (gK 9)=true:=by decide +kernel
lemma q5F:Y ee cy 9 [dv]:=b2 (E (E (E (B k7)))) (G (U 2015 B4) (G (X (B (B (E (B (B b7))))) M6) (G (X (B (B (E (B (B b7))))) G4) (G (X (B (B (E (B (B b7))))) G5) (G (X (B (B (E (B (B b7))))) O1) (G (X (B (B (E (B (B b7))))) w8) (G (X (B (B (E (B (B b7))))) t6) (G (X (B (B (E (B (B b7))))) G2) (G (U 2015 v4) (G (U 2015 j5) (G (U 2015 q0) (G (X (E (E (E (B (E c6))))) Lj) a4)))))))))))) nN
abbrev Zr:=a2 ee gu Hv ch
abbrev gL (k:ℕ) (s:O):=!a1 ee gu kq dz em k true s.ls s.pz s.ws
abbrev uD:List O:=a5 dz em 0x228e3924924924921 9 [dv,dw] ee Zr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nO:uD.all (gL 9)=true:=by decide +kernel
lemma q5G:Y ee ch 9 [dv,dw]:=b2 (B (E (E (B k7)))) (G (U 2047 B4) (G M6 (G G4 (G G5 (G O1 (G w8 (G t6 (G G2 (G (U 2047 v4) (G (U 2047 j5) (G (U 2047 q0) a4))))))))))) nO
lemma q53:Y ee ch 9 [dv]:=b6 dw (B (E (E (B (E e0))))) q5F (b5 (B (E (E (B (E c6))))) q5G)
lemma q54:Y ee ch 9 []:=b6 dv (B (E (B (B (E e0))))) q52 (b5 (E (E (B (E (E e6))))) q53)
lemma Ma:N ee ch 9:=i3 q54
lemma q2d:N ee cq 9:=I (E (B (E (B (E c6))))) Ma
lemma q2e:Y ee cq 9 [dy]:=r7 [dy] q2d
lemma q2f:Y ee ch 9 [dy,ea]:=r7 [dy,ea] Ma
lemma q2g:Y ee cs 9 [dy,ea,ed]:=r7 [dy,ea,ed] V8
lemma q2h:N 44711451200 ch 8:=I (B (B (E (B (E c6))))) y5
abbrev Xv:=a2 fa ij Fu ch
abbrev eK (k:ℕ) (s:O):=!a1 fa ij lu dz 32 k true s.ls s.pz s.ws
abbrev sE:List O:=a5 dz 32 32 9 [] fa Xv
lemma lN:sE.all (eK 9)=true:=by decide +kernel
lemma q2i:N fa ch 9:=b4 (E (B (E (B k7)))) (G q2h a4) lN
lemma Mb:N ee cp 9:=I (E (E (B (B (E c6))))) q2i
lemma q2j:Y ee cp 9 [es,dy,ea,ed]:=r7 [es,dy,ea,ed] Mb
lemma q2k:Y ee cm 9 [es,dw,dy,ea,ed]:=r7 [es,dw,dy,ea,ed] V9
lemma q2l:N ee ci 9:=I (B (E (B (B (E c6))))) Ke
lemma q2m:Y ee ci 9 [es,dv,dw,dy,ea,ed]:=r7 [es,dv,dw,dy,ea,ed] q2l
lemma Mc:Z lf 5:=a6 (I (E (B (B (B (E c6))))) (V m2))
abbrev Xw:=a2 ee gu Fv J
abbrev eL (k:ℕ) (s:O):=!a1 ee gu kq dz ey k true s.ls s.pz s.ws
abbrev S5:List O:=a5 dz ey xo 9 [63,es,dv,dw,dy,ea,ed] ee Xw
abbrev K2:=S5.flatMap (fun s=>q9 ee dz ey 8 (true,s))
abbrev K0 (q:Bool×O):=!a1 ee gu kq dz ey 8 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tj:(K2.take 73).all (K0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:(K2.drop 73).all (K0)=true:=by decide +kernel
lemma Ub:K2.all (K0)=true:=D3 K2 K0 73 Tj Tk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lO:S5.all (eL 9)=true:=I1 ee gu kq dz ey 6 S5 (by decide +kernel) Ub
lemma q2n:Y ee J 9 [63,es,dv,dw,dy,ea,ed]:=b2 (B (B (E (B k7)))) (G (V N4) (G (V B4) (G (V Kq) (G (V n6) (G (V Mc) (G (V j5) (G (V v4) (G (V G7) (G (V q3) (G (V q0) (G (V t0) (G (V Lu) (G (V W4) a4))))))))))))) lO
lemma q2o:Y ee J 9 [es,dv,dw,dy,ea,ed]:=b6 63 (E (B (B (B (E d2))))) q2m (b5 (B (B (B (B (E c6))))) q2n)
lemma q2p:Y ee J 9 [es,dw,dy,ea,ed]:=b6 dv (E (B (E (B (B d0))))) q2k (b5 (E (E (E (E (B c6))))) q2o)
lemma q2q:Y ee J 9 [es,dy,ea,ed]:=b6 dw (E (E (E (B (B d0))))) q2j (b5 (B (E (E (E (B c6))))) q2p)
lemma q2r:Y ee J 9 [dy,ea,ed]:=b6 es (E (E (B (B (B d2))))) q2g (b5 (E (B (E (E (B c6))))) q2q)
lemma q2s:Y ee J 9 [dy,ea]:=b6 ed (E (E (B (B (E d2))))) q2f (b5 (B (B (E (E (B c6))))) q2r)
lemma q2t:Y ee J 9 [dy]:=b6 ea (E (B (E (B (E d2))))) q2e (b5 (E (E (B (E (B c6))))) q2s)
lemma q2u:Y ee J 9 []:=b6 dy (E (B (B (E (E d0))))) q2c (b5 (B (E (B (E (B c6))))) q2t)
lemma G9:Z ee 9:=a6 (i3 q2u)
lemma O2:Z lx 9:=a6 (I (E (B (B (E (B c6))))) (V G9))
lemma X0:N iv ck 9:=I (B (B (B (E (B c6))))) Jr
lemma q2v:N ln cn 4:=I (E (E (E (B (B c6))))) i2
lemma X1:Z jo 5:=a6 (I (B (E (E (B (B c6))))) (V n7))
abbrev Xx:=a2 fy pt Fw cn
abbrev eM (k:ℕ) (s:O):=!a1 fy pt vy el gk k true s.ls s.pz s.ws
abbrev sF:List O:=a5 el gk 0x8618a2 7 [] fy Xx
lemma lP:sF.all (eM 7)=true:=by decide +kernel
lemma q2w:N fy cn 7:=b4 (E (E (B (B k7)))) (G Ks (G q2v (G (U 3071 X1) (G (U 3071 Mc) a4)))) lP
lemma H0:N kk ck 7:=I (E (B (E (B (B c6))))) q2w
lemma H1:N rt ck 4:=I (B (B (E (B (B c6))))) U8
lemma H2:N kd ck 4:=I (E (E (B (B (B c6))))) i2
abbrev Zc:=a2 fg im Hg ct
abbrev fW (k:ℕ) (s:O):=!a1 fg im ma dr eb k true s.ls s.pz s.ws
abbrev tO:List O:=a5 dr eb ko 9 [] fg Zc
lemma mZ:tO.all (fW 9)=true:=by decide +kernel
lemma q58:Y fg ct 9 []:=b2 (B (E (B (B k7)))) (G (X (B (B (E (B (E c9))))) H0) (G (X (B (B (E (B (E c9))))) B1) (G (X (B (B (E (B (E c9))))) B2) (G (X (B (B (E (B (E c9))))) y4) (G (X (B (B (E (B (E c9))))) B5) (G (X (B (B (E (B (E c9))))) v8) (G (X (B (B (E (B (E c9))))) y6) (G (X (B (B (E (B (E c9))))) y0) (G (X (B (B (E (B (E c9))))) x9) (G (X (B (B (E (B (E c9))))) H1) (G (X (B (B (E (B (E c9))))) H2) (G Lw a4)))))))))))) mZ
abbrev Zs:=a2 fg im Hw dg
abbrev gM (k:ℕ) (s:O):=!a1 fg im ma dr eb k true s.ls s.pz s.ws
abbrev uE:List O:=a5 dr eb ko 9 [4032] fg Zs
lemma nP:uE.all (gM 9)=true:=by decide +kernel
lemma q5H:Y fg dg 9 [4032]:=b2 (E (B (B (B k7)))) (G (X (B (E (B (B (B c6))))) H0) (G (X (B (E (B (B (B c6))))) B1) (G (X (B (E (B (B (B c6))))) B2) (G (X (B (E (B (B (B c6))))) y4) (G (X (B (E (B (B (B c6))))) B5) (G (X (B (E (B (B (B c6))))) v8) (G (X (B (E (B (B (B c6))))) y6) (G (X (B (E (B (B (B c6))))) y0) (G (X (B (E (B (B (B c6))))) x9) (G (X (B (E (B (B (B c6))))) H1) (G (X (B (E (B (B (B c6))))) H2) (G Jp a4)))))))))))) nP
abbrev aE:=a2 fg im Ii cu
abbrev gY (k:ℕ) (s:O):=!a1 fg im ma dr eb k true s.ls s.pz s.ws
abbrev uR:List O:=a5 dr eb 0x864924924924924921 9 [4032,dv] fg aE
lemma oB:uR.all (gY 9)=true:=by decide +kernel
lemma q5X:Y fg cu 9 [4032,dv]:=b2 (B (B (B (B k7)))) (G (X (E (B (B (B (E a9))))) H0) (G (X (E (B (B (B (E a9))))) B1) (G (X (E (B (B (B (E a9))))) B2) (G (X (E (B (B (B (E a9))))) y4) (G (X (E (B (B (B (E a9))))) B5) (G (X (E (B (B (B (E a9))))) v8) (G (X (E (B (B (B (E a9))))) y6) (G (X (E (B (B (B (E a9))))) y0) (G (X (E (B (B (B (E a9))))) x9) (G (X (E (B (B (B (E a9))))) H1) (G (X (E (B (B (B (E a9))))) H2) (G W0 a4)))))))))))) oB
lemma Me:N uy cs 8:=I (E (B (B (B (B c6))))) W5
abbrev aL:=a2 fg im Ip df
abbrev hI (k:ℕ) (s:O):=!a1 fg im ma dr eb k true s.ls s.pz s.ws
abbrev uY:List O:=a5 dr eb ko 9 [4032,dv,dw] fg aL
lemma oI:uY.all (hI 9)=true:=by decide +kernel
lemma q65:Y fg df 9 [4032,dv,dw]:=b2 (E (E (E (E j3)))) (G (X (B (B (B (B (B c6))))) H0) (G (X (B (B (B (B (B c6))))) B1) (G (X (B (B (B (B (B c6))))) B2) (G (X (B (B (B (B (B c6))))) y4) (G (X (B (B (B (B (B c6))))) B5) (G (X (B (B (B (B (B c6))))) v8) (G (X (B (B (B (B (B c6))))) y6) (G (X (B (B (B (B (B c6))))) y0) (G (X (B (B (B (B (B c6))))) x9) (G (X (B (B (B (B (B c6))))) H1) (G (X (B (B (B (B (B c6))))) H2) (G (X (E (E (E (E (E f5))))) Me) a4)))))))))))) oI
abbrev aM:=a2 fg im Iq ck
abbrev hJ (k:ℕ) (s:O):=!a1 fg im ma dr em k true s.ls s.pz s.ws
abbrev uZ:List O:=a5 dr em 0x24924924924924921 9 [4032,es,dv,dw] fg aM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oJ:uZ.all (hJ 9)=true:=by decide +kernel
lemma q66:Y fg ck 9 [4032,es,dv,dw]:=b2 (B (E (E (E j3)))) (G H0 (G B1 (G B2 (G y4 (G B5 (G v8 (G y6 (G y0 (G x9 (G H1 (G H2 a4))))))))))) oJ
lemma q5Y:Y fg ck 9 [4032,dv,dw]:=b6 es (B (E (E (E (E e6))))) q65 (b5 (B (E (E (E (E f5))))) q66)
lemma q5I:Y fg ck 9 [4032,dv]:=b6 dw (B (E (B (B (B c5))))) q5X (b5 (E (B (E (B (E e0))))) q5Y)
lemma q59:Y fg ck 9 [4032]:=b6 dv (B (B (E (E (E e6))))) q5H (b5 (E (B (E (E (E f5))))) q5I)
lemma q5a:Y fg ck 9 []:=b6 4032 (B (B (B (B (B c5))))) q58 (b5 (B (B (E (B (E c5))))) q59)
lemma O3:N fg ck 9:=i3 q5a
lemma X2:N tu ck 7:=I (B (B (E (E (E f5))))) N3
lemma q2U:N jo cp 6:=I (E (E (B (E (E f5))))) T5
lemma q2V:N ln cp 4:=I (B (E (B (E (E f5))))) H7
lemma q2W:N jx cp 4:=I (E (B (B (E (E f5))))) q2
lemma q2X:Z o4 3:=a6 (I (B (B (B (E (E f5))))) (V A7))
lemma q2Y:N fm cp 4:=I (E (E (E (B (E f5))))) H7
abbrev Yb:=a2 fy pt Gb cu
abbrev eR (k:ℕ) (s:O):=!a1 fy pt vy el er k true s.ls s.pz s.ws
abbrev sK:List O:=a5 el er 0x9259249248a1 9 [] fy Yb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:sK.all (eR 9)=true:=by decide +kernel
lemma X4:N fy cu 9:=b4 (E (B (E (E j3)))) (G W0 (G (X (B (B (B (B (E a9))))) q2U) (G (X (B (B (B (B (E a9))))) q2V) (G (X (B (B (B (B (E a9))))) q2W) (G (X (E (B (B (B (E a9))))) v8) (G (X (E (B (B (B (E a9))))) y0) (G (U 3807 q2X) (G (X (B (B (B (B (E a9))))) q2Y) a4)))))))) lU
lemma q2Z:N jm cu 9:=I (B (E (E (B (E f5))))) X4
abbrev Yc:=a2 gj rh Gc cu
abbrev eS (k:ℕ) (s:O):=!a1 gj rh wc jh 32 k true s.ls s.pz s.ws
abbrev sL:List O:=a5 jh 32 32 10 [] gj Yc
lemma lV:sL.all (eS 10)=true:=by decide +kernel
lemma Mi:N gj cu 10:=b4 (B (B (E (E j3)))) (G q2Z a4) lV
abbrev Zl:=a2 gg mf Hp cu
abbrev gF (k:ℕ) (s:O):=!a1 gg mf rq fd fz k true s.ls s.pz s.ws
abbrev tX:List O:=a5 fd fz wk 12 [] gg Zl
lemma nI:tX.all (gF 12)=true:=by decide +kernel
lemma q5t:Y gg cu 12 []:=b2 (E (E (B (E j3)))) (G (X (E (B (B (B (E a9))))) P8) (G (X (E (B (B (B (E a9))))) W6) (G (X (E (B (B (B (E a9))))) W7) (G (X (E (B (B (B (E a9))))) W8) (G (X (E (B (B (B (E a9))))) W9) (G (U 3807 O2) (G (X (E (B (B (B (E a9))))) X0) (G (X (E (B (B (B (E a9))))) p4) (G (X (E (B (B (B (E a9))))) O3) (G (X (E (B (B (B (E a9))))) Q1) (G (X (E (B (B (B (E a9))))) P9) (G (X (E (B (B (B (E a9))))) X2) (G (X (E (B (B (B (E a9))))) Q2) (G (X (E (B (B (B (E a9))))) O4) (G (X (E (B (B (B (E a9))))) H8) (G Mi a4)))))))))))))))) nI
abbrev Zz:=a2 gg mf Id cw
abbrev gT (k:ℕ) (s:O):=!a1 gg mf rq fd fz k true s.ls s.pz s.ws
abbrev uL:List O:=a5 fd fz wl 12 [dw] gg Zz
lemma nW:uL.all (gT 12)=true:=by decide +kernel
lemma q5R:Y gg cw 12 [dw]:=b2 (B (E (B (E j3)))) (G (X (E (B (B (E (B a9))))) P8) (G (X (E (B (B (E (B a9))))) W6) (G (X (E (B (B (E (B a9))))) W7) (G (X (E (B (B (E (B a9))))) W8) (G (X (E (B (B (E (B a9))))) W9) (G (U 3831 O2) (G (X (E (B (B (E (B a9))))) X0) (G (X (E (B (B (E (B a9))))) p4) (G (X (E (B (B (E (B a9))))) O3) (G (X (E (B (B (E (B a9))))) Q1) (G (X (E (B (B (E (B a9))))) P9) (G (X (E (B (B (E (B a9))))) X2) (G (X (E (B (B (E (B a9))))) Q2) (G (X (E (B (B (E (B a9))))) O4) (G (X (E (B (B (E (B a9))))) H8) (G Y9 a4)))))))))))))))) nW
abbrev aA:=a2 gg mf Ie ck
abbrev gU (k:ℕ) (s:O):=!a1 gg mf rq fd f4 k true s.ls s.pz s.ws
abbrev uM:List O:=a5 fd f4 wn 12 [ex,dw] gg aA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nX:uM.all (gU 12)=true:=by decide +kernel
lemma q5S:Y gg ck 12 [ex,dw]:=b2 (E (B (B (E j3)))) (G P8 (G W6 (G W7 (G W8 (G W9 (G (U 3839 O2) (G X0 (G p4 (G O3 (G Q1 (G P9 (G X2 (G Q2 (G O4 (G H8 a4))))))))))))))) nX
lemma q5u:Y gg ck 12 [dw]:=b6 ex (E (B (E (B (E f5))))) q5R (b5 (B (B (E (B (E f5))))) q5S)
lemma q5v:Y gg ck 12 []:=b6 dw (B (E (B (B (B c5))))) q5t (b5 (E (E (B (B (E f5))))) q5u)
lemma Md:N gg ck 12:=i3 q5v
lemma q2x:Y a7 df 14 df:=e2 d9 e3 (B (E (B (B (E f5))))) (X (B (B (B (B (B c6))))) Md)
lemma q2y:N ek (F 3067) 10:=I (E (B (B (B (E f5))))) N8
lemma q2z:Y a7 (F 3067) 14 (F 3067):=e2 d9 e3 (B (B (B (B (E f5))))) q2y
lemma q2A:Y a7 dq 14 dq:=e2 d9 e3 (E (E (E (E (B f5))))) (X (B (B (E (E (B e1))))) F3)
lemma q2B:N kk cs 8:=I (B (E (E (E (B f5))))) y5
lemma q2C:N 44034333248 ch 7:=I (E (B (E (E (B f5))))) K3
lemma Mf:Z uo 7:=a6 (I (B (B (E (E (B f5))))) (V F6))
lemma q2D:Z 60144455168 7:=a6 (I (E (E (B (E (B f5))))) (V Mf))
lemma q2E:N 44023582720 ch 4:=I (B (E (B (E (B f5))))) n1
abbrev Xy:=a2 kl 51543841280 Fx ch
abbrev eN (k:ℕ) (s:O):=!a1 kl 51543841280 9674622016 dr em k true s.ls s.pz s.ws
abbrev sG:List O:=a5 dr em 0x238e4924924921862 9 [] kl Xy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:sG.all (eN 9)=true:=by decide +kernel
lemma X3:N kl ch 9:=b4 (B (B (B (E j3)))) (G Ky (G q2C (G (U 2047 q2D) (G Kz (G La (G q2E (G M0 (G K4 (G i1 (G (U 2047 F9) (G (U 2047 p3) a4))))))))))) lQ
lemma q2F:N mt cs 9:=I (E (B (B (E (B f5))))) X3
lemma Mg:N uz cs 8:=I (B (B (B (E (B f5))))) W5
abbrev Xz:=a2 rd 36507269632 Fy cs
abbrev eO (k:ℕ) (s:O):=!a1 rd 36507269632 9663807723 dr 32 k true s.ls s.pz s.ws
abbrev sH:List O:=a5 dr 32 32 9 [] rd Xz
lemma lR:sH.all (eO 9)=true:=by decide +kernel
lemma q2G:N rd cs 9:=b4 (E (E (E (B j3)))) (G Mg a4) lR
lemma q2H:N rv cs 9:=I (E (E (E (B (B f5))))) X3
abbrev Bu:=a2 a7 ft Fz cs
abbrev eP (k:ℕ) (s:O):=!a1 a7 ft gc ds fo k true s.ls s.pz s.ws
abbrev sI:List O:=[⟨0,Nat.sub 0x924924965 (c8 Bu),Bu⟩]
lemma lS:sI.all (eP 14)=true:=by decide +kernel
lemma q2I:Y a7 cs 14 cs:=t7 (B (E (E (B j3)))) (G q2B (G Me (G q2F (G q2G (G Ko (G q2H a4)))))) lS
lemma q2J:Y a7 (F 3581) 14 (F 3581):=e2 d9 e3 (B (E (E (B (B f5))))) (X (E (B (E (B (B f5))))) N9)
lemma Mh:N uw cl 11:=I (B (B (E (B (B f5))))) G1
lemma q2K:Y a7 (F 3965) 14 (F 3965):=e2 d9 e3 (E (E (B (B (B f5))))) (X (B (E (B (B (B f5))))) Mh)
lemma q2L:N 16357786575 cv 10:=I (E (B (B (B (B f5))))) Kx
abbrev Ya:=a2 rp 6459290116 Ga cv
abbrev eQ (k:ℕ) (s:O):=!a1 rp 6459290116 9898557899 dt 32 k true s.ls s.pz s.ws
abbrev sJ:List O:=a5 dt 32 32 11 [] rp Ya
lemma lT:sJ.all (eQ 11)=true:=by decide +kernel
lemma q2M:N rp cv 11:=b4 (E (B (E (B j3)))) (G q2L a4) lT
lemma q2N:Y a7 cv 14 cv:=e2 d9 e3 (B (B (B (B (B f5))))) q2M
lemma q2O:Y a7 ct 14 ct:=e2 d9 e3 (E (E (E (E (E g2))))) N8
lemma q2P:N en (F 3069) 10:=I (B (E (E (E (E g2))))) N8
lemma q2Q:Y a7 (F 3069) 14 (F 3069):=e2 d9 e3 (E (B (E (E (E g2))))) q2P
lemma q2R:Y a7 dl 14 dl:=e2 d9 e3 (B (B (E (E (E g2))))) (X (E (E (B (E (E g2))))) F3)
lemma q2S:Y a7 cl 14 cl:=e2 d9 e3 (B (E (B (E (E g2))))) Mh
lemma q2T:Y a7 (F 3551) 14 (F 3551):=e2 d9 e3 (E (B (B (E (E g2))))) (X (B (B (B (E (E g2))))) N9)
lemma q30:N 38177487040 cz 10:=I (E (E (E (B (E g2))))) Mi
lemma q31:Y a7 cz 14 cz:=e2 d9 e3 (B (E (E (B (E g2))))) q30
lemma q32:Y a7 da 14 da:=e2 d9 e3 (E (B (E (B (E g2))))) (X (E (B (B (B (E b7))))) G8)
lemma q33:Y a7 cu 14 cu:=e2 d9 e3 (B (B (E (B (E g2))))) X4
lemma q34:N gz (F 3039) 10:=I (E (E (B (B (E g2))))) Ly
lemma q35:Y a7 (F 3039) 14 (F 3039):=e2 d9 e3 (B (E (B (B (E g2))))) q34
lemma q36:N il cy 9:=I (E (B (B (B (E g2))))) X4
lemma q37:Y a7 cy 14 cy:=e2 d9 e3 (B (B (B (B (E g2))))) q36
lemma Mj:N um cp 8:=I (E (E (E (E (B g2))))) P7
lemma O5:N ek cp 9:=I (B (E (E (E (B g2))))) Kn
lemma q38:N kz cp 9:=I (E (B (E (E (B g2))))) O5
lemma q39:N ra cp 9:=I (B (B (E (E (B g2))))) p4
lemma O7:Z kp 5:=a6 (I (E (E (B (E (B g2))))) (V j5))
lemma Ml:Z kx 5:=a6 (I (B (E (B (E (B g2))))) (V P4))
lemma O8:Z iq 6:=a6 (I (E (B (B (E (B g2))))) (V x3))
lemma q3x:Z 5452595205 3:=a6 (I (B (B (B (E (B g2))))) (V m1))
abbrev Yh:=a2 ja rn Gk J
abbrev fA (k:ℕ) (s:O):=!a1 ja rn vx dr er k true s.ls s.pz s.ws
abbrev sT:List O:=a5 dr er 0x8e48618a28a0 8 [] ja Yh
lemma mD:sT.all (fA 8)=true:=by decide +kernel
lemma X7:Z ja 8:=h7 (B (B (E (B j3)))) (G N4 (G O7 (G Ml (G X1 (G O8 (G G3 (G q3x (G Ll a4)))))))) mD
lemma Mw:Z vg 8:=a6 (I (E (E (E (B (B g2))))) (V X7))
abbrev Bv:=a2 a7 ft Gd cp
abbrev eT (k:ℕ) (s:O):=!a1 a7 ft gc ds fh k true s.ls s.pz s.ws
abbrev sM:List O:=[⟨0,Nat.sub 0x25964924924965 (c8 Bv),Bv⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:sM.all (eT 14)=true:=by decide +kernel
lemma q3a:Y a7 cp 14 cp:=t7 (E (E (B (B j3)))) (G Mj (G N7 (G q38 (G q39 (G Jt (G Js (G O5 (G (U 4063 X7) (G (U 4063 Mw) a4))))))))) lW
lemma q3b:Y a7 cr 14 cr:=e2 d9 e3 (B (E (E (B (B g2))))) N9
lemma q3c:N ox cq 8:=I (E (B (E (B (B g2))))) P7
lemma q3d:N kz cq 9:=I (B (B (E (B (B g2))))) p4
lemma q3e:N sd cq 9:=I (E (E (B (B (B g2))))) p4
lemma q3f:N 46892497600 cq 9:=I (B (E (B (B (B g2))))) O3
lemma q3g:N ek cq 9:=I (E (B (B (B (B g2))))) p4
abbrev Bw:=a2 a7 ft Ge cq
abbrev eU (k:ℕ) (s:O):=!a1 a7 ft gc ds fh k true s.ls s.pz s.ws
abbrev sN:List O:=[⟨0,Nat.sub 0x25964924925965 (c8 Bw),Bw⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lX:sN.all (eU 14)=true:=by decide +kernel
lemma q3h:Y a7 cq 14 cq:=t7 (B (E (B (B j3)))) (G x6 (G P7 (G q3c (G q3d (G q3e (G q3f (G q3g (G (U 3967 F2) (G (U 3967 N1) a4))))))))) lX
lemma q3i:Y a7 cj 14 cj:=e2 d9 e3 (B (B (B (B (B g2))))) G8
lemma q3j:Y a7 ck 14 ck:=e2 d9 e3 (E (E (E (E (E g3))))) Md
lemma q3k:N 956534841 cn 8:=I (B (E (E (E (E g3))))) x6
lemma q3l:N 15179328 cn 8:=I (E (B (E (E (E g3))))) x6
lemma Mk:Z wy 10:=a6 (I (B (B (E (E (E g3))))) (V U7))
lemma q4V:N 6555200 cn 4:=I (E (E (B (E (E g3))))) q1
abbrev Bx:=a2 a7 ft Gf cn
abbrev eV (k:ℕ) (s:O):=!a1 a7 ft gc ds er k true s.ls s.pz s.ws
abbrev sO:List O:=[⟨0,Nat.sub 0xa688e4925965 (c8 Bx),Bx⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:sO.all (eV 14)=true:=by decide +kernel
lemma q3m:Y a7 cn 14 cn:=t7 (E (B (B (B j3)))) (G q3k (G Jv (G q3l (G Kj (G Iu (G (U 3071 Mk) (G (U 3071 q3) (G q4V a4)))))))) lY
lemma q3n:Y a7 ch 14 ch:=e2 d9 e3 (B (E (B (E (E g3))))) F3
lemma q3o:Z tc 9:=a6 (I (E (B (B (E (E g3))))) (V G9))
lemma q3p:N 922972215 ci 9:=I (B (B (B (E (E g3))))) Kt
abbrev Yd:=a2 ei fp Gg ci
abbrev eW (k:ℕ) (s:O):=!a1 ei fp gp dt 32 k true s.ls s.pz s.ws
abbrev sP:List O:=a5 dt 32 32 10 [] ei Yd
lemma lZ:sP.all (eW 10)=true:=by decide +kernel
lemma q3q:Y ei ci 10 []:=b2 (B (B (B (B j3)))) (G q3p a4) lZ
abbrev Ye:=a2 ei fp Gh cm
abbrev eX (k:ℕ) (s:O):=!a1 ei fp gp dt 2080 k true s.ls s.pz s.ws
abbrev sQ:List O:=a5 dt 2080 2081 10 [63] ei Ye
lemma mA:sQ.all (eX 10)=true:=by decide +kernel
lemma q3r:Y ei cm 10 [63]:=b2 (E (E (E (E j4)))) (G Lx (G V9 a4)) mA
lemma O6:Z pw 7:=a6 (I (E (E (E (B (E g3))))) (V B4))
lemma X5:N uf ch 4:=I (B (E (E (B (E g3))))) n1
lemma X6:N me ch 7:=I (E (B (E (B (E g3))))) W2
abbrev Zj:=a2 fl js Hn cy
abbrev gD (k:ℕ) (s:O):=!a1 fl js oh dr fu k true s.ls s.pz s.ws
abbrev tV:List O:=a5 dr fu ny 9 [] fl Zj
lemma nG:tV.all (gD 9)=true:=by decide +kernel
lemma q5n:Y fl cy 9 []:=b2 (B (E (E (E j4)))) (G (X (B (B (E (B (B b7))))) M5) (G (U 2015 O6) (G (X (B (B (E (B (B b7))))) t6) (G (X (B (B (E (B (B b7))))) C1) (G (X (B (B (E (B (B b7))))) i2) (G (X (B (B (E (B (B b7))))) O0) (G (X (B (B (E (B (B b7))))) X5) (G (X (B (B (E (B (B b7))))) C2) (G (X (B (B (E (B (B b7))))) F8) (G (U 2015 F4) (G (U 2015 F5) (G (U 2015 F9) (G (X (B (B (E (B (B b7))))) X6) (G (X (E (E (E (B (E c6))))) N7) a4)))))))))))))) nG
abbrev Zv:=a2 fl js Hz db
abbrev gP (k:ℕ) (s:O):=!a1 fl js oh dr fu k true s.ls s.pz s.ws
abbrev uH:List O:=a5 dr fu ny 9 [dw] fl Zv
lemma nS:uH.all (gP 9)=true:=by decide +kernel
lemma q5N:Y fl db 9 [dw]:=b2 (E (B (E (E j4)))) (G (X (B (E (E (B (B c4))))) M5) (G (U 2031 O6) (G (X (B (E (E (B (B c4))))) t6) (G (X (B (E (E (B (B c4))))) C1) (G (X (B (E (E (B (B c4))))) i2) (G (X (B (E (E (B (B c4))))) O0) (G (X (B (E (E (B (B c4))))) X5) (G (X (B (E (E (B (B c4))))) C2) (G (X (B (E (E (B (B c4))))) F8) (G (U 2031 F4) (G (U 2031 F5) (G (U 2031 F9) (G (X (B (E (E (B (B c4))))) X6) (G (X (E (B (E (B (B c4))))) V1) a4)))))))))))))) nS
abbrev Zw:=a2 fl js Ia ch
abbrev gQ (k:ℕ) (s:O):=!a1 fl js oh dr ey k true s.ls s.pz s.ws
abbrev uI:List O:=a5 dr ey xr 9 [dv,dw] fl Zw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nT:uI.all (gQ 9)=true:=by decide +kernel
lemma q5O:Y fl ch 9 [dv,dw]:=b2 (B (B (E (E j4)))) (G M5 (G (U 2047 O6) (G t6 (G C1 (G i2 (G O0 (G X5 (G C2 (G F8 (G (U 2047 F4) (G (U 2047 F5) (G (U 2047 F9) (G X6 a4))))))))))))) nT
lemma q5o:Y fl ch 9 [dw]:=b6 dv (B (E (B (B (E e0))))) q5N (b5 (B (B (E (B (E g3))))) q5O)
lemma q5p:Y fl ch 9 []:=b6 dw (B (E (E (B (E e0))))) q5n (b5 (E (E (B (B (E f5))))) q5o)
lemma q3s:N fl ch 9:=i3 q5p
lemma q3t:N pp cs 9:=I (E (E (B (B (E g3))))) q3s
abbrev Yf:=a2 ei fp Gi cs
abbrev eY (k:ℕ) (s:O):=!a1 ei fp gp dt 2080 k true s.ls s.pz s.ws
abbrev sR:List O:=a5 dt 2080 2080 10 [63,dv] ei Yf
lemma mB:sR.all (eY 10)=true:=by decide +kernel
lemma q3u:Y ei cs 10 [63,dv]:=b2 (E (E (B (E j4)))) (G V8 (G q3t a4)) mB
abbrev Yg:=a2 ei fp Gj cp
abbrev eZ (k:ℕ) (s:O):=!a1 ei fp gp dt 2080 k true s.ls s.pz s.ws
abbrev sS:List O:=a5 dt 2080 2081 10 [63,es,dv] ei Yg
lemma mC:sS.all (eZ 10)=true:=by decide +kernel
lemma q3v:Y ei cp 10 [63,es,dv]:=b2 (B (E (B (E j4)))) (G N7 (G Mb a4)) mC
lemma q3w:Z 889409589 7:=a6 (I (B (E (B (B (E g3))))) (V x7))
lemma O9:Z kv 5:=a6 (I (E (B (B (B (E g3))))) (V P6))
lemma X8:Z li 6:=a6 (I (B (B (B (B (E g3))))) (V x3))
abbrev Zn:=a2 ez ik Hr cj
abbrev gH (k:ℕ) (s:O):=!a1 ez ik mv dr em k true s.ls s.pz s.ws
abbrev tZ:List O:=a5 dr em pe 8 [] ez Zn
lemma nK:tZ.all (gH 8)=true:=by decide +kernel
lemma q5z:Y ez cj 8 []:=b2 (E (B (B (E j4)))) (G (U 4031 O9) (G (U 4031 O7) (G (U 4031 G7) (G (U 4031 B7) (G (U 4031 B6) (G (U 4031 G6) (G (U 4031 O8) (G (U 4031 q0) (G (U 4031 X8) (G (U 4031 t0) (G Ln a4))))))))))) nK
abbrev aC:=a2 ez ik Ig ch
abbrev gW (k:ℕ) (s:O):=!a1 ez ik mv dr em k true s.ls s.pz s.ws
abbrev uO:List O:=a5 dr em pe 8 [dy] ez aC
lemma nZ:uO.all (gW 8)=true:=by decide +kernel
lemma q5V:Y ez ch 8 [dy]:=b2 (B (B (B (E j4)))) (G (U 2047 O9) (G (U 2047 O7) (G (U 2047 G7) (G (U 2047 B7) (G (U 2047 B6) (G (U 2047 G6) (G (U 2047 O8) (G (U 2047 q0) (G (U 2047 X8) (G (U 2047 t0) (G W3 a4))))))))))) nZ
abbrev aD:=a2 ez ik Ih J
abbrev gX (k:ℕ) (s:O):=!a1 ez ik mv dr eo k true s.ls s.pz s.ws
abbrev uQ:List O:=a5 dr eo 0x8e18618a28a28a2 8 [dy,ed] ez aD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:uQ.all (gX 8)=true:=by decide +kernel
lemma q5W:Y ez J 8 [dy,ed]:=b2 (E (E (E (B j4)))) (G (V O9) (G (V O7) (G (V G7) (G (V B7) (G (V B6) (G (V G6) (G (V O8) (G (V q0) (G (V X8) (G (V t0) a4)))))))))) oA
lemma q5A:Y ez J 8 [dy]:=b6 ed (E (E (B (B (E d2))))) q5V (b5 (E (E (E (E (B g3))))) q5W)
lemma q5B:Y ez J 8 []:=b6 dy (E (B (B (E (E d0))))) q5z (b5 (B (E (B (E (B c6))))) q5A)
lemma X9:Z ez 8:=a6 (i3 q5B)
lemma q3y:Z 872628276 5:=a6 (I (B (E (E (E (B g3))))) (V n8))
lemma Y0:Z sl 6:=a6 (I (E (B (E (E (B g3))))) (V x3))
abbrev Yi:=a2 ei fp Gl J
abbrev fB (k:ℕ) (s:O):=!a1 ei fp gp dt em k true s.ls s.pz s.ws
abbrev sU:List O:=a5 dt em pd 10 [63,es,dv,dw] ei Yi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mE:sU.all (fB 10)=true:=by decide +kernel
lemma q3z:Y ei J 10 [63,es,dv,dw]:=b2 (B (E (E (B j4)))) (G (V G9) (G (V q3w) (G (V X7) (G (V X9) (G (V O9) (G (V Ml) (G (V B7) (G (V B6) (G (V G6) (G (V q3y) (G (V Y0) a4))))))))))) mE
lemma q3A:Y ei J 10 [63,es,dv]:=b6 dw (E (E (E (B (B d0))))) q3v (b5 (E (B (E (E (E e5))))) q3z)
lemma q3B:Y ei J 10 [63,dv]:=b6 es (E (E (B (B (B d2))))) q3u (b5 (E (E (B (E (E e5))))) q3A)
lemma q3C:Y ei J 10 [63]:=b6 dv (E (B (E (B (B d0))))) q3r (b5 (E (B (B (E (E e5))))) q3B)
lemma q3D:Y ei J 10 []:=b6 63 (E (B (B (B (E d2))))) q3q (b5 (E (B (E (E (B d8))))) q3C)
lemma Mm:Z ei 10:=a6 (i3 q3D)
lemma q3E:Z md 10:=a6 (I (B (B (E (E (B g3))))) (V Mm))
abbrev Yj:=a2 fj ig Gm ci
abbrev fC (k:ℕ) (s:O):=!a1 fj ig mb dt 2080 k true s.ls s.pz s.ws
abbrev sV:List O:=a5 dt 2080 2081 10 [] fj Yj
lemma mF:sV.all (fC 10)=true:=by decide +kernel
lemma q3F:Y fj ci 10 []:=b2 (E (B (E (B j4)))) (G Y5 (G Kf a4)) mF
abbrev Yk:=a2 fj ig Gn cs
abbrev fD (k:ℕ) (s:O):=!a1 fj ig mb dt 2080 k true s.ls s.pz s.ws
abbrev sW:List O:=a5 dt 2080 2145 10 [63] fj Yk
lemma mG:sW.all (fD 10)=true:=by decide +kernel
lemma q3G:Y fj cs 10 [63]:=b2 (B (B (E (B j4)))) (G Mg (G Y1 a4)) mG
lemma q3H:N gz cl 9:=I (E (E (B (E (B g3))))) Lf
lemma q3I:N la cl 9:=I (B (E (B (E (B g3))))) X3
abbrev Yl:=a2 fj ig Go cl
abbrev fE (k:ℕ) (s:O):=!a1 fj ig mb dt 2080 k true s.ls s.pz s.ws
abbrev sX:List O:=a5 dt 2080 2080 10 [63,es] fj Yl
lemma mH:sX.all (fE 10)=true:=by decide +kernel
lemma q3J:Y fj cl 10 [63,es]:=b2 (E (E (B (B j4)))) (G q3H (G q3I a4)) mH
abbrev Ym:=a2 fj ig Gp cp
abbrev fF (k:ℕ) (s:O):=!a1 fj ig mb dt 2080 k true s.ls s.pz s.ws
abbrev sY:List O:=a5 dt 2080 2081 10 [63,4032,es] fj Ym
lemma mI:sY.all (fF 10)=true:=by decide +kernel
lemma q3K:Y fj cp 10 [63,4032,es]:=b2 (B (E (B (B j4)))) (G Mj (G O5 a4)) mI
lemma q3L:Z gz 9:=a6 (I (E (B (B (E (B g3))))) (V G9))
lemma q3M:Z ow 5:=a6 (I (B (B (B (E (B g3))))) (V n7))
lemma q3N:Z 61203287673 6:=a6 (I (E (E (E (B (B g3))))) (V L7))
abbrev Yn:=a2 fj ig Gq J
abbrev fG (k:ℕ) (s:O):=!a1 fj ig mb dt em k true s.ls s.pz s.ws
abbrev sZ:List O:=a5 dt em pd 10 [63,4032,es,dw] fj Yn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mJ:sZ.all (fG 10)=true:=by decide +kernel
lemma q3O:Y fj J 10 [63,4032,es,dw]:=b2 (E (B (B (B j4)))) (G (V q3L) (G (V Mf) (G (V F7) (G (V x2) (G (V x8) (G (V B3) (G (V q3M) (G (V E2) (G (V j5) (G (V p3) (G (V q3N) a4))))))))))) mJ
lemma q3P:Y fj J 10 [63,4032,es]:=b6 dw (E (E (E (B (B d0))))) q3K (b5 (B (E (E (B (B g3))))) q3O)
lemma q3Q:Y fj J 10 [63,es]:=b6 4032 (E (B (E (E (B d0))))) q3J (b5 (E (B (E (B (B g3))))) q3P)
lemma q3R:Y fj J 10 [63]:=b6 es (E (E (B (B (B d2))))) q3G (b5 (B (B (E (B (B g3))))) q3Q)
lemma q3S:Y fj J 10 []:=b6 63 (E (B (B (B (E d2))))) q3F (b5 (E (B (E (E (B d8))))) q3R)
lemma Mn:Z fj 10:=a6 (i3 q3S)
lemma q3T:Z 64340865083 10:=a6 (I (E (E (B (B (B g3))))) (V Mn))
lemma q3U:Z 249660 7:=a6 (I (B (E (B (B (B g3))))) (V x7))
lemma q3V:Z ra 8:=a6 (I (E (B (B (B (B g3))))) (V M7))
lemma q3W:Z 630610240 7:=a6 (I (B (B (B (B (B g3))))) (V F6))
lemma q3X:Z 357913920 6:=a6 (I (E (E (E (E (E g4))))) (V x0))
abbrev Yo:=a2 jp 558913536 Gr J
abbrev fH (k:ℕ) (s:O):=!a1 jp 558913536 344393024 dr fo k true s.ls s.pz s.ws
abbrev tA:List O:=a5 dr fo vq 8 [] jp Yo
lemma mK:tA.all (fH 8)=true:=by decide +kernel
lemma p5:Z jp 8:=h7 (B (B (B (B j4)))) (G q3W (G x7 (G E5 (G n8 (G q3X (G x0 a4)))))) mK
lemma Mo:Z mt 8:=a6 (I (B (E (E (E (E g4))))) (V p5))
lemma q3Y:Z 1006882620 8:=a6 (I (E (B (E (E (E g4))))) (V p5))
lemma Mp:Z rv 8:=a6 (I (B (B (E (E (E g4))))) (V p5))
lemma q3Z:Z ng 8:=a6 (I (E (E (B (E (E g4))))) (V Mp))
lemma q40:Z la 8:=a6 (I (B (E (B (E (E g4))))) (V Mo))
lemma q41:Z 988524160 8:=a6 (I (E (B (B (E (E g4))))) (V p5))
lemma q42:Z 1022611200 8:=a6 (I (B (B (B (E (E g4))))) (V p5))
lemma q43:Z 62174760960 8:=a6 (I (E (E (E (B (E g4))))) (V p5))
lemma q44:Z kl 8:=a6 (I (B (E (E (B (E g4))))) (V p5))
lemma q45:Z 869219520 8:=a6 (I (E (B (E (B (E g4))))) (V p5))
lemma q46:Z 889412981 8:=a6 (I (B (B (E (B (E g4))))) (V p5))
lemma q47:Z mh 5:=a6 (I (E (E (B (B (E g4))))) (V m2))
lemma q48:Z jk 6:=a6 (I (B (E (B (B (E g4))))) (V x3))
lemma Mq:Z me 6:=a6 (I (E (B (B (B (E g4))))) (V x3))
abbrev Yp:=a2 fl js Gs J
abbrev fI (k:ℕ) (s:O):=!a1 fl js oh dr fo k true s.ls s.pz s.ws
abbrev tB:List O:=a5 dr fo vq 8 [] fl Yp
lemma mL:tB.all (fI 8)=true:=by decide +kernel
lemma y1:Z fl 8:=h7 (E (E (E o9))) (G O6 (G x7 (G q47 (G X1 (G q48 (G Mq a4)))))) mL
lemma q49:Z 64424759100 8:=a6 (I (B (B (B (B (E g4))))) (V y1))
lemma q4a:Z 62292471424 8:=a6 (I (E (E (E (E (B g4))))) (V y1))
lemma q4b:Z 64440487680 8:=a6 (I (B (E (E (E (B g4))))) (V y1))
lemma q4c:Z 55630049280 8:=a6 (I (E (B (E (E (B g4))))) (V y1))
lemma q4d:Z pp 8:=a6 (I (B (B (E (E (B g4))))) (V y1))
lemma q4e:Z 426086400 5:=a6 (I (E (E (B (E (B g4))))) (V n6))
lemma q4f:Z 6657600 5:=a6 (I (B (E (B (E (B g4))))) (V x8))
lemma q4g:Z 14913024 5:=a6 (I (E (B (B (E (B g4))))) (V v7))
lemma Mr:Z wu 6:=a6 (I (B (B (B (E (B g4))))) (V q0))
lemma q4h:Z 956538432 6:=a6 (I (E (E (E (B (B g4))))) (V Mr))
abbrev Yq:=a2 ru 557881856 Gt J
abbrev fJ (k:ℕ) (s:O):=!a1 ru 557881856 413598784 dr er k true s.ls s.pz s.ws
abbrev tC:List O:=a5 dr er 0x8618a28a28a2 8 [] ru Yq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mM:tC.all (fJ 8)=true:=by decide +kernel
lemma Ms:Z ru 8:=h7 (B (E (E o9))) (G q4e (G U3 (G q4f (G q4g (G F5 (G E5 (G Mr (G q4h a4)))))))) mM
lemma Mt:Z wp 8:=a6 (I (B (E (E (B (B g4))))) (V Ms))
lemma q4i:Z 49392315310 8:=a6 (I (E (B (E (B (B g4))))) (V X9))
lemma Mu:Z ux 8:=a6 (I (B (B (E (B (B g4))))) (V N1))
lemma Mv:Z 12250030 8:=a6 (I (E (E (B (B (B g4))))) (V Mu))
lemma q4j:Z te 8:=a6 (I (B (E (B (B (B g4))))) (V Mv))
lemma q4k:Z rf 8:=a6 (I (E (B (B (B (B g4))))) (V F2))
abbrev Yr:=a2 mq 23622382100 Gu J
abbrev fK (k:ℕ) (s:O):=!a1 mq 23622382100 9663743435 ev 2080 k true s.ls s.pz s.ws
abbrev tD:List O:=a5 ev 2080 2080 9 [] mq Yr
lemma mN:tD.all (fK 9)=true:=by decide +kernel
lemma P0:Z mq 9:=h7 (E (B (E o9))) (G F7 (G Mw a4)) mN
lemma q4l:Z 528347167 9:=a6 (I (B (B (B (B (B g4))))) (V P0))
lemma q4m:Z 8255455 9:=a6 (I (E (E (E (E j2)))) (V P0))
lemma q4n:Z 33806217247 9:=a6 (I (B (E (E (E j2)))) (V P0))
lemma q4o:Z 620910949 7:=a6 (I (E (B (E (E j2)))) (V F6))
abbrev Ys:=a2 ob 553678868 Gv J
abbrev fL (k:ℕ) (s:O):=!a1 ob 553678868 369296867 dx 2080 k true s.ls s.pz s.ws
abbrev tE:List O:=a5 dx 2080 2081 9 [] ob Ys
lemma mO:tE.all (fL 9)=true:=by decide +kernel
lemma P1:Z ob 9:=h7 (E (B (B (E o9)))) (G q4o (G S9 a4)) mO
lemma q4p:Z 1005563963 9:=a6 (I (B (B (E (E j2)))) (V P1))
lemma q4q:Z 15711995 9:=a6 (I (E (E (B (E j2)))) (V P1))
lemma q4r:Z 1040445374 9:=a6 (I (B (E (B (E j2)))) (V P1))
lemma q4s:Z 973319866 8:=a6 (I (E (B (B (E j2)))) (V S9))
abbrev Yt:=a2 sy 553695760 Gw J
abbrev fM (k:ℕ) (s:O):=!a1 sy 553695760 436405483 dx 2080 k true s.ls s.pz s.ws
abbrev tF:List O:=a5 dx 2080 2080 9 [] sy Yt
lemma mP:tF.all (fM 9)=true:=by decide +kernel
lemma q4t:Z sy 9:=h7 (B (B (B (E o9)))) (G q4s (G Mt a4)) mP
lemma Y2:Z ul 5:=a6 (I (B (B (B (E j2)))) (V x8))
lemma Mx:Z ur 6:=a6 (I (E (E (E (B j2)))) (V x3))
abbrev Zo:=a2 iu pn Hs cp
abbrev gI (k:ℕ) (s:O):=!a1 iu pn wg ev fq k true s.ls s.pz s.ws
abbrev uA:List O:=a5 ev fq 0x1f8a28a38e0 9 [] iu Zo
lemma nL:uA.all (gI 9)=true:=by decide +kernel
lemma q5C:Y iu cp 9 []:=b2 (E (E (B o9))) (G (U 4063 x2) (G (U 4063 Y2) (G (U 4063 n7) (G (U 4063 G3) (G (U 4063 Y0) (G (U 4063 Mx) (G O5 a4))))))) nL
abbrev Zp:=a2 iu pn Ht J
abbrev gJ (k:ℕ) (s:O):=!a1 iu pn wg ev fo k true s.ls s.pz s.ws
abbrev uB:List O:=a5 ev fo 0x8a28a38e0 9 [dw] iu Zp
lemma nM:uB.all (gJ 9)=true:=by decide +kernel
lemma q5D:Y iu J 9 [dw]:=b2 (E (B (E (B o9)))) (G (V x2) (G (V Y2) (G (V n7) (G (V G3) (G (V Y0) (G (V Mx) a4)))))) nM
lemma q5E:Y iu J 9 []:=b6 dw (E (E (E (B (B d0))))) q5C (b5 (E (E (B (B (E f5))))) q5D)
lemma My:Z iu 9:=a6 (i3 q5E)
lemma q4u:Z 67612434494 9:=a6 (I (B (E (E (B j2)))) (V My))
lemma q4v:Z 6123543 6:=a6 (I (E (B (E (B j2)))) (V G3))
abbrev Yu:=a2 ke vs Gx J
abbrev fN (k:ℕ) (s:O):=!a1 ke vs 8848867 dt fq k true s.ls s.pz s.ws
abbrev tG:List O:=a5 dt fq 0x249628e38e0 9 [] ke Yu
lemma mQ:tG.all (fN 9)=true:=by decide +kernel
lemma Mz:Z ke 9:=h7 (B (B (E (B o9)))) (G E1 (G P6 (G Y2 (G n8 (G q4v (G Y7 (G Lk a4))))))) mQ
lemma q4w:Z 1056694334 9:=a6 (I (B (B (E (B j2)))) (V Mz))
abbrev Yv:=a2 ep gl Gy J
abbrev fO (k:ℕ) (s:O):=!a1 ep gl kr dt 2080 k true s.ls s.pz s.ws
abbrev tH:List O:=a5 dt 2080 2080 9 [] ep Yv
lemma mR:tH.all (fO 9)=true:=by decide +kernel
lemma Na:Z ep 9:=h7 (E (B (B o9))) (G E1 (G x2 a4)) mR
lemma q4x:Z oj 9:=a6 (I (E (E (B (B j2)))) (V Na))
abbrev Yw:=a2 po 56393488384 Gz J
abbrev fP (k:ℕ) (s:O):=!a1 po 56393488384 1418134848 ev 2080 k true s.ls s.pz s.ws
abbrev tI:List O:=a5 ev 2080 2080 9 [] po Yw
lemma mS:tI.all (fP 9)=true:=by decide +kernel
lemma q4y:Z po 9:=h7 (E (B (B (B o9)))) (G p5 (G y1 a4)) mS
lemma q4z:Z 65431392060 9:=a6 (I (B (E (B (B j2)))) (V q4y))
lemma q4B:Z fa 9:=a6 (I (E (B (B (B j2)))) (V G9))
lemma q4C:Z 51266718703 11:=a6 (I (B (B (B (B j2)))) (V U4))
abbrev By:=a2 a7 ft Ha (F 4095)
abbrev fQ (k:ℕ) (s:O):=!a1 a7 ft gc ds ec k true s.ls s.pz s.ws
abbrev S6:List O:=[⟨0,Nat.sub jr (c8 By),By⟩]
abbrev h6:=S6.flatMap (fun s=>q9 a7 ds ec 13 (true,s))
abbrev i0 (q:Bool×O):=!a1 a7 ft gc ds ec 13 q.1 q.2.ls q.2.pz q.2.ws
abbrev J7 (q:Bool×O):=!a1 a7 ft gc ds ec 12 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tl:(h6.take 1).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:((h6.drop 1).take 5).all (i0)=true:=by decide +kernel
abbrev J5:=((h6.drop 6).take 1).flatMap (q9 a7 ds ec 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rq:(J5.take 9).all (J7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:(J5.drop 9).all (J7)=true:=by decide +kernel
lemma Sd:J5.all (J7)=true:=D3 J5 J7 9 Rq Rr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tn:((h6.drop 6).take 1).all (i0)=true:=Z8 a7 ft gc ds ec 10 ((h6.drop 6).take 1) (by decide +kernel) Sd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma To:((h6.drop 7).take 2).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tp:((h6.drop 9).take 3).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:((h6.drop 12).take 1).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tr:((h6.drop 13).take 1).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ts:((h6.drop 14).take 4).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:((h6.drop 18).take 6).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:((h6.drop 24).take 1).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sw:((h6.drop 25).take 1).all (i0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sx:(h6.drop 26).all (i0)=true:=by decide +kernel
lemma Uc:h6.all (i0)=true:=D3 h6 i0 1 Tl (n3 h6 i0 1 5 Tm (n3 h6 i0 6 1 Tn (n3 h6 i0 7 2 To (n3 h6 i0 9 3 Tp (n3 h6 i0 12 1 Tq (n3 h6 i0 13 1 Tr (n3 h6 i0 14 4 Ts (n3 h6 i0 18 6 Tt (n3 h6 i0 24 1 Tu (n3 h6 i0 25 1 Sw Sx))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mT:S6.all (fQ 14)=true:=I1 a7 ft gc ds ec 11 S6 (by decide +kernel) Uc
lemma q4A:Y a7 (F 4095) 14 (F 4095):=t7 (B (B (B (B o9)))) (G (U 4095 q3o) (G (U 4095 O2) (G (U 4095 Mk) (G (U 4095 U7) (G (U 4095 q3E) (G (U 4095 Mm) (G (U 4095 q3T) (G (U 4095 Mn) (G (U 4095 U4) (G (U 4095 q3U) (G (U 4095 F6) (G (U 4095 x7) (G (U 4095 q3V) (G (U 4095 Ka) (G (U 4095 Kp) (G (U 4095 Mo) (G (U 4095 q3Y) (G (U 4095 q3Z) (G (U 4095 q40) (G (U 4095 q41) (G (U 4095 q42) (G (U 4095 q43) (G (U 4095 q44) (G (U 4095 Mp) (G (U 4095 q45) (G (U 4095 q46) (G (U 4095 p5) (G (U 4095 q49) (G (U 4095 q4a) (G (U 4095 q4b) (G (U 4095 q4c) (G (U 4095 q4d) (G (U 4095 y1) (G (U 4095 Mt) (G (U 4095 Ms) (G (U 4095 q4i) (G (U 4095 X9) (G (U 4095 Mv) (G (U 4095 Mu) (G (U 4095 N1) (G (U 4095 q4j) (G (U 4095 q4k) (G (U 4095 F2) (G (U 4095 q4l) (G (U 4095 q4m) (G (U 4095 q4n) (G (U 4095 P0) (G (U 4095 q4p) (G (U 4095 q4q) (G (U 4095 q4r) (G (U 4095 P1) (G (U 4095 q4t) (G (U 4095 q4u) (G (U 4095 My) (G (U 4095 q4w) (G (U 4095 Mz) (G (U 4095 q4x) (G (U 4095 Na) (G (U 4095 q4z) (G (U 4095 T6) (G (U 4095 n8) (G (U 4095 m2) (G (U 4095 P4) (G (U 4095 x4) (G (U 4095 Mq) (G (U 4095 P6) (G (U 4095 q4B) (G (U 4095 q4C) a4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) mT
abbrev Sf:List ℕ:=[3582,3966,4030,3838,3070,2046,4094,3575,3959,4023,3831,3063,2039,4087,3567,3951,4015,3823,3055,2031,4079,3579,3963,4027,3835,3067,2043,4091,3581,3965,4029,3837,3069,2045,4093,3551,3935,3999,3807,3039,2015,4063,3583,3967,4031,3839,3071,2047,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:a3 a7 e4 gc ds 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:(a5 ds 0 0 14 [] a7 (a2 a7 e4 [] J)).all (fun s=>Sf.any (fun m=>s.ws.map T.tt==F m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:Z a7 14:=Ri Si d9 Rg (G q7O (G q7S (G q7T (G q86 (G xX (G yE (G qc (G qw (G qx (G qy (G qz (G q10 (G q11 (G q12 (G q15 (G q1h (G q1U (G q1V (G q1Y (G q1Z (G q23 (G q24 (G q2a (G q2b (G q2x (G q2z (G q2A (G q2I (G q2J (G q2K (G q2N (G q2O (G q2Q (G q2R (G q2S (G q2T (G q31 (G q32 (G q33 (G q35 (G q37 (G q3a (G q3b (G q3h (G q3i (G q3j (G q3m (G q3n (G q4A a4)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev J6:List (Nat×Nat):=[(21,9),(27,33),(3,1),(9,19),(27,25),(15,13),(25,7),(21,31),(1,0),(7,18),(21,24),(13,12),(19,6),(18,30),(13,20),(15,26),(13,8),(12,32),(1,4),(7,22),(9,28),(8,16),(7,10),(6,34),(4,23),(3,29),(2,17),(1,11),(0,35)]
abbrev u0:Nat:=6798138443
lemma Aq:u0≠0/\u0≠a7:=by decide +kernel
lemma Qw:t4 (Bf.map (fun p=>(u0:ℕ).testBit (6*p.1.val+p.2.val)))=u0:=by decide +kernel
lemma Rt:h9 J6 a7=a7:=by decide +kernel
lemma Rf:h9 J6 u0=e4&&&a7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:(B8 a7).image (h9 J6)=B8 a7:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,R9 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6798138443:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,g7 a7 (B8 a7) (d5 r5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Sj i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d5 r5 i=0
      . exact Or.inl hx0
      . by_cases hx1:d5 r5 i=a7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Rm Bi (Nat.le_of_not_lt h))
 have hfin:d5 (D5 C.gates r5) C.output=u0:=by
  rw [← Qw,d5,Ru,List.map_map]
  congr 1;unfold r5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J0 (nu2:=1) (Rv u0 C.gates hF Aq.1 Aq.2 12 r5 (B8 a7) Bi Tc hinv C.output hfin) hs (by rw [Pg];exact hN)
 have moved:=Z9 J6 a7 u0 14 1 (B8 a7) hb
 rw [Rt,Rf,Re] at moved
 exact Rj moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Ty (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6798138443:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124812__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def S0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1,11]⟩,⟨.or,[5,9]⟩,⟨.or,[3,7]⟩,⟨.and,[13,14]⟩,⟨.or,[4,8]⟩,⟨.and,[12,16]⟩,⟨.or,[13,14]⟩,⟨.or,[0,17]⟩,⟨.or,[6,18]⟩,⟨.or,[0,8]⟩,⟨.or,[15,21]⟩,⟨.or,[18,19]⟩,⟨.not,[23]⟩,⟨.and,[20,22]⟩,⟨.or,[24,25]⟩],26⟩
theorem Tx:PEqualNP.MetaComplexity.FanInTwo S0:=by
 intro g hg
 simp only [S0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124812__k15_aux
open PEqualNP.Outside.V_meta_124812__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124812__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6798138443 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6798138443 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨S0, Tx, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Ty C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
