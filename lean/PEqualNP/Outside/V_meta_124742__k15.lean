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
namespace PEqualNP.Outside.V_meta_124742__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f9:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f9 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f9 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f9 k (nu - 1) (insert z av))
def h9:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>h9 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,h9 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,h9 u (un - 1) (insert z av0) av)
def Er (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def m0 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Er bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f3:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (m0 bop uop false s z s'/\f3 nu zs s') \/
   (0 < nu/\m0 bop uop true s z s'/\f3 (nu - 1) zs s')
variable {bop uop goal}
theorem x4 {k nu1 nu2:ℕ} {av:Finset α} (h:f9 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f9 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem F7 {k n nu1 nu2:ℕ} {av:Finset α} (h:f9 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f9 bop uop goal n nu2 av:=by
 have h1:f9 bop uop goal k nu2 av:=x4 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem B0 {k nu:ℕ} {av1 av2:Finset α} (h:f9 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f9 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem S8 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:h9 bop uop u un av0 av1) (hsub:av2 ⊆ av1):h9 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Dq {u un m mn:ℕ} {av0 av:Finset α}
  (hr:h9 bop uop u un av0 av) (hb:f9 bop uop goal m mn av) :
  f9 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using x4 (B0 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem Dd {u un:ℕ} {av0 av:Finset α} (h:h9 bop uop u un av0 av) :
 h9 bop uop (u+1) un av0 av:=Or.inl h
theorem Df {u un:ℕ} {av0 av:Finset α} (h:h9 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  h9 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Dg {u un:ℕ} {av0 av:Finset α} (h:h9 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  h9 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Db {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:h9 bop uop u un av0 s) (hs:m0 bop uop isU s z s') :
  h9 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using S8 (Df hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using S8 (Dg hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Dc {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f3 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  f3 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem Dn {k nu:ℕ} {av:Finset α} (h:f9 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,f3 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,Dc htr (by omega)⟩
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
theorem Cw {nu:ℕ} {zs:List α} {s:Finset α} (h:f3 bop uop goal nu zs s) :
  f9 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,B0 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,B0 hb hsub⟩)
theorem m5 {nu:ℕ} {zs:List α} {s:Finset α} (h:f3 bop uop goal nu zs s) :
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
theorem Ws (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f3 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Wt (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:f3 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem T0 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f3 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=m5 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=m5 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def F5 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Er bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i2:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (F5 bop uop false ls s z s'/\i2 nu z zs s') \/
   (0 < nu/\F5 bop uop true ls s z s'/\i2 (nu - 1) z zs s')
variable {bop uop goal}
theorem j4 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i2 bop uop goal nu ls zs s) :
  f3 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Wz {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:i2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  i2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m5 (j4 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m5 (j4 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Xz {isU1 isU2:Bool} {s0 s1 d8:Finset ℕ} {z1 z2:ℕ}
  (h1:m0 bop uop isU1 s0 z1 s1) (h2:m0 bop uop isU2 s1 z2 d8)
  (hnot:¬ F5 bop uop isU2 z1 s1 z2 d8) :
  (∃ s' ⊆ s0,m0 bop uop isU1 s' z1 d8) \/
  (z2 < z1/\∃ sm,m0 bop uop isU2 s0 z2 sm/\m0 bop uop isU1 sm z1 d8):=by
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
def B9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\B9 xs ys)
 | _,_=>False
lemma Wy (pfx:List ℕ) {xs ys:List ℕ} (h:B9 xs ys) :
  B9 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Yj:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ B9 ys xs:=by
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
def m9 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (m0 bop uop false s0 z sm/\m9 bop uop un zs sm s) \/
   (0 < un/\m0 bop uop true s0 z sm/\m9 bop uop (un - 1) zs sm s)
lemma Xj {u1 u2:ℕ} {p q:List ℕ} {s0 s1 d8:Finset ℕ}
  (h1:m9 bop uop u1 p s0 s1) (h2:m9 bop uop u2 q s1 d8) :
  m9 bop uop (u1+u2) (p++q) s0 d8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Ya {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 d8:Finset ℕ} {z:ℕ}
  (h1:m9 bop uop un p s0 s1) (h2:m0 bop uop isU s1 z d8) :
  m9 bop uop (un+isU.toNat) (p++[z]) s0 d8:=by
 apply Xj h1
 cases isU with
 | false=>exact ⟨d8,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨d8,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Wm {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:m9 bop uop u1 p s0 s1) (h2:f3 bop uop goal u2 q s1) :
  f3 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Wv {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:m9 bop uop un p s0 s) :
  h9 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 d8:Finset ℕ),
   h9 bop uop u un0 av0 s1->m9 bop uop un1 p s1 d8 ->
   h9 bop uop (u+p.length) (un0+un1) av0 d8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 d8 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 d8 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Db hr hst
     have res:=ih (u+1) un0 un1 sm d8 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Db hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm d8 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Wo:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  m9 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\m9 bop uop u_prev L s_cur s_prev/\m0 bop uop isU1 s_prev z1 s:=by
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
lemma Xh {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f3 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,f3 bop uop goal nu_tot ys s')->¬ B9 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   m9 bop uop un_pfx pfx s0 s ->
   f3 bop uop goal nu_sfx sfx s ->
   i2 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    m0 bop uop isU2 s z2 s_next ->
    f3 bop uop goal nu_tl sfx s_next ->
    F5 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    i2 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:F5 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Wo prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Xz hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:h9 bop uop prev_rev.reverse.length u_prev av0 s' :=
        S8 (Wv hs0 hr_prev) hs'sub
       have htr_short:f3 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f9 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Cw htr_short
       have hb_all:f9 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        x4 (Dq hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Dn hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_tail:f3 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:f3 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨hst_b,by simpa using htr_tl⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_b,by simpa using htr_tl⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨hst_a,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_a,by simpa using h1⟩⟩
       have htr_ys:f3 bop uop goal nu_tot ys s0 :=
        Dc (Wm hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:B9 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Wy prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':m9 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Ya hreach hst2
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
theorem Yc {k nu:ℕ} {av0:Finset ℕ} (h:f9 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,i2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Dn h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f3 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f3 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f3 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Yj t (fun xs=>∃ s ⊆ av0,f3 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Xh hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Zr {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Zy {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem u6 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Zr L f c h1 h2
theorem j3 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Zy L f s c h1 h2
theorem a2 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Zt {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem K2 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Eh {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma f2 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e7 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma o7 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e8 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c1 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma L1 (x l:ℕ):c1 x l=(x/64^l) % 64:=by
 unfold c1
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma m7 (x:ℕ):c1 x 0=x % 64:=by rw [L1];simp
lemma m6 (x l:ℕ):c1 x (l+1)=c1 (x/64) l:=by
 rw [L1,L1,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma v0 (x y l:ℕ):c1 (x&&&y) l=c1 x l&&&c1 y l:=by
 unfold c1
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma F8 (x y l:ℕ):c1 (x|||y) l=c1 x l|||c1 y l:=by
 unfold c1
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Da:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c1 x l+c1 y l < 64) ->
  x+y < 64^L/\∀ l < L,c1 (x+y) l=c1 x l+c1 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [m7] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c1 (x/64) l+c1 (y/64) l < 64:=fun l hl=>by
   simpa [m6] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m7,m7,m7,hmod]
    | succ l=>rw [m6,m6,m6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma j1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c1 y l ≤ c1 x l) ->
  x - y < 64^L/\∀ l < L,c1 (x - y) l=c1 x l - c1 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [m7] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c1 (y/64) l ≤ c1 (x/64) l:=fun l hl=>by
   simpa [m6] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c1 b l ≤ c1 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [m7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m7,m7,m7,hmod]
  | succ l=>rw [m6,m6,m6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def g6 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g6 K rest
lemma u8:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32 ≤ c1 x l):=by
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
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [m7];exact h0
    | succ l=>rw [m6];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma K3 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  g6 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,c1 (g6 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [g6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold g6
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [m7];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m6]
     have hdiv:((32+K - p.2)+64*g6 K rest)/64=g6 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma E9 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma U7 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma U2 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Yp {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Xs {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Yb {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Yq {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ys {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma x5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def d0 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f6 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ef (M a b:ℕ):d0 M a b=d0 M b a:=by
 simp [d0,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma m8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma n5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma F6 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma v2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Dh {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f6 M' av (a&&&M')) (hb:f6 M' av (b&&&M'))
  (hz:z ∈ d0 M a b) :
  f6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d0 M' a' b'):=by
 simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [m8] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,m8];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [n5] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,v2 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,v2 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Di {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f6 M' av (a&&&M')) (hz:z ∈ d5 M a) :
  f6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d5 M' a'):=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [F6 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d4 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma o3 (M' w:ℕ):d4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d4;simp
theorem Cv {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f3 (d0 M) (d5 M) target nu zs s ->
   (∀ w ∈ s,f6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d4 M' w=true)).card ≤ zs.length /\
    f9 (d0 M') (d5 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d4 M' target=false:=by
   cases h:d4 M' target
   . rfl
   . rcases (o3 M' target).mp h with h0 | h1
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
    have hcard_s:(s.filter (fun w=>d4 M' w=true)).card ≤
      (rest.filter (fun w=>d4 M' w=true)).card +
      (if d4 M' a=true then 1 else 0)+(if d4 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d4 M' w=true))
      (rest.filter (fun w=>d4 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d4 M' w=true)).card ≤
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
     rw [o3] at hfa hfb ⊢
     simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [m8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [n5]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d4 M' a=true\/d4 M' b=true\/d4 M' z=true
    . have hz_in:f6 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (o3 M' a).mp hfa with h0 | h1
         . simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m8,h0];left;simp
           . rw [n5,h0,Nat.zero_or];exact hb_inv
         . simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [n5,h1,Nat.or_comm,v2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (o3 M' b).mp hfb with h0 | h1
         . simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m8,h0];left;simp
           . rw [n5,h0,Nat.or_zero];exact ha_inv
         . simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m8,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [n5,h1,v2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (o3 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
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
      rcases Dh av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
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
    have hflat_eq:d4 M' z=d4 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,o3,o3,F6 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d4 M' w=true)).card ≤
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
    . have hz_in:f6 M' av (z&&&M'):=by
       rcases (o3 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,x4 hb' (by omega)⟩
    . rcases Di hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,x4 hb' (by omega)⟩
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
def p8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*p8 l
theorem T9 (l:List Bool) (i:ℕ):(p8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [p8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [p8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [p8];cases b
   . simp
   . simp;omega
lemma M5 (w p:ℕ):Nat.beq (Nat.land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def m3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)) pairs
def m2 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)) pairs
lemma iD (pairs:List (ℕ×ℕ)) (w:ℕ):m3 pairs w=p8 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (m3 tl w))) (Nat.mul 2 (m3 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)=_
  rw [M5,ih,List.map_cons,p8];cases w.testBit pq.1 <;> simp
lemma iC (pairs:List (ℕ×ℕ)) (w:ℕ):m2 pairs w=p8 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (m2 tl w))) (Nat.mul 2 (m2 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)=_
  rw [M5,ih,List.map_cons,p8];cases w.testBit pq.2 <;> simp
lemma Dr {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma n4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [iD,T9,Dr]
lemma n3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m2 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [iC,T9,Dr]
lemma aK (pairs:List (ℕ×ℕ)) (a b:ℕ):m3 pairs (a&&&b)=m3 pairs a&&&m3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,n4,n4,n4]
 split_ifs <;> simp
lemma bN (pairs:List (ℕ×ℕ)) (a b:ℕ):m3 pairs (a|||b)=m3 pairs a|||m3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,n4,n4,n4]
 split_ifs <;> simp
lemma aE (pairs:List (ℕ×ℕ)) (a b:ℕ):m2 pairs (a&&&b)=m2 pairs a&&&m2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,n3,n3,n3]
 split_ifs <;> simp
lemma aY (pairs:List (ℕ×ℕ)) (a b:ℕ):m2 pairs (a|||b)=m2 pairs a|||m2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,n3,n3,n3]
 split_ifs <;> simp
lemma aL {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  m3 pairs (M^^^a)=(2^pairs.length - 1)^^^m3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,n4,n4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma aG {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  m2 pairs (M^^^a)=(2^pairs.length - 1)^^^m2 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,n3,n3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def F9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def U3 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def o5 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>U3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!U3 (p,q)).map fun q=>(p,q))
lemma T3 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ o5 M target cells<->pq ∈ F9 M target cells:=by
 simp only [o5,F9,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:U3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma T7 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ o5 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [T3] at hpq
 simp only [F9,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure J where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure e6 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
section FastEval
def b3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def u5 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem g4 (n:ℕ) (f:ℕ->Bool):b3 n f=f n:=by cases n <;> rfl
theorem M0 {α:Type} (n:ℕ) (f:ℕ->α):u5 n f=f n:=by cases n <;> rfl
def e5 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem i4 (x y:Bool):e5 x y=(x||y):=by cases x <;> rfl
def f7 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Nat.beq ls 0)
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  (Nat.ble s ls)
def n9 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Nat.beq ls 0)
   true (Nat.beq a ls))
  (Nat.ble s ls)
theorem x8 (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):f7 ls a b s=true:=by
 unfold f7;simp only [e8]
 rcases h with rfl | h | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> cases Nat.beq b 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . subst h;cases Nat.ble s ls <;> cases Nat.beq a ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
theorem Zw (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):n9 ls a s=true:=by
 unfold n9;simp only [e8]
 rcases h with rfl | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
lemma h7 {x y:ℕ} (h:x≠y):Nat.beq x y=false:=by
 cases hx:Nat.beq x y
 . rfl
 . exact absurd (Nat.beq_eq.mp hx) h
lemma r7 {x y:ℕ} (h:y < x):Nat.ble x y=false:=by
 cases hx:Nat.ble x y
 . rfl
 . exact absurd (Nat.le_of_ble_eq_true hx) (Nat.not_le_of_gt h)
lemma T8 {x y:ℕ} (h:Nat.ble x y=false):y < x:=by
 cases Nat.lt_or_ge y x with
 | inl hlt=>exact hlt
 | inr hle=>exfalso;have:=Nat.ble_eq_true_of_le hle;simp [this] at h
lemma v4 {ls a b s:ℕ} (h:ls=0\/a=ls):f7 ls a b s=true:=by
 rcases h with rfl | h
 . exact x8 0 a b s (Or.inl rfl)
 . exact x8 ls a b s (Or.inr (Or.inl h.symm))
lemma Yw {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hale:a ≤ ls) (hb:b≠ls) :
  f7 ls a b (Nat.land a b)=false:=by
 unfold f7;simp only [e8]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (f2 a b ▸ Nat.and_le_left) hale)
 rw [hle,h7 ha,h7 hb,h7 hls];rfl
lemma Ea {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  f7 ls a b (Nat.lor a b)=!(Nat.ble (Nat.lor a b) ls):=by
 unfold f7;simp only [e8]
 rw [h7 ha,h7 hb,h7 hls];cases Nat.ble (Nat.lor a b) ls <;> rfl
lemma Zf {ls a b:ℕ} (halt:ls < a):f7 ls a b (Nat.lor a b)=true :=
 x8 ls a b (Nat.lor a b) (Or.inr (Or.inr (Or.inr (Nat.lt_of_lt_of_le halt (e7 a b ▸ Nat.left_le_or)))))
lemma Yf {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) (hble:b ≤ ls) :
  f7 ls a b (Nat.land a b)=false:=by
 unfold f7;simp only [e8]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (f2 a b ▸ Nat.and_le_right) hble)
 rw [hle,h7 ha,h7 hb,h7 hls];rfl
lemma Dp {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  f7 ls a b (Nat.land a b)=!(Nat.ble (Nat.land a b) ls):=by
 unfold f7;simp only [e8]
 rw [h7 ha,h7 hb,h7 hls];cases Nat.ble (Nat.land a b) ls <;> rfl
lemma q7 (a b:Bool):(if a=true then true else b)=(a||b):=by cases a <;> rfl
lemma x7 (a b c:Bool):(if a=true then true else if b=true then true else c)=(a||b||c):=by
 cases a <;> cases b <;> rfl
lemma L3 {ls:ℕ} {a b:J} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls)
  (h0:f7 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:f7 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:f7 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false)
  (hk1:f7 ls a.tt b.tt (Nat.lor a.tt b.tt)=false->k1=false) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) r true (Bool.rec (motive:=fun _=>Bool) f1 false (Nat.ble (Nat.lor a.tt b.tt) ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true f0)
   (Nat.beq b.tt ls)=(k0||k1||r):=by
 simp only [e8]
 by_cases hbl:b.tt=ls
 . rw [Nat.beq_eq.mpr hbl,h0 (x8 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm)))),
     h1 (x8 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))]
   simp only [↓reduceIte];exact x7 k0 k1 r
 . rw [h7 hbl,hk0 (Yw hls ha hale hbl)]
   simp only [Bool.false_eq_true,↓reduceIte,Bool.false_or]
   cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
   . rw [h1 (by rw [Ea hls ha hbl,hble];rfl)];simp only [Bool.false_eq_true,↓reduceIte];exact q7 k1 r
   . rw [hk1 (by rw [Ea hls ha hbl,hble];rfl)];simp
lemma L2 {ls:ℕ} {a b:J} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (halt:ls < a.tt)
  (h0:f7 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:f7 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:f7 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false) :
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) f0 false (Nat.ble (Nat.land a.tt b.tt) ls))
    (Bool.rec (motive:=fun _=>Bool) false f0 (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=(k0||k1||r):=by
 have hane:a.tt≠ls:=by omega
 simp only [e8];rw [h1 (Zf halt)]
 have hc:(if Nat.ble b.tt ls=true then if Nat.beq b.tt ls=true then f0 else false
   else if Nat.ble (Nat.land a.tt b.tt) ls=true then false else f0)=k0:=by
  cases hbleb:Nat.ble b.tt ls
  . have hbne:b.tt≠ls:=by have:=T8 hbleb;omega
    simp only [Bool.false_eq_true,↓reduceIte]
    cases hbleab:Nat.ble (Nat.land a.tt b.tt) ls
    . simp only [Bool.false_eq_true,↓reduceIte];exact h0 (by rw [Dp hls hane hbne,hbleab];rfl)
    . simp only [↓reduceIte];exact (hk0 (by rw [Dp hls hane hbne,hbleab];rfl)).symm
  . simp only [↓reduceIte]
    by_cases hbl:b.tt=ls
    . rw [Nat.beq_eq.mpr hbl];simp only [↓reduceIte];exact h0 (x8 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))
    . rw [h7 hbl];simp only [Bool.false_eq_true,↓reduceIte];exact (hk0 (Yf hls hane hbl (Nat.le_of_ble_eq_true hbleb))).symm
 rw [hc];exact x7 k0 k1 r
lemma K5 {ls:ℕ} {a:J} {gG gL gF k r:Bool}
  (hG:ls < a.tt->gG=k) (hF:a.tt=ls->gF=k) (hL:a.tt≠ls->a.tt ≤ ls->gL=k) :
  Bool.rec (motive:=fun _=>Bool) r true
   (Bool.rec (motive:=fun _=>Bool) gG
    (Bool.rec (motive:=fun _=>Bool) gL gF (Nat.beq a.tt ls))
    (Nat.ble a.tt ls))=(k||r):=by
 simp only [e8]
 have hi:(if Nat.ble a.tt ls=true then if Nat.beq a.tt ls=true then gF else gL else gG)=k:=by
  cases hble:Nat.ble a.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte];exact hG (T8 hble)
  . simp only [↓reduceIte]
    by_cases he:a.tt=ls
    . rw [Nat.beq_eq.mpr he];simp only [↓reduceIte];exact hF he
    . rw [h7 he];simp only [Bool.false_eq_true,↓reduceIte];exact hL he (Nat.le_of_ble_eq_true hble)
 rw [hi];exact q7 k r
def c9 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c9 d w) ih) ws
theorem v5 (d:Bool):b8 d []=0:=rfl
theorem i1 (d:Bool) (w:J) (ws:List J):b8 d (w::ws)=(c9 d w)|||b8 d ws:=rfl
theorem x6 (d:Bool) (l1 l2:List J):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [v5]
 | cons x xs ih=>simp [i1,ih,Nat.or_assoc]
theorem q5 (d:Bool) (ws:List J) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(c9 d w).testBit r):=by
 induction ws with
 | nil=>simp [v5]
 | cons w ws ih=>simp [i1,ih]
theorem Dt (d:Bool) (l:List J):b8 d l.reverse=b8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih =>
  rw [List.reverse_cons,x6,ih,i1,i1,v5,Nat.or_zero,Nat.or_comm]
def e4 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def y0 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem p4 (ws:List J):e4 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (e4 ws)=w.s0|||b8 false ws;rw [ih,e7]
theorem L6 (ws:List J):y0 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (y0 ws)=w.s1|||b8 true ws;rw [ih,e7]
def B1 (m60:ℕ) (ws:List J):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   u5 (Nat.land w.hi w.s1) (fun wA =>
   u5 (y0 tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.lor r0 w.s0) (fun r1 =>
      b3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e5
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def p6 (m60:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool) (B1 m60 ws 0 0) true (Nat.beq (e4 ws) m60)
def W3 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem bO (z:ℕ) (ws:List J):W3 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (W3 z xs) true (Nat.beq z x.tt)=_
  rw [e8,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g3 (cell z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (W3 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem Ds {cell z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map J.tt) :
  g3 cell z ws=true:=by
 unfold g3;simp only [e8,bO]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def i3 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem x9 (xs:List J):∀ acc k,i3 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change i3 xs (x::acc) k=_;rw [ih];simp
def n7 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Eb (target:ℕ) (ws:List J):n7 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [n7];rfl
  | cons _ _=>simp [n7]
def o6 (nb:Bool) (target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e5 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def r5 (nb:Bool) (cell target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b3 (Nat.land a.tt b.tt) fun ab =>
     b3 (Nat.lor a.tt b.tt) fun aob =>
      e5 (Nat.beq a.tt target)
      (e5 (Nat.beq b.tt target)
      (e5 (Nat.beq ab target)
      (e5 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (e5 (Nat.beq ab ngoal)
        (e5 (Nat.beq aob ngoal)
         (b3 (Nat.xor cell a.tt) fun na =>
         b3 (Nat.xor cell b.tt) fun nbw =>
          e5 (Nat.beq (Nat.land na b.tt) target)
          (e5 (Nat.beq (Nat.lor na b.tt) target)
          (e5 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun ab =>
      b3 (Nat.lor a.tt b.tt) fun aob =>
       e5 (Nat.beq a.tt target)
       (e5 (Nat.beq b.tt target)
       (e5 (Nat.beq c.tt target)
       (e5 (Nat.beq (Nat.land ab c.tt) target)
       (e5 (Nat.beq (Nat.lor aob c.tt) target)
       (e5 (Nat.beq (Nat.lor ab c.tt) target)
       (e5 (Nat.beq (Nat.land aob c.tt) target)
       (e5 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (e5 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (e5 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def y2 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem bM (ws:List J):y2 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change y2 _+1=_+1;rw [ih]
def C1 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=C1 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,d8::_=>Nat.lor (c9 d w2) d8::rest
  | _,[]=>[0]
def Ph (m60:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (i3 mid post fun m=>i3 pre m fun r =>
     next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (e4 post)) zs0) m60)
def j0 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ph m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def w1 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def C5 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j0 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def G9 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j0 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b3 (Nat.land a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def R1 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool)
      (G9 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (C5 cell m60 guard ls pz next ws a pre rest [] preCut)
       (w1 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (w1 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Pf (m60 guard:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.lor (Nat.lor pmCut (y0 post)) zs1) fun baseZ =>
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.land zlo zs1) fun zs0 =>
     i3 mid post fun m=>i3 pre m fun r =>
      Bool.rec (motive:=fun _=>Bool) false (next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
       (p6 m60 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r)))
    (Nat.beq baseZ m60))
  (e5
   (b3 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (b3 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i3 mid post fun m=>i3 pre m fun r=>next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e4 pre) (e4 mid)) (e4 post)) (Nat.lor zs0 a.s0)) m60))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
   (b3 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (b3 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i3 mid post fun m=>i3 pre m fun r=>next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e4 pre) (e4 mid)) (e4 post)) (Nat.lor zs0 b.s0)) m60))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard)))
def i8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Pf m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def C3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def G7 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b3 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Cb (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (G7 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (C3 cell m60 guard ls pz next ws a pre rest [] preCut)
       (v8 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (v8 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Pe (m60 guard:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.lor (Nat.lor pmCut (y0 post)) zs1) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   b3 (Nat.land zlo zs1) fun zs0 =>
    i3 mid post fun m=>i3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e5
   (b3 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pza (nw::a::r)) (p6 m60 (nw::a::r)))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e5
   (b3 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pzb (nw::b::r)) (p6 m60 (nw::b::r)))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (b3 (Nat.land zlo zs1) fun zs0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (i3 mid post fun m=>i3 pre m fun r=>next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e4 pre) (e4 mid)) (e4 post)) (Nat.lor zs0 (Nat.lor a.s0 b.s0))) m60))
     (Nat.beq (Nat.land pzab guard) guard))))
def i7 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Pe m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v7 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def C2 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def G6 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b3 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Ca (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (G6 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (C2 cell m60 guard ls pz next ws a pre rest [] preCut)
       (v7 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (v7 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Pg (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.lor (Nat.lor pmCut (y0 post)) zs1) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   b3 (Nat.land zlo zs1) fun zs0 =>
    i3 mid post fun m=>i3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e5
   (b3 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e5
   (b3 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzb (nw::b::r))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r))
      (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (p6 m60 (nw::a::b::r)))
      (Nat.beq (Nat.succ (Nat.succ sz)) maxNext))
     (Nat.beq (Nat.land pzab guard) guard))))
def i9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Pg m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def C4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def G8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b3 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Cc (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (G8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (C4 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
       (v9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (v9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Ed (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
 b3 (Nat.lor (Nat.lor pmCut (e4 post)) zs0) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   i3 mid post fun m=>i3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Ee (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ed m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def B3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Ee cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (f7 ls a.tt b.tt tt)
def K8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (B3 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (B3 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def U0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (K8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def h5 (pre mid post:List J):List J:=pre.reverse++(mid.reverse++post)
lemma Dz (pre mid post:List J) :
  b8 false (h5 pre mid post)=Nat.lor (Nat.lor (e4 pre) (e4 mid)) (e4 post):=by
 unfold h5
 rw [x6,x6,Dt,Dt,← p4,← p4,← p4,e7,e7,Nat.or_assoc]
lemma Dj (nw a:J) (pre mid post:List J) :
  b8 false (nw::a::h5 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e4 pre) (e4 mid)) (e4 post)) (Nat.lor nw.s0 a.s0):=by
 rw [i1,i1,Dz]
 change (nw.s0|||(a.s0|||((e4 pre|||e4 mid)|||e4 post))) =
  (((e4 pre|||e4 mid)|||e4 post)|||(nw.s0|||a.s0))
 rw [← Nat.or_assoc,Nat.or_comm]
lemma De (nw a b:J) (pre mid post:List J) :
  b8 false (nw::a::b::h5 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e4 pre) (e4 mid)) (e4 post)) (Nat.lor nw.s0 (Nat.lor a.s0 b.s0)):=by
 rw [i1,i1,i1,Dz]
 change (nw.s0|||(a.s0|||(b.s0|||((e4 pre|||e4 mid)|||e4 post)))) =
  (((e4 pre|||e4 mid)|||e4 post)|||(nw.s0|||(a.s0|||b.s0)))
 rw [← Nat.or_assoc,← Nat.or_assoc,Nat.or_comm];simp only [Nat.or_assoc]
def p7 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List e6 :=
 if chkT then (if Nat.beq (b8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if p6 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def h6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool):List e6 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !f7 ls a.tt b.tt tt then [] else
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
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b8 d post)) (if d then zs1 else zs0)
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
def f4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (pre:List J) :
  List J->List J->ℕ->List e6
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c9 d b
  let r:=h5 pre mid post
  h6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  h6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  f4 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List e6
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c9 d a
  f4 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g2 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma p9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma o2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool)
  (hpf:f7 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=false)
  (f:e6->Bool) :
  (h6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr).any f=false:=by
 unfold h6;simp only [hpf,Bool.not_false,↓reduceIte,List.any_nil]
lemma Yd (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool) (hgt:maxNext+1 < sz) :
  h6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr=[]:=by
 unfold h6
 have h0:Nat.ble (Nat.sub sz 1) maxNext=false:=r7 (show maxNext < sz - 1 by omega)
 have h1:Nat.ble sz maxNext=false:=r7 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=r7 (show maxNext < sz+1 by omega)
 cases isOr <;> simp only [h0,h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil] <;>
 . split
   . rfl
   . split
     . rfl
     . split <;> rfl
lemma Xl (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a:J) (sa:ℕ) (pre:List J) (hgt:maxNext+1 < sz) :
  ∀ rem mid pmCut,f4 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih=>intro mid pmCut;simp [f4,Yd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
lemma Xm (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (hgt:maxNext+1 < sz) :
  ∀ rem pre preCut,g2 cell m60 guard d maxNext sz ls pz ws rem pre preCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih=>intro pre preCut;simp [g2,Xl _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem B8 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hp:f7 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  j0 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (h5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold j0 Ph h6 h5
 simp only [g4,e8,x9,p4,p7,Bool.false_and,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext+1 - 1 ≤ maxNext by omega)
 have hble1:Nat.ble (Nat.succ maxNext) maxNext=false:=r7 (show maxNext < maxNext+1 by omega)
 have hble2:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext=false:=r7 (show maxNext < maxNext+2 by omega)
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,Bool.true_and,Bool.false_and,List.append_nil]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Eo (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,w1 cell m60 guard pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=B8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (v4 hf)
  have h1:=B8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (v4 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (w1 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (b3 (Nat.land a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c9,List.any_append,e8,g4,ih,h0,h1]
  exact x7 _ _ _
theorem aX (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,C5 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C5 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j0 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C5 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (b3 (Nat.lor a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (b3 (Nat.land a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L3 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using B8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aT (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,G9 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G9 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b3 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j0 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b3 (Nat.land a.tt b.tt) fun tt=>j0 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L2 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using B8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Es (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut,R1 cell m60 guard ls pz next ws rem pre preCut =
   (g2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold R1
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true (w1 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s0)) true (w1 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e8,Eo cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g2,c9,List.any_append]
    exact q7 _ _
 . rw [h7 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (G9 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C5 cell m60 guard ls pz next ws a pre rest [] preCut) (w1 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (G9 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C5 cell m60 guard ls pz next ws a pre rest [] preCut) (w1 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g2,c9,List.any_append,ih]
    exact K5
     (fun h=>aT cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Eo cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>aX cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem B6 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hp:f7 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i8 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h6 cell m60 guard true maxNext maxNext ls pz ws a b a.s1 b.s1 pmCut (h5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i8 Pf h6
 have hble0:Nat.ble (Nat.sub maxNext 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext - 1 ≤ maxNext by omega)
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=r7 (show maxNext < maxNext+1 by omega)
 have hbeq0:Nat.beq maxNext maxNext=true:=Nat.beq_eq.mpr rfl
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g4,e8,x9,i4,L6,p7,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,Bool.true_and,Bool.false_and,List.append_nil]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h5 pre mid post:=rfl
       simp only [hr,Dj]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h5 pre mid post:=rfl
       simp only [hr,Dj]
theorem Em (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v8 cell m60 guard pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=B6 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (v4 hf)
  have h1:=B6 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (v4 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v8 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (b3 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c9,List.any_append,e8,g4,ih,h0,h1]
  exact x7 _ _ _
theorem aV (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,C3 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (b3 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (b3 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L3 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B6 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using B6 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aR (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,G7 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G7 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b3 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b3 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L2 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B6 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using B6 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem bS (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut,Cb cell m60 guard ls pz next ws rem pre preCut =
   (g2 cell m60 guard true maxNext maxNext ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Cb
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (v8 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (v8 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e8,Em cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g2,c9,List.any_append]
    exact q7 _ _
 . rw [h7 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (G7 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C3 cell m60 guard ls pz next ws a pre rest [] preCut) (v8 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (G7 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C3 cell m60 guard ls pz next ws a pre rest [] preCut) (v8 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g2,c9,List.any_append,ih]
    exact K5
     (fun h=>aR cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Em cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>aV cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem B5 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (sz:ℕ) (hsz:Nat.succ sz=maxNext)
  (hp:f7 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i7 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (h5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i7 Pe h6
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=h7 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=true:=Nat.beq_eq.mpr hsz
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g4,e8,x9,i4,L6,p7,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h5 pre mid post:=rfl
       simp only [hr,De]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h5 pre mid post:=rfl
       simp only [hr,De]
theorem El (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v7 cell m60 guard pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=B5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz (v4 hf)
  have h1:=B5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz (v4 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v7 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (b3 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c9,List.any_append,e8,g4,ih,h0,h1]
  exact x7 _ _ _
theorem aU (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,C2 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (b3 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (b3 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L3 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using B5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aQ (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,G6 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G6 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b3 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b3 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L2 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using B5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem bQ (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) :
  ∀ rem pre preCut,Ca cell m60 guard ls pz next ws rem pre preCut =
   (g2 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Ca
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (v7 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (v7 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e8,El cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inl hls0)]
    simp only [g2,c9,List.any_append]
    exact q7 _ _
 . rw [h7 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (G6 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C2 cell m60 guard ls pz next ws a pre rest [] preCut) (v7 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (G6 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C2 cell m60 guard ls pz next ws a pre rest [] preCut) (v7 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g2,c9,List.any_append,ih]
    exact K5
     (fun h=>aQ cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h rest [] preCut)
     (fun h=>El cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inr h) rest [] preCut)
     (fun h1 h2=>aU cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h1 h2 rest [] preCut)
theorem B7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hlt:sz+2 ≤ maxNext)
  (hp:f7 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (h5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i9 Pg h6 h5
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=h7 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=false:=h7 (show sz+1≠maxNext by omega)
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g4,e8,x9,i4,L6,p7,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and,Bool.false_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [p9]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g3 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [p9]
theorem En (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v9 cell m60 guard maxNext sz pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=B7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt (v4 hf)
  have h1:=B7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt (v4 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v9 cell m60 guard maxNext sz pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (b3 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)=_
  simp only [f4,c9,List.any_append,e8,g4,ih,h0,h1]
  exact x7 _ _ _
theorem aW (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,C4 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C4 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (C4 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (b3 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
    (b3 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L3 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using B7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aS (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,G8 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f4 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G8 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (b3 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b3 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b3 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f4,c9,List.any_append,g4,ih]
  exact L2 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using B7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using B7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>o2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem bT (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (hlt:sz+2 ≤ maxNext) :
  ∀ rem pre preCut,Cc cell m60 guard maxNext sz ls pz next ws rem pre preCut =
   (g2 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Cc
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (v9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (v9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)=_
    rw [ih,e8,En cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inl hls0)]
    simp only [g2,c9,List.any_append]
    exact q7 _ _
 . rw [h7 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (G8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C4 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (v9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (G8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (C4 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (v9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g2,c9,List.any_append,ih]
    exact K5
     (fun h=>aS cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h rest [] preCut)
     (fun h=>En cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inr h) rest [] preCut)
     (fun h1 h2=>aW cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h1 h2 rest [] preCut)
theorem Yy (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) :
  B3 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (h6 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (h5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold B3 Ee Ed h6 h5
 simp only [g4,e8,x9,i4,p7,p4,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases f7 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g3 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases f7 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g3 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          p9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Yn (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) :
  ∀ rem mid pmCut,
   K8 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (f4 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (K8 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (B3 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true)) true
   (B3 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  simp only [f4,c9,List.any_append,e8,ih,Yy]
  exact x7 _ _ _
theorem Yo (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut,
   U0 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g2 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool) (U0 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (K8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  simp only [g2,c9,List.any_append,e8,ih,Yn]
  exact q7 _ _
theorem Ze (d:Bool):∀ ws:List J,
  C1 d ws=match ws with | []=>[] | _::tl=>b8 d tl::C1 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold C1
   simp only [ih];rfl
def Wi (m60:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt pz0:ℕ):Bool :=
 b3 (Nat.land a.hi a.s1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b3 (Nat.xor m60 a.lo) fun zlo =>
    b3 (Nat.xor m60 a.hi) fun zhi =>
     i3 pre post fun r=>next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
   (Nat.beq (Nat.lor (Nat.lor preCut0 (e4 post)) zs0) m60)
def S3 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt:ℕ):Bool :=
 b3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Wi m60 next0 a preCut0 pre post tt pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def Cq (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (b3 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (S3 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (n9 ls a.tt tt)))
  rem pre preCut0
def Wh (m60 guard:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt pz0:ℕ):Bool :=
 b3 (Nat.land a.hi a.s1) fun zs0 =>
 b3 (Nat.lor (Nat.lor preCut0 (e4 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:J->List J->Bool) =>
   b3 (Nat.xor m60 a.lo) fun zlo =>
   b3 (Nat.xor m60 a.hi) fun zhi =>
    i3 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next0 tt pz0 (nw::r))
    (Nat.beq baseZ0 m60))
   (b3 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next0 tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ0 a.s0) m60))
     (Nat.beq (Nat.land pza guard) guard))
def S2 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt:ℕ):Bool :=
 b3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Wh m60 guard next0 a preCut0 pre post tt pz0)
    (g3 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def S1 (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (b3 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (S2 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (n9 ls a.tt tt)))
  rem pre preCut0
def q0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (preCut0:ℕ) (r post:List J):List e6 :=
 let tt:=Nat.xor cell a.tt
 if !n9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g3 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:J:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b8 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def n1 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List e6
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  n1 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma Xt (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J)
  (a:J) (preCut0:ℕ) (r post:List J) (hgt:maxNext < sz) :
  q0 cell m60 guard maxNext sz ls pz ws a preCut0 r post=[]:=by
 unfold q0
 have h1:Nat.ble sz maxNext=false:=r7 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=r7 (show maxNext < sz+1 by omega)
 simp only [h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil]
 split
 . rfl
 . split
   . rfl
   . split <;> rfl
lemma Yr (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J) (hgt:maxNext < sz) :
  ∀ rem pre preCut0,n1 cell m60 guard maxNext sz ls pz ws rem pre preCut0=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih=>intro pre preCut0;simp [n1,Xt _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem cQ (cell m60 guard maxNext ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut0,Cq cell m60 guard ls pz next0 ws rem pre preCut0 =
   (n1 cell m60 guard maxNext maxNext ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=r7 (show maxNext < maxNext+1 by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (Cq cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (b3 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (S3 cell m60 guard pz next0 ws a preCut0 pre post tt) (n9 ls a.tt tt))=_
  rw [e8,ih]
  have hone:(b3 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (S3 cell m60 guard pz next0 ws a preCut0 pre post tt) (n9 ls a.tt tt)) =
   (q0 cell m60 guard maxNext maxNext ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold S3 Wi q0
   simp only [g4,e8,x9,p4,hble1,hble2,Bool.true_and,Bool.false_and]
   cases n9 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g3 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
  rw [hone];simp only [n1,List.any_append];exact q7 _ _
theorem Et (cell m60 guard maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J) (hlt:sz < maxNext) :
  ∀ rem pre preCut0,S1 cell m60 guard ls pz next0 ws rem pre preCut0 =
   (n1 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (S1 cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (b3 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (S2 cell m60 guard pz next0 ws a preCut0 pre post tt) (n9 ls a.tt tt))=_
  rw [e8,ih]
  have hone:(b3 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (S2 cell m60 guard pz next0 ws a preCut0 pre post tt) (n9 ls a.tt tt)) =
   (q0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold S2 Wh q0
   simp only [g4,e8,x9,i4,p4,hble1,hble2,Bool.true_and]
   cases n9 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g3 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
         congr 1
         . cases Nat.beq (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
         . cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
           cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
  rw [hone];simp only [n1,List.any_append];exact q7 _ _
def U1 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 b3 (y2 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   e5 (n7 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (U0 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (R1 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (e4 ws) m60))
def U6 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 b3 (y2 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   e5 (n7 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
        (e5 (Cc cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
           (S1 cell m60 guard ls pz next0 ws ws [] 0))
        (Nat.ble sz maxNext))
       (e5 (Ca cell m60 guard ls pz next1 ws ws [] 0)
          (S1 cell m60 guard ls pz next0 ws ws [] 0))
       (Nat.beq (Nat.succ sz) maxNext))
      (e5 (Cb cell m60 guard ls pz next1 ws ws [] 0)
         (Cq cell m60 guard ls pz next0 ws ws [] 0))
      (Nat.beq sz maxNext))
     (Bool.rec (motive:=fun _=>Bool) false
      (R1 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq (e4 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def n6 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
  (fun _ _ ws=>n7 target ws,fun _ _ ws=>n7 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
    (fun _ _ ws=>o6 false target ngoal ws,fun _ _ ws=>o6 true target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
      (fun _ _ ws=>r5 false cell target ngoal ws,fun _ _ ws=>r5 true cell target ngoal ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
        (fun ih0 ih1 =>
         (U1 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0,
          U6 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0 ih1))
        ih)
      k1)
    k)
def g0 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (n6 cell target ngoal m60 guard k).2 ls pz ws
 else (n6 cell target ngoal m60 guard k).1 ls pz ws
theorem Dk (cell target ngoal m60 guard k:ℕ) :
  n6 cell target ngoal m60 guard (k+3) =
   (U1 cell target m60 guard (k+2)
    (n6 cell target ngoal m60 guard (k+2)).1,
    U6 cell target m60 guard (k+2)
    (n6 cell target ngoal m60 guard (k+2)).1
    (n6 cell target ngoal m60 guard (k+2)).2):=rfl
def i6 (cell m60 guard nk:ℕ) (p:Bool×e6):List (Bool×e6) :=
 let sz:=y2 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b8 false p.2.ws) m60 then
   (g2 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g2 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (n1 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Ei (cell target ngoal m60 guard k2:ℕ) (p:Bool×e6) :
  g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws =
   (n7 target p.2.ws||(i6 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>g0 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)):=by
 cases hnb:p.1
 . unfold g0 i6
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,Dk]
   unfold U1
   simp only [g4,i4,e8,p4,Yo]
   congr 1
   cases hc:Nat.beq (b8 false p.2.ws) m60
   . simp
   . simp only [↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (y2 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp
     . simp only [↓reduceIte];rw [Nat.beq_eq.mp hsz]
       exact Es cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
        (n6 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
 . unfold g0 i6
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,Dk]
   unfold U6
   simp only [g4,i4,e8,p4]
   congr 1
   generalize y2 p.2.ws=sz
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
           have hgt:maxNext+1 < sz:=by have:=T8 hble;omega
           rw [Xm _ _ _ _ _ _ _ _ _ hgt,Yr _ _ _ _ _ _ _ _ (by omega)];rfl
         . simp only [↓reduceIte]
           have hle:sz ≤ maxNext:=Nat.le_of_ble_eq_true hble
           rw [bT cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega),
             Et cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
       . simp only [↓reduceIte]
         have h1:Nat.succ sz=maxNext:=Nat.beq_eq.mp hsz1
         rw [bQ cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws sz h1,
           Et cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
     . simp only [↓reduceIte]
       rw [Nat.beq_eq.mp hszEq]
       rw [bS cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws,
         cQ cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws]
   . simp only [↓reduceIte]
     cases hc:Nat.beq (b8 false p.2.ws) m60
     . simp
     . simp only [↓reduceIte,List.any_map,Function.comp_def]
       rw [Nat.beq_eq.mp hszT]
       exact Es cell m60 guard maxNext p.2.ls p.2.pz
        (n6 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
theorem Zn (cell target ngoal m60 guard k2:ℕ) (p:Bool×e6) :
  g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (n7 target p.2.ws||(i6 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>g0 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 rw [Ei];exact id
theorem Ym (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e6) :
  (n7 target st0.ws||(i6 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>g0 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   g0 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have:=Ei cell target ngoal m60 guard k (nb,st0)
 dsimp only at this;rw [this];exact id
theorem Cy (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e6))
  (hgoal:ps.all (fun p=>!n7 target p.2.ws)=true)
  (hkids:(ps.flatMap (i6 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:n7 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Zn cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (i6 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem u7 (cell target ngoal m60 guard k2:ℕ) (rs:List e6)
  (hgoal:rs.all (fun s=>!n7 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>i6 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Cy cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d3 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def q1 (m60 guard binit k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d3 l)) guard) guard &&
 Nat.beq (b8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then p6 m60 l else true)
end FastEval
section Soundness
def G1 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c1 x l ≤ 1/\(c1 x l=1->P l)
structure c7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=m3 pairs w.tt
 hhi:w.hi=m2 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:G1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:G1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma q4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) :
  G1 w.c lanes.length (fun l=>d4 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ x5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,F8]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=U7 ha1 hb1
 refine ⟨h1,fun he=>(o3 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma u9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,n4,n3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma K4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,n4,n3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma F2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,n4,n3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma aO {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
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
 . rw [m8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,aK]
 . rw [ha.hhi,hb.hhi,aE]
 . refine ⟨x5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [F8]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=U7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m8]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨E9 ha.hb.1,fun l hl=>?_⟩
   rw [v0]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=U2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m8,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma bP {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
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
 . rw [n5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,bN]
 . rw [ha.hhi,hb.hhi,aY]
 . refine ⟨E9 ha.ha.1,fun l hl=>?_⟩
   rw [v0]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=U2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [n5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨x5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [F8]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=U7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [n5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,v2 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,v2 (by rw [Nat.and_assoc,Nat.and_self])]
lemma aP {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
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
 . rw [ha.hlo,aL (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,aG (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,n4,n3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [F6 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [F6 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Xc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c1 (a.c&&&b.c) l ≤ c1 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,v0,F8]
 . exact Xs h1 h2 h3 h4
 . exact Yb h1 h2 h3 h4
lemma aA (M p q a b z:ℕ) (hz:z ∈ d0 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma aM (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma B4 (M p q a b z:ℕ) (hz:z ∈ d0 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Zu (M p q a b z:ℕ) (hz:z ∈ d0 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma A9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f3 (d0 M) (d5 M) target nu zs (ws.map J.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [q5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ws (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (aA M pairs[r].1 pairs[r].2) (aM M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [F2 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [F2 (hwf w hw)] at hwr;simp [hr] at hwr
lemma T1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f3 (d0 M) (d5 M) target 0 zs (ws.map J.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [q5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Wt (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (B4 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u9 (hwf w hw)] at hwr;simp [hr] at hwr
lemma F1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f3 (d0 M) (d5 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have hcard_le:=m5 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [q5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=T0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (B4 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u9 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Wn {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f3 (d0 M) (d5 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=m5 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=T0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (B4 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases B4 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases B4 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Zu M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m5 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=T0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (B4 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma L4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List J) (hwf:∀ w ∈ rest,c7 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map J.tt).toFinset) (hS:S ⊆ (rest.map J.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e7,e7]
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
     change w.s1.testBit r=true;rw [F2 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [F2 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c9 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c9 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [F2 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Ww {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List J),(ws.map J.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map J.tt).toFinset->S ⊆ (ws.map J.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   B1 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e7];apply Nat.eq_of_testBit_eq;intro r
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
  have hnd':w.tt ∉ rest.map J.tt/\(rest.map J.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (u5 (Nat.land w.hi w.s1) (fun wA=>u5 (y0 rest) (fun suf =>
   fun r0 sA=>Bool.rec (b3 (Nat.lor r0 w.s0) (fun r1=>b3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e5
     (Bool.rec false (B1 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (B1 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (B1 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (B1 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [M0,g4,e8,L6]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map J.tt).toFinset->A.erase w.tt ⊆ (rest.map J.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e7,Nat.testBit_lor,u9 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e7,Nat.testBit_lor,f2,K4 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e7,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e7,Nat.testBit_lor,u9 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e7,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e7,Nat.testBit_lor,f2,K4 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [e7,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e7,Nat.testBit_lor,u9 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e7,Nat.testBit_lor,f2,K4 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=L4 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [e7,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e7,Nat.testBit_lor,u9 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e7,Nat.testBit_lor,f2,K4 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=L4 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,i4,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map J.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=L4 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map J.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=L4 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma S9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f3 (d0 M) (d5 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  p6 (2^pairs.length - 1) ws=true:=by
 unfold p6;rw [e8,p4]
 by_cases h0:Nat.beq (b8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=m5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=F1 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Wn hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Ww ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma T2 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup)
  (h:f3 (d0 M) (d5 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 1) :
  o6 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=K2 hnd h
  simp [o6,i4,ha]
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
    have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [o6,i4,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [o6,i4,Bool.or_eq_true,Nat.beq_eq,f2];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [o6,i4,Bool.or_eq_true,Nat.beq_eq,e7];right;rw [h1,h2,Nat.or_comm,← he]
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
     have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=K2 hnd hs'
     simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [o6,i4,hx,hae]
lemma Dl {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:f3 (d0 M) (d5 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 2) :
  r5 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=T2 hnd h h1
   cases ws with
   | nil=>simp [o6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [r5,o6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [o6,i4,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [r5,g4,i4,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [o6] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=m5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 d8,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      m0 (d0 M) (d5 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      m0 (d0 M) (d5 M) isU2 s1 z2 d8/\d8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨d8,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨d8,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,d8,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,d8,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,d8,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,d8,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,d8,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
       simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
       simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
       have htz:target=z1&&&w\/target=z1|||w:=by
        rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [r5,g4,i4,Bool.or_eq_true,Nat.beq_eq,f2,e7]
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
        simp only [r5,g4,i4,Bool.or_eq_true,Nat.beq_eq,f2,e7,o7]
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
        simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [r5,g4,i4,Bool.or_eq_true,Nat.beq_eq,f2,e7,o7]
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
       simp only [d0,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [r5,g4,i4,Bool.or_eq_true,Nat.beq_eq,f2,e7]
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
def e3 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>c1 w.c l).sum
lemma Xi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e3 ws l ≤ ((ws.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e3]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(q4 hwf_w).2 l hl
  simp only [e3,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d4 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold e3 at iht;omega
  . have hc0:c1 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def m1 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c1 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   h9 (d0 M_l) (d5 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f6 M_l av (w.tt&&&M_l)) /\
   c1 pz l+lb_l+e3 ws l=32+u+k
lemma Xu {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:m1 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  m1 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma F4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d0 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:m1 avM_fn lanes k nu pz ws)
  (htr:f3 (d0 M) (d5 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [u8 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map J.tt).toFinset,f6 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Cv hsub_l ht0_l ht1_l zs nu (ws.map J.tt).toFinset av htr hav_fs
 have hb_all:=Dq hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (F7 hb_all (by omega) hun)
 have hfc:=Xi hnd hwf hl
 omega
lemma Xe {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (post:List J) (c:e6),
   (c ∈ h6 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (b8 d l1)) (h5 pre (l1.reverse++acc) post) post false \/
    c ∈ h6 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (b8 d l1)) (h5 pre (l1.reverse++acc) post) post true) ->
   c ∈ f4 cell m60 guard d maxNext sz ls pz ws a (c9 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,f4,List.mem_append,List.reverse_nil,v5,e7,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,f4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c9 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,i1,e7,Nat.or_assoc] using hc
lemma Xf {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 post:List J) (c:e6),
   (c ∈ h6 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (h5 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ h6 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (h5 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g2 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g2,List.mem_append,List.reverse_nil,v5,e7,Nat.or_zero] at hc ⊢
  left;exact Xe l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g2,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c9 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,i1,e7,Nat.or_assoc] using hc
lemma Yk {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (post:List J) (c:e6),
   c ∈ q0 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b8 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ n1 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,n1,List.mem_append,List.reverse_nil,v5,e7,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,n1,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,i1,c9,e7,Nat.or_assoc] using hc
lemma Du {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):e3 l1 l=e3 l2 l :=
 (hp.map _).sum_eq
lemma Wr {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (isOr:Bool)
  (hwf_a:c7 M pairs lanes a) (hwf_b:c7 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ d0 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:m1 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c1 pz l)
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
  m1 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c1 pz0 l ≤ 62 /\
   c1 pz0 l+c1 nw.c l=c1 pz l+c1 (a.c&&&b.c) l):=by
 have hac_bl:=q4 hwf_a
 have hbc_bl:=q4 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=E9 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact x5 (x5 hwf_a.ha.1 hwf_b.ha.1) (E9 hwf_a.hb.1)
  . exact x5 (E9 hwf_a.ha.1) (x5 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,c1 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,v0,F8]
  . exact Yq h1 h2 h3 h4
  . exact Ys h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,c1 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [v0]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (U2 h1 h2).1
 have hadd:=Da lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=j1 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Xc hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,c1 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ c1 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c1 ((pz+(a.c&&&b.c)) - nw.c) l+c1 nw.c l=c1 pz l+c1 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:c1 (a.c&&&b.c) l ≤ c1 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    h9 (d0 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f6 M_l av' (w.tt&&&M_l)) /\
    c1 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e3 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e3 ws l=c1 a.c l+c1 b.c l+e3 r l:=by
   rw [Du hperm l];simp only [e3,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e3 (nw::r) l=c1 nw.c l+e3 r l:=by
   simp only [e3,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:c1 a.c l=0/\c1 b.c l=0
  . rcases Dh av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,Dd hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:c1 (a.c&&&b.c) l=0:=by rw [v0,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Df hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:c1 (a.c&&&b.c) l=0:=by rw [v0,hboth0.1,hboth0.2];rfl
        omega
  . have hone:c1 a.c l=1\/c1 b.c l=1:=by omega
    have hz_in:f6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (o3 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m8,h0];left;simp
         . rw [n5,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [n5,h1,Nat.or_comm,v2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (o3 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m8,h0];left;simp
         . rw [n5,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m8,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [n5,h1,v2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Yp hca1 hcb1).2 hone
      rw [v0] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=j1 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e3 (nw::b::r) l=c1 b.c l+e3 (nw::r) l:=by
    simp only [e3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=j1 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e3 (nw::a::r) l=c1 a.c l+e3 (nw::r) l:=by
    simp only [e3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=j1 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=j1 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e3 (nw::a::b::r) l=c1 a.c l+c1 b.c l+e3 (nw::r) l:=by
    simp only [e3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Wx {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (hwf_a:c7 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d5 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:m1 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c1 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  m1 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c1 pz0 l ≤ 62/\c1 pz0 l=c1 pz l - c1 a.c l):=by
 have hac_bl:=q4 hwf_a
 have hsub0:=j1 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    h9 (d0 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f6 M_l av' (w.tt&&&M_l)) /\
    c1 (pz - a.c) l+lb_l+e3 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e3 ws l=c1 a.c l+e3 r l:=by
   rw [Du hperm l];simp only [e3,List.map_cons,List.sum_cons]
  have hsum_nwr:e3 (nw::r) l=c1 a.c l+e3 r l:=by
   simp only [e3,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:c1 a.c l=0
  . rcases Di (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Dd hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Dg hr_av ha' hz',?_,by omega⟩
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
  . have hca1':c1 a.c l=1:=by omega
    have hz_in:f6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,F6 (hL_sub _ hmem)]
     rcases (o3 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=j1 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e3 (nw::a::r) l=c1 a.c l+e3 (nw::r) l:=by
    simp only [e3,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Zg {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d0 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:m1 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:i2 (d0 M) (d5 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map J.tt≠[target]) :
  ∃ (c:e6) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g2 M (2^pairs.length - 1) (g1 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g2 M (2^pairs.length - 1) (g1 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ n1 M (2^pairs.length - 1) (g1 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
    m1 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    i2 (d0 M) (d5 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have htr:=j4 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=K2 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=g1 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ c1 pz l :=
   (u8 lanes.length pz hinv.1).mp (F4 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:f3 (d0 M) (d5 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ p7 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold p7;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=S9 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=F1 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=j4 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=m5 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 post:List J},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d0 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      i2 (d0 M) (d5 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z rest->b8 d cws=m60) ->
      ∃ c ∈ g2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
        m1 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        i2 (d0 M) (d5 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=j4 htl_por_out
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map J.tt).Nodup:=(hperm.map J.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:c7 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c7 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g3 M z ws=true :=
      Ds hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:f7 ls a.tt b.tt z=true:=x8 ls a.tt b.tt z hpor_ab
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
     let nw:J:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact aO hwf_a hwf_b
      . subst hz_eq;exact bP hwf_a hwf_b
     have henne:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(hperm.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Wr (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Xu hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,c7 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map J.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map J.tt).toFinset=insert z rest:=by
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
         rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':m1 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=F4 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [u8 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(u8 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:c1 cpz l ≤ c1 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=q4 hwf_a;have hbc_bl:=q4 hwf_b
       have h31:∀ j < lanes.length,31 ≤ c1 pz0 j:=by
        intro j hj
        have hq:c1 pz0 j+c1 nw.c j=c1 pz j+c1 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(q4 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(j1 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(j1 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=j1 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=j1 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)=b8 d r:=by
      simp [r,x6,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ h6 M m60 gd d (k+3) ws.length ls pz ws a b (c9 d a) (c9 d b)
       (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) r post isOr:=by
      unfold h6
      have hpor':f7 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f2,e7,← hz_eq] using hpor_b
      have hfr':g3 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f2,e7,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)) (if d then zs1 else zs0) =
        c9 d nw|||b8 d r:=by
       rw [hbase_cut,e7,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:J)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc,f2,e7,o7]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c9 d nw|||b8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f2,e7,o7] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c9 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,i1] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c9 d nw|||b8 d r) (c9 d b)) m60=true:=by
         rw [Nat.beq_eq,e7,← hcut,i1,i1]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c9 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (c9 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c9 d nw|||b8 d r) (c9 d a)) m60=true:=by
         rw [Nat.beq_eq,e7,← hcut,i1,i1]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c9 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (c9 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g2 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Xf l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:h5 (l0.reverse++[]) l1.reverse post=r:=by simp [h5,r]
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
    . have hcut_ws:b8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact T1 hp hwf htr
         | true=>simp at hnb0
       . exact F1 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:i2 (d0 M) (d5 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact Wz htl_por hclen
      have hcut_child:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z rest->b8 false cws=m60:=fun cws _ hwfc hfc =>
       T1 hp hwfc (hfc ▸ j4 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Eh hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Ef M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Eh hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>A9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Ef M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>A9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:i2 (d0 M) (d5 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=j4 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=m5 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g3 M z ws=true :=
      Ds hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:n9 ls a.tt z=true:=Zw ls a.tt z (by
      rcases hpor_c with h0 | hm | hlt
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr hlt))
     obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
     let r:=l0++post
     have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
     have hnd_ar:((a::r).map J.tt).Nodup:=(hperm.map J.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp hnd_ar).1
     have hr_nd:(r.map J.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:c7 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      subst hzeq
      exact aP (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt:=by
      intro v
      have hbase:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(hperm.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
     have hli:=Wx (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z ∉ r.map J.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map J.tt).Nodup:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w ∈ cws,c7 M pairs lanes w:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
     have hfc:(cws.map J.tt).toFinset=insert z rest:=by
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
      rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
     have hcpz_gd:cpz&&&gd=gd:=F4 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [u8 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(u8 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=q4 hwf_a
        have hsa:=j1 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b8 false cws=m60:=T1 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)=b8 false r:=by
      simp [r,x6]
     have hun:⟨z,cpz,cws⟩ ∈ q0 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b8 false l0)) r post:=by
      unfold q0
      have hpor':n9 ls a.tt (Nat.xor M a.tt)=true:=by simpa [o7,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g3 M (Nat.xor M a.tt) ws=true:=by simpa [o7,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        a.b,a.a,a.c⟩:J)=nw:=by
       simp [nw,hzeq,f2,o7]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)) (Nat.land a.hi a.s1) =
        c9 false nw|||b8 false r:=by
       rw [hbase_cut,e7,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (c9 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,i1] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c9 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e7,← hcut0,i1,i1]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((c9 false nw).testBit i||(b8 false r).testBit i||(c9 false a).testBit i) =
             ((c9 false nw).testBit i||((c9 false a).testBit i||(b8 false r).testBit i))
         cases (c9 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (c9 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ n1 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ n1 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Yk l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Do {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d0 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
   m1 avM_fn lanes k nb.toNat pz ws ->
   i2 (d0 M) (d5 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length ≤ k ->
   g0 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=K2 hnd hpor
  cases nb <;> simp [g0,n6,Eb,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold g0 n6;simp only [Bool.false_eq_true,↓reduceIte];exact T2 hnd (j4 hpor) hle
   . unfold g0 n6;simp only [↓reduceIte];exact T2 hnd (j4 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold g0 n6;simp only [Bool.false_eq_true,↓reduceIte];exact Dl hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j4 hpor) hle
    . unfold g0 n6;simp only [↓reduceIte];exact Dl hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j4 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Ym M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ⟨ls,pz,ws⟩
    rw [Bool.or_eq_true]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Eb,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Zg hp hL_ok hnd hwf hinv hpor hle hg
      unfold i6
      simp only [bM]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (b8 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def q8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*q8 tt rest
def q9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*q9 tt rest
lemma Xn (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G1 (q8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [q8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q8
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f2] using he
    | succ l =>
     rw [m6]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q8 tt rest)/64 =
       q8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Xo (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G1 (q9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [q9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q9
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q9 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f2] using he
    | succ l =>
     rw [m6]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q9 tt rest)/64 =
       q9 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma G0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d3 ws < 64^lanes.length /\
  ∀ l < lanes.length,c1 (d3 ws) l=e3 ws l/\e3 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d3,e3,L1],by simp [e3]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=q4 hwf_w
  have hadd:=Da lanes.length w.c (d3 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change c1 (w.c+d3 rest) l=c1 w.c l+e3 rest l /\
   c1 w.c l+e3 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e9:ℕ:=36
def b4:ℕ:=68719476735
def e2:ℕ:=4106408566
lemma Zv:b4=2^e9 - 1:=by decide +kernel
lemma v3 (r:ℕ):b4.testBit r=decide (r < e9):=by
 rw [Zv,Nat.testBit_two_pow_sub_one]
def Ej:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cP (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def r6:List (List Bool):=Ej.map cP
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Bz (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a6 (M k:ℕ):Prop:=¬ f9 (d0 M) (d5 M) (e2&&&M) k 1 (Bz M)
def C0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (m3 pairs w.tt)&&Nat.beq w.hi (m2 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (q8 w.tt lanes)&&Nat.beq w.b (q9 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def D8 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=m3 pairs w
 let hi:=m2 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=q8 w lanes
 let b:=q9 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def o4:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then o4 xs acc else o4 xs (x::acc)
lemma K9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:C0 M pairs lanes w=true):c7 M pairs lanes w:=by
 unfold C0 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f2,e7,o7] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Xn w.tt lanes
 . rw [hb];exact Xo w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d6 (J:List (List Bool)) (i:ℕ):ℕ:=p8 (J.map fun w=>w.getD i false)
theorem Yt (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem p3 (J:List (List Bool)) (i r:ℕ) :
  (d6 J i).testBit r=(J.getD r []).getD i false:=by
 rw [d6,T9,Yt]
theorem U5 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem U4 {J:List (List Bool)} {r:ℕ} (h:J.length ≤ r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Yv {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Yu {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Dx (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem U8 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d6 (J.map (fun w=>step w g)) i=d6 J i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p3,p3,Dx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Yv (by rw [hl _ (U5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [U4 (Nat.le_of_not_lt h)]
theorem Zi {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L ≤ i):d6 J i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p3,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (U5 h)];exact hi)
 . rw [U4 (Nat.le_of_not_lt h)];rfl
theorem Zz {J:List (List Bool)} (hN:J.length=e9) (i r:ℕ) (hr:e9 ≤ r) :
  (d6 J i).testBit r=false:=by
 rw [p3,U4 (by omega)];rfl
lemma Eg {x:ℕ} (hx:∀ r,e9 ≤ r->x.testBit r=false):x&&&b4=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,v3]
 by_cases h:r < e9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Ek {x:ℕ} (hx:∀ r,e9 ≤ r->x.testBit r=false):x|||b4=b4:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,v3]
 by_cases h:r < e9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def U9 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem r3 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (e9 ≤ r->z.testBit r=false)) :
  d6 (J.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p3,Dx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte]
   have:=Yu (w:=J.getD r []) (g:=g)
   rw [hl _ (U5 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Eq:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def p5 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Eq g.op).length
lemma Wp (C:Circuit):p5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold p5 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Zk {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e9) (av:Finset ℕ) (hinv:∀ i,f6 b4 av (d6 J i))
  (g:Gate) (hg:U9 g) :
  ∃ z,(f6 b4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d0 b4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d5 b4 a)) /\
   d6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Zz hN
 have hmk:∀ r,e9 ≤ r->b4.testBit r=false:=fun r hr=>by rw [v3];simp;omega
 have hmk':∀ r,r < e9->b4.testBit r=true:=fun r hr=>by rw [v3];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b4,Or.inl (Or.inr (Or.inl rfl)),r3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),r3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b4,Or.inl (Or.inr (Or.inl rfl)),r3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d6 J i,Or.inl (hinv i),r3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p3,GateOp.eval],hi i r⟩
  . refine ⟨d6 J i,Or.inl (hinv i),r3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p3,GateOp.eval],hi i r⟩
  . refine ⟨b4^^^d6 J i,?_,r3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:b4^^^d6 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:b4^^^d6 J i=b4
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d6 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d6 J i&&&d6 J j,?_,r3 hl hN _ _ ?_⟩
    . by_cases hz0:d6 J i&&&d6 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d6 J i&&&d6 J j=b4
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Eg (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Eg (hi i)];exact hinv i
            . by_cases he:d6 J i=d6 J j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d6 J i|||d6 J j,?_,r3 hl hN _ _ ?_⟩
    . by_cases hz0:d6 J i|||d6 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d6 J i|||d6 J j=b4
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Ek (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Ek (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d6 J i=d6 J j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b4^^^d6 J i,?_,r3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:b4^^^d6 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:b4^^^d6 J i=b4
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d6 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def G2 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Zo (gs:List Gate) :
  ∀ J,G2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [G2]
 | cons g gs ih=>intro J;show G2 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Zp (gs:List Gate) (hg:∀ g ∈ gs,U9 g)
  (ht0:e2≠0) (ht1:e2≠b4) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=e9 ->
   (∀ i,f6 b4 av (d6 J i))->∀ o,d6 (G2 gs J) o=e2 ->
   f9 (d0 b4) (d5 b4) e2 gs.length (p5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Zk hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(J.map (fun w=>step w g)).length=e9:=by simp [hN]
  have hnc_le:p5 gs ≤ p5 (g::gs):=by
   unfold p5;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f6 b4 av (d6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [U8 hl g hi];exact hinv i
    exact Or.inl (x4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f6 b4 (insert z av) (d6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [U8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     x4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f6 b4 (insert z av) (d6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [U8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:p5 (g::gs)=p5 gs+1:=by
     unfold p5;rw [List.filter_cons,if_pos (by simp [Eq,hnot])];simp
    have hsub:p5 (g::gs) - 1=p5 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma bU:r6.length=e9:=by decide +kernel
lemma Ep:∀ w ∈ r6,w.length=12:=by decide +kernel
lemma F3:e2≠0/\e2≠b4/\e2&&&b4=e2:=by decide +kernel
lemma aD:(List.range 12).all (fun i =>
 let x:=d6 r6 i
 Nat.beq x 0||Nat.beq x b4||(X.map (fun u=>Nat.land u b4)).contains x)=true:=by decide +kernel
lemma aC:p8 (Ej.map (fun p=>(4106408566:ℕ).testBit (6*p.1.val+p.2.val)))=e2:=by decide +kernel
def K7 (i j w:Nat):Nat :=
 u5 (Nat.pow 2 i) fun pi=>u5 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (Nat.xor w (Nat.lor pi pj)) w (Bool.beq (Nat.beq (Nat.land w pi) 0) (Nat.beq (Nat.land w pj) 0))
lemma q5R (i j w:Nat):K7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold K7;rw [M0,M0,M5,M5];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Xy (i j w k:Nat) :
  (K7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [q5R]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def h8:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>K7 i j (h8 xs w)
def T6:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (T6 xs)
theorem F0 (xs:List (Nat×Nat)) (w k:Nat) :
  (h8 xs w).testBit k=w.testBit (T6 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Xy i j _ k).trans (ih _)
theorem Xw (xs:List (Nat×Nat)):Function.Injective (h8 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(T6 xs).surjective k
 simpa only [F0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Xv (xs:List (Nat×Nat)) (a b:Nat) :
  h8 xs (a&&&b)=h8 xs a&&&h8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [F0,Nat.testBit_land]
theorem Ye (xs:List (Nat×Nat)) (a b:Nat) :
  h8 xs (a|||b)=h8 xs a|||h8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [F0,Nat.testBit_lor]
theorem Xx (xs:List (Nat×Nat)) (a b:Nat) :
  h8 xs (a^^^b)=h8 xs a^^^h8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [F0,Nat.testBit_xor]
theorem Xp (xs:List (Nat×Nat)):h8 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [F0]
theorem Xa (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f9 (d0 m) (d5 m) g k nu s ->
  f9 (d0 (h8 xs m)) (d5 (h8 xs m))
   (h8 xs g) k nu (s.image (h8 xs)):=by
 let f:=h8 xs
 have fi:Function.Injective f:=Xw xs
 have z0:f 0=0:=Xp xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Xv xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Ye xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Xx xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g5 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f9 (d0 M) (d5 M) (e2&&&M) k 1 (g5 M A)
def v6:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::v6 xs (am/2) else v6 xs (am/2)
def B (am:ℕ):List ℕ:=v6 X am
theorem Xr {M k:ℕ} (h:a6 M k):V M X k:=h
theorem Dm {M k:ℕ} (h:V M X k):a6 M k:=h
theorem Zs {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g5 M A ⊆ g5 M A':=by
 intro x hx
 simp only [g5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Cz {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (B0 hb (Zs h))
theorem Xg {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Cz (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem K6 (L:List ℕ):∀ (am a:ℕ),a ∈ v6 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [v6] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [v6] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Wq (am:ℕ) {M k:ℕ} (h:a6 M k):V M (B am) k :=
 Cz (fun a ha=>K6 X am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g5 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i2 (d0 M) (d5 M) (e2&&&M) 1 0 zs S
theorem S6 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  V M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Yc hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Yl (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [g5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def G5 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (Nat.land r M))
def f8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=o5 M target (List.range e9)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (o4 raw []).map (D8 pairs lanes)
def q6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ):Bool :=
 let pairs:=o5 M target (List.range e9)
 Nat.beq (Nat.land M b4) M &&
 Nat.beq target (Nat.land e2 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (g6 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e2 p.1) 0&&!Nat.beq (Nat.land e2 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map J.tt).Nodup &&
 inpw.all (C0 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a1 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=o5 M target (List.range e9)
 Nat.beq (Nat.land M b4) M &&
 Nat.beq target (Nat.land e2 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (g6 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e2 p.1) 0&&!Nat.beq (Nat.land e2 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Yh (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ) :
  q6 M target ngoal m60 guard binit K lanes inpw A =
   (a1 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map J.tt).Nodup &&
   inpw.all (C0 M (o5 M target (List.range e9)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Dw:∀ (xs acc:List ℕ) (y:ℕ),y ∈ o4 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [o4]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [o4,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [o4,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Yi:∀ (xs acc:List ℕ),acc.Nodup->(o4 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [o4];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [o4,if_pos hc];exact ih acc h
  . rw [o4,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem cM (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(D8 pairs lanes w).tt=w:=rfl
theorem Zm (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (D8 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,cM]
theorem Ec (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (f8 M target lanes A).map J.tt =
   o4 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Zm _ _ _
theorem Zj {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  C0 M pairs lanes (D8 pairs lanes y)=true:=by
 unfold C0 D8
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Dy {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ f8 M target lanes A) :
  ∃ x ∈ A,w=D8 (o5 M target (List.range e9)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [f8,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Dw _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem T5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target ngoal m60 guard binit K lanes=true) :
  q6 M target ngoal m60 guard binit K lanes (f8 M target lanes A) A=true:=by
 rw [Yh,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ec];exact Yi _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Dy hw
   exact Zj (by rw [f2,f2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((f8 M target lanes A).map J.tt).contains (Nat.land x M))=true
   rw [Ec]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Dw _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Dy hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Zt ha hl
theorem Wu {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (F7 hb hle (le_refl 1))
theorem Xq {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Wl {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  Y M A K req:=by
 intro zs S hle hS _ hpor
 exact h (B0 (F7 (Cw (j4 hpor)) hle (le_refl 1)) hS)
theorem Dv {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:q6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>G5 M req l&&q1 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i2 (d0 M) (d5 M) target 1 0 zs (l.map J.tt).toFinset) :
  Y M A K req:=by
 unfold q6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o5 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=T7 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d0 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g5 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e2&&&p.1:=by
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
 have hl_nd:(l.map J.tt).Nodup:=by
  have hsubl:(l.map J.tt).Sublist (inpw.map J.tt):=List.Sublist.map J.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw =>
  K9 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i2 (d0 M) (d5 M) target 1 0 zs (l.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j4 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=K3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G0 hwf_l (by omega)
 have hsub_bi:=j1 lanes.length (g6 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:m1 (fun M'=>g5 M' A) lanes K 1 (binit - d3 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g5 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - d3 l)&&&guard=guard:=by
  rw [hguard]
  exact F4 (avM_fn:=fun M'=>g5 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=A9 hpairs hwf_l htr'
    rw [hl,v5] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e9,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e9
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,v3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e9,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e9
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
         rw [Nat.testBit_land,v3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,T3,F9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q1 m60 guard binit K l=true:=by
  unfold q1
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f2]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact A9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact F1 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact S9 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:G5 M req l=true:=by
  simp only [G5,List.all_eq_true,f2,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>G5 M req l&&q1 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Xb {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (hchk:q6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hSingle:q1 m60 guard binit K inpw=true ->
   !g0 M target ngoal m60 guard K true 0 (Nat.sub binit (d3 inpw)) inpw=true) :
  Y M A K A:=by
 unfold q6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o5 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=T7 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d0 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g5 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e2&&&p.1:=by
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
 have hwf_l:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>K9 (hwf_inpw w hw)
 have hl_fs:(inpw.map J.tt).toFinset=S:=by
  rw [← hl_eq]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i2 (d0 M) (d5 M) target 1 0 zs (inpw.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j4 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=K3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G0 hwf_l (by omega)
 have hsub_bi:=j1 lanes.length (g6 K lanes) (d3 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:m1 (fun M'=>g5 M' A) lanes K 1 (binit - d3 inpw) inpw:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g5 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - d3 inpw)&&&guard=guard:=by
  rw [hguard]
  exact F4 (avM_fn:=fun M'=>g5 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=A9 hpairs hwf_l htr'
    rw [hl,v5] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e9,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e9
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,v3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e9,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e9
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
         rw [Nat.testBit_land,v3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,T3,F9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q1 m60 guard binit K inpw=true:=by
  unfold q1
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f2]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact A9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact F1 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact S9 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=Do (avM_fn:=fun M'=>g5 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !g0 M target ngoal m60 guard K true 0 (binit - d3 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem A8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d3 (f8 M target lanes A)),f8 M target lanes A⟩]:List e6).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Xb (T5 hchk) hL (fun _=>by simpa using hRoot)
theorem Xd {K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x b4==x)&&(x != 0)&&(x != b4))=true)
  (h:Y b4 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ i2 (d0 b4) (d5 b4) e2 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=List.all_eq_true.mp hprop x (K6 X m x hx)
  simpa [Bool.and_eq_true,f2,and_assoc] using hp
 have ht:e2&&&b4=e2:=F3.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a5 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Xg h h'
theorem Z (am:ℕ) {M k:ℕ} (h:a6 M k):V M (B am) k:=Wq am h
theorem Wg {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2) (h:V M A k2):V M A k1:=Wu hle h
theorem a3 {M k:ℕ} (h:a6 M k):V M X k:=h
theorem b2 {M k:ℕ} (h:V M X k):a6 M k:=h
theorem a9 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=Yl w hA h1 h2
theorem a8 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Xq hsub h
theorem g8 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):Y M A K req:=Wl req h
theorem f5 {M K:ℕ} {A:List ℕ} (h:Y M A K []):V M A K:=S6 h
theorem i0 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem i5 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=i0 (i0 (i0 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=i5 (i0 (i0 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=i5 (i0 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=i5 h
def L9 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Cu {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ L9 M A<->x ∈ g5 M A:=by
 simp only [L9,g5,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (h8 xs M) M' &&
 Nat.beq (h8 xs (Nat.land e2 M)) (Nat.land e2 M') &&
 (L9 M A).all (fun x=>(L9 M' A').contains (h8 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f2,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Xa xs M (e2&&&M) k 1 (g5 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply B0 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Cu.mp (h12 x (Cu.mpr hx))
lemma T4:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(v6 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold v6
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (K6 xs (m/2) x hmem),T4 xs (m/2) hnd.2⟩
  . exact T4 xs (m/2) hnd.2
def d7 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub b4) M_sub &&
 !Nat.beq (Nat.land e2 M_sub) 0 &&
 !Nat.beq (Nat.land e2 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d4 M_sub u)).length+K_sub)
theorem e0 {M_sub K_sub K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x b4==x)&&(x != 0)&&(x != b4))=true)
  (hnd:X.Nodup)
  (hKill:d7 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  Y b4 (B m) K (B m):=by
 unfold d7 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e2&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e2&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e2&&&b4=e2:=F3.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=List.all_eq_true.mp hprop x (K6 X m x hx)
  simpa [Bool.and_eq_true,f2,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [g5,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=j4 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,f6 M_sub (g5 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Cv hM_sub ht0 ht1 zs 1 (B m).toFinset (g5 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=T4 X m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d4 M_sub w=true)) =
   ((B m).filter (fun w=>d4 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d4 M_sub w=true)).card =
   ((B m).filter (fun w=>d4 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (F7 hbm hmc_le_k (le_refl 1))
def B2 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List e6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (p6 m60 l) (Nat.beq len K))
       (Nat.beq (e4 l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e6)
       (Bool.rec (motive:=fun _=>List e6) []
        (B2 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e6) []
       (u5 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e6) []
         (u5 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e6) []
           (B2 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def j2 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List J):List e6 :=
 B2 m60 guard K req M inpw (C1 true inpw) 0 binit 0 []
lemma Zh (l1 l2:List J):d3 (l1++l2)=d3 l1+d3 l2:=by
 induction l1 with
 | nil=>simp [d3]
 | cons w ws ih=>change w.c+d3 (ws++l2)=(w.c+d3 ws)+d3 l2;omega
lemma Zq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,n4,n3]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma S7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b8 d ws).testBit r=false:=by
 rw [q5]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Zq (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Cx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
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
   rw [S7 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Cs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,c7 M pairs lanes w) (hwfw:∀ w ∈ ws,c7 M pairs lanes w)
  (hfull:b8 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b8 true l1) (b8 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((b8 true l1)|||(b8 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,x6,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [q5,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b8 true ws).testBit r=true:=by
      rw [q5,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [S7 hwf1 r hge,S7 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Xk {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List J} (hwf_p:∀ w ∈ p,c7 M pairs lanes w) (hwf_q:∀ w ∈ q,c7 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(g6 K lanes - d3 (p++q))&&&g1 lanes.length=g1 lanes.length) :
  (g6 K lanes - d3 p)&&&g1 lanes.length=g1 lanes.length:=by
 have hbi:=K3 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,c7 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=G0 hwf_pq (by omega)
 have hsc_p:=G0 hwf_p (by simp at hlen;omega)
 have hsub_pq:=j1 lanes.length (g6 K lanes) (d3 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=j1 lanes.length (g6 K lanes) (d3 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [u8 lanes.length _ hsub_pq.1] at hg
 rw [u8 lanes.length _ hsub_p.1]
 intro idx hidx
 have h1:=hg idx hidx
 rw [hsub_pq.2 idx hidx,(hsc_pq.2 idx hidx).1] at h1
 rw [hsub_p.2 idx hidx,(hsc_p.2 idx hidx).1]
 have hle_sl:e3 p idx ≤ e3 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
  induction p with
  | nil=>simp [e3]
  | cons w ws ih=>simp only [List.cons_append,e3];exact Nat.add_le_add_left ih _
 omega
lemma Ct {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c7 M pairs lanes w) ->
   G5 M req (acc.reverse++l2)=true ->
   q1 (2^pairs.length - 1) (g1 lanes.length) (g6 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g6 K lanes - d3 (acc.reverse++l2),acc.reverse++l2⟩:e6) ∈
    B2 (2^pairs.length - 1) (g1 lanes.length) K req M ws (C1 true ws)
     acc.length (g6 K lanes - d3 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold q1 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f2] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b8 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Cx hwf hnc
  unfold B2
  have hcond1:(!acc.isEmpty&&Nat.beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (p6 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (e4 acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   rw [p4]
   cases h1:acc.length.beq (K+1)
   . simp only [e8,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e8,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [e8,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,g6 K lanes - d3 acc.reverse,acc.reverse⟩:e6) ∈
   Bool.rec (motive:=fun _=>List e6) [] [⟨0,g6 K lanes - d3 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (p6 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (e4 acc.reverse) (2^pairs.length - 1))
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
  unfold q1 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f2] at hok_u
  have hcut_full:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Cx hwf_l hnc
  rw [Ze true (w::ws)]
  unfold B2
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
      . exact hnd2.1 ((List.Sublist.map J.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (b8 true acc.reverse) (b8 true ws)=2^pairs.length - 1 :=
    Cs hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,e8,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map J.tt)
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
   have hsum_w:d3 (w::acc).reverse=d3 acc.reverse+w.c:=by
    rw [List.reverse_cons,Zh];change d3 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (g6 K lanes - d3 acc.reverse) w.c =
     g6 K lanes - d3 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,c7 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',c7 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(g6 K lanes - d3 (w::acc).reverse)&&&g1 lanes.length =
     g1 lanes.length:=by
    apply Xk hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,x6]
    change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply Cs hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,e8,↓reduceIte,M0,hpz_eq,f2,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,c7 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Yg {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:q6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(j2 m60 guard binit K req M inpw).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=hchk
 unfold q6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o5 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=T7 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d0 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g5 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e2&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>K9 (hwf_inpw w hw)
 apply Dv hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d3 l,l⟩:e6) ∈ j2 m60 guard binit K req M inpw:=by
  unfold j2
  rw [hm60,hguard,hbinit]
  have h1:=Ct hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d3,b8] using h1
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map J.tt).Nodup:=hnd_inpw.sublist (hl_sub.map J.tt)
 have htr':=j4 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=K3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G0 hwf_l (by omega)
 have hsub_bi:=j1 lanes.length (g6 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:m1 (fun M'=>g5 M' A) lanes K 1 (binit - d3 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g5 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have h1:=Do (avM_fn:=fun M'=>g5 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d3 l,l⟩ hmem_gen
 change !g0 M target ngoal m60 guard K true 0 (binit - d3 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem a7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(j2 m60 guard binit K req M (f8 M target lanes A)).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 Yg (T5 hchk) hL hRoots
theorem c4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(j2 m60 guard binit K [] M (f8 M target lanes A)).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  V M A K :=
 S6 (a7 hchk hL hRoots)
theorem g9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a1 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a6 p.1 (p.2 - 1))
  (hRoots:(j2 m60 guard binit K [] M (f8 M target lanes X)).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a6 M K :=
 Dm (c4 hchk (fun p hp=>Xr (hL p hp)) hRoots)
abbrev n8 (cell target ngoal m60 guard k:ℕ) (s:e6):Bool :=
 !g0 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev r4 (cell target ngoal m60 guard k:ℕ) (q:Bool×e6):Bool :=
 !g0 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (j2 M60 GD BI K req M (f8 M T L A)).all (n8 M T NG M60 GD K)
theorem Yz {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a1 b4 e2 ngoal m60 0 0 K []=true)
  (hprop:X.all (fun x=>(Nat.land x b4==x)&&(x != 0)&&(x != b4))=true)
  (hcov:(j2 m60 0 0 K [] b4 (f8 b4 e2 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,Y b4 (B m) K (B m)) :
  a6 b4 K:=by
 have hchkA:=T5 (A:=X) hchk
 have hchk0:=hchkA
 unfold q6 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=o5 b4 e2 (List.range e9)
 have hwf_all:∀ w ∈ f8 b4 e2 [] X,c7 b4 pairs [] w :=
  fun w hw=>K9 (hwf_inpw w hw)
 apply Dm
 apply S6
 apply Dv hchk0 a2
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (f8 b4 e2 [] X):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d3 l,l⟩:e6) ∈
   j2 m60 0 0 K [] b4 (f8 b4 e2 [] X):=by
  unfold j2
  have h1:=Ct (lanes:=[]) hK15 (fun _ h=>by cases h)
   (f8 b4 e2 [] X) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,g1,g6] using hok_l)
  rw [hm60]
  simpa [d3,b8,g1,g6] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d3 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Xd hprop (every m hm) zs hz hp
abbrev ac:=[(7456540,9)]
abbrev ad:=[(22554169365,9)]
abbrev ae:=[(15978300,10)]
abbrev af:=[(31146116957,10)]
abbrev ag:=[(7989150,10)]
abbrev ah:=[(11184810,9)]
abbrev ai:=B 4094
abbrev aj:=B 4091
abbrev ak:=B 4093
abbrev al:=B 4087
abbrev an:=B 3839
abbrev ao:=B 4063
abbrev ap:=B 3967
abbrev aq:=B 2047
abbrev ar:=B 3583
abbrev au:=B 4031
abbrev aw:=B 4079
abbrev ax:=B 3071
abbrev ay:=B 3835
abbrev az:=B 3963
abbrev aF:=B 3831
abbrev aN:=B 2031
abbrev bc:=B 3581
abbrev bd:=B 3959
abbrev be:=B 3067
abbrev bf:=B 3966
abbrev bg:=B 3935
abbrev bh:=B 3838
abbrev bi:=B 2043
abbrev bj:=B 3070
abbrev bk:=B 4027
abbrev bl:=B 3837
abbrev bn:=B 4023
abbrev bo:=B 4030
abbrev bp:=B 3575
abbrev bq:=B 2039
abbrev br:=B 2046
abbrev bs:=B 3965
abbrev bt:=B 3823
abbrev bu:=B 3582
abbrev bv:=B 3999
abbrev bw:=B 3069
abbrev bx:=B 3063
abbrev bz:=B 3039
abbrev bL:=B 2045
abbrev bR:=B 3807
abbrev ca:=B 3579
abbrev cb:=B 3551
abbrev cc:=B 2015
abbrev cd:=2181570690
abbrev ce:=0xfffffffffffffffffffffffffffffffffffffff
abbrev cf:=8726282760
abbrev cg:=17452565520
abbrev ch:=34905131040
abbrev ci:=1090785345
abbrev cj:=4363141380
abbrev ck:=0xfffffffffffffffffffffffff
abbrev cl:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cm:=16515072
abbrev cn:=0x7ffffffffffffffffffffffff
abbrev co:=0x7fffffffffffffff
abbrev cp:=67645734912
abbrev cq:=0xffffffffffffffff
abbrev cr:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cs:=258048
abbrev ct:=16510910
abbrev cu:=24702185495
abbrev cv:=0x20820820820820820820820820820820820820820820820820820820820820820820820820
abbrev cw:=65514495869
abbrev cx:=50478382063
abbrev cy:=33814218719
abbrev cz:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev da:=0x20820820820
abbrev db:=1056964608
abbrev dc:=63366479611
abbrev dd:=0xfffffffffffffff
abbrev de:=0x20820820820820820820820820
abbrev df:=31146116957
abbrev dg:=0x7ffffffff
abbrev dh:=62292471424
abbrev di:=0x820820820820820
abbrev dj:=15978300
abbrev dk:=12763702
abbrev dl:=54774414528
abbrev dm:=28998217755
abbrev dn:=26843547225
abbrev dp:=0x820820820
abbrev dq:=64440487740
abbrev dr:=3747208
abbrev ds:=25088061440
abbrev dt:=0x20820820820820
abbrev du:=63366479552
abbrev dv:=13958644557
abbrev dw:=0x820820820820
abbrev dx:=32723437440
abbrev dy:=21476745217
abbrev dz:=33814343711
abbrev ea:=31146235741
abbrev eb:=0xffffffffffffffffffffffff
abbrev ec:=3225440278
abbrev ed:=64427986185
abbrev ee:=47248583049
abbrev ef:=30253254025
abbrev eg:=14913024
abbrev eh:=26843648025
abbrev ei:=23628177408
abbrev ej:=12763700
abbrev ek:=3560964694
abbrev el:=3229799014
abbrev em:=1086509684
abbrev en:=65514491965
abbrev eo:=60132502665
abbrev ep:=54774411315
abbrev er:=32723437470
abbrev es:=0xfffffffff
abbrev et:=0x20820820820820820
abbrev eu:=0x820820
abbrev ev:=4106408566
abbrev ew:=0x20820820
abbrev ex:=511305630
abbrev ey:=3233976946
abbrev ez:=0x820820820820820820820820820820820
abbrev fa:=64613068169
abbrev fb:=63250341888
abbrev fc:=61218463296
abbrev fd:=31138633565
abbrev fe:=0x820820820820820820
abbrev ff:=511303710
abbrev fg:=53700403200
abbrev fh:=24696156183
abbrev fj:=22554083349
abbrev fk:=20401172499
abbrev fl:=12250030
abbrev fm:=7456540
abbrev fo:=0x219628a39659659659628a38e38e5
abbrev fp:=0x20820820820820820820820820820
abbrev fq:=61203521145
abbrev fr:=37590282240
abbrev fs:=0x820820820820820820820820
abbrev ft:=11811160779
abbrev fu:=7516221440
abbrev fv:=54774411264
abbrev fw:=54526156800
abbrev fx:=41449684992
abbrev fy:=40812306432
abbrev fz:=22554169365
abbrev ga:=0x7fffffffffffff
abbrev gb:=0x40b8875897061088cd5cf74c14e4e165e0605dd59c4d955b5580da495014003
abbrev gc:=116508
abbrev gf:=7516221447
abbrev gg:=15445690
abbrev gh:=64427724040
abbrev gi:=60132240512
abbrev gj:=52626395136
abbrev gk:=51540470912
abbrev gl:=25769902104
abbrev gm:=24702185472
abbrev gn:=20406153216
abbrev gp:=15032442894
abbrev gq:=6922266
abbrev gr:=0x20820820820820820820820
abbrev gu:=7518056455
abbrev gv:=3221237763
abbrev gw:=3221225667
abbrev gx:=7341852
abbrev gy:=42540625920
abbrev gz:=41886314535
abbrev ia:=37590282275
abbrev ib:=37581107235
abbrev ic:=30064887580
abbrev ie:=27924209690
abbrev ig:=26850201600
abbrev ii:=15032443790
abbrev ij:=14909440
abbrev ik:=0x4400304535030f3511ca1891cb7e27a17e34d64954d765c61b65d
abbrev il:=749734656
abbrev im:=3233943616
abbrev io:=2160230912
abbrev ip:=0x300530f31118918b7a17a349549761b61d
abbrev iq:=0x20820820820820820820
abbrev ir:=60144455168
abbrev it:=60132502656
abbrev iu:=39738146853
abbrev iv:=35442266112
abbrev iw:=32220243840
abbrev ix:=30253326345
abbrev iy:=30068245769
abbrev iz:=25088061463
abbrev ja:=25082032128
abbrev jb:=20406076608
abbrev jc:=11811205131
abbrev jd:=6444048384
abbrev je:=0x5845c25435054804c144e2c85a25205615e349e4df5d475a
abbrev jf:=3214600
abbrev jg:=0xfffff
abbrev jh:=0x20820
abbrev ji:=0x300530f31188a80878984b8c67c78e17a349549761b61d
abbrev jj:=477103872
abbrev jk:=238608398
abbrev jl:=36516137088
abbrev jm:=22554169344
abbrev jn:=16106189775
abbrev jo:=10740040320
abbrev jp:=3561017366
abbrev jq:=3233976896
abbrev jr:=114716
abbrev js:=1077989972
abbrev jt:=0xffffffff
abbrev ju:=0x69d09c51921b39a8182110d054d24f24e84c08b10a5871090c888682302249f0210201055c1083517516515
abbrev jv:=7456512
abbrev jw:=233016
abbrev jx:=15445632
abbrev jy:=64427982857
abbrev jz:=45097331328
abbrev ka:=43620764160
abbrev kb:=37590141155
abbrev kc:=37590138915
abbrev kd:=31146115101
abbrev ke:=30236214664
abbrev kf:=30068180233
abbrev kg:=28998108891
abbrev kh:=27924209664
abbrev kk:=25772761097
abbrev kl:=22548664341
abbrev km:=21527076864
abbrev kn:=21480161280
abbrev ko:=16106188815
abbrev kp:=13958697805
abbrev kq:=0x820820820820820820820820820
abbrev kr:=6442475526
abbrev ks:=15441978
abbrev kt:=11717420
abbrev ku:=11537196
abbrev kv:=339788310
abbrev kw:=234881934
abbrev kx:=171517320
abbrev ky:=5324820
abbrev kz:=0x28a289a8a25a28968a289e5a228a8928a288e38a28a28a59659659659a69a69a69a69a69a6
abbrev la:=7633633728
abbrev lc:=53700198400
abbrev ld:=5368729605
abbrev lf:=48330365805
abbrev lg:=45097331370
abbrev lh:=42540466215
abbrev li:=40358903808
abbrev lj:=37581107200
abbrev lk:=3560984576
abbrev ll:=33286123551
abbrev lm:=3225456658
abbrev ln:=28998108864
abbrev lp:=2487222806
abbrev lq:=22906490880
abbrev lr:=20406076627
abbrev lu:=19332071442
abbrev lv:=16110121935
abbrev lw:=12884902668
abbrev lx:=11814044352
abbrev ly:=1086509108
abbrev lz:=1077936724
abbrev ma:=0x14244e2c88e05d475a
abbrev mb:=7454748
abbrev md:=511182750
abbrev me:=5058579
abbrev mf:=0x9a15d01811c0db059
abbrev mg:=12249984
abbrev mh:=11012778
abbrev mi:=0x3ffff
abbrev mj:=7516221895
abbrev ml:=5368709445
abbrev mm:=60129775160
abbrev mo:=51540467713
abbrev mq:=46182173419
abbrev mr:=45108169386
abbrev ms:=44711283264
abbrev mt:=44034333248
abbrev mu:=30072225820
abbrev mv:=23997276160
abbrev mw:=23997186048
abbrev mx:=23622410240
abbrev my:=20406153235
abbrev mz:=16357786560
abbrev nc:=16110120975
abbrev nd:=15267267470
abbrev nf:=15032386446
abbrev ng:=0x2443c28455406c12d044e84f8d15cc74d2c888b5867078e051e69f5d461375a
abbrev nh:=49932
abbrev ni:=1863687
abbrev nj:=13581555
abbrev nl:=0x79d8d87dc89985b81a8cb78688a7c78498083113507a37e24974d6005044
abbrev nm:=0x5536d98478cb7c978688a8080c13cd
abbrev nn:=0x8120778c80d7ce84f8908d17927d38148558968d77988197da85b89c8dd
abbrev np:=0x4400304535030f3511ca1891cb4e25204a15a355e5df5d64d765c61b65d
abbrev nq:=0x8421028e24f2d118c1cd82251669c
abbrev nr:=939757056
abbrev ns:=7633661959
abbrev nt:=7633633287
abbrev nv:=704645802
abbrev nx:=477216768
abbrev ny:=3233943602
abbrev nz:=3221245958
abbrev oa:=167772810
abbrev ob:=6817434
abbrev oc:=62159822400
abbrev od:=60144451584
abbrev oe:=57996435456
abbrev og:=45108341376
abbrev oh:=45108338688
abbrev oi:=38168309760
abbrev oj:=37580966115
abbrev ol:=33806219200
abbrev oo:=32723558400
abbrev oq:=31146233885
abbrev os:=31138514781
abbrev ot:=27924104858
abbrev ou:=25087967255
abbrev ov:=23622410262
abbrev ow:=15032443776
abbrev ox:=14176748352
abbrev oy:=13844480
abbrev oz:=0x29020e24f2d118c1cd
abbrev o0:=0xc02463cc5526d885e
abbrev o8:=0x208e1863924924921
abbrev pa:=2662410
abbrev pb:=630458688
abbrev pc:=339787798
abbrev pd:=171515912
abbrev pe:=7635468295
abbrev pf:=7518056448
abbrev pg:=174762
abbrev ph:=15974460
abbrev pk:=62159818752
abbrev pl:=60297388032
abbrev pm:=55848419328
abbrev pn:=50175937454
abbrev po:=46182173376
abbrev pp:=46170901227
abbrev pt:=44711280640
abbrev pu:=44034165312
abbrev pv:=42540468672
abbrev pw:=38656548865
abbrev px:=38168168640
abbrev py:=37590141120
abbrev ra:=37077649536
abbrev rb:=32220120960
abbrev rc:=32212379550
abbrev rd:=31138633536
abbrev re:=30236214656
abbrev rf:=30064887552
abbrev rg:=30064837897
abbrev rh:=28991139867
abbrev ri:=28353601536
abbrev rj:=27917393946
abbrev rk:=20719939603
abbrev rl:=16357786575
abbrev rm:=10905191040
abbrev rn:=0x30418248360578128e58f71188d50968b8074e16636d7
abbrev ro:=0x2443c28455406c121081150c68d88b5867075de75f613
abbrev rp:=172074
abbrev rq:=0xd26d48532563d714c74e8cd2d0602781184708887660
abbrev rr:=99864
abbrev rt:=681576960
abbrev ru:=58254
abbrev rv:=503439390
abbrev rx:=477218560
abbrev ry:=436209306
abbrev rz:=340869120
abbrev sc:=28679
abbrev sd:=14380416
abbrev se:=10652160
abbrev sf:=0xffffffffffffff
abbrev sg:=0x3c438240344534030124a1c68627de5564d26dc658
abbrev sh:=0x20728b39f3604234623e131e51359708110569971d
abbrev si:=7989150
abbrev sj:=5591061
abbrev sk:=5326080
abbrev sl:=3229765670
abbrev sn:=3221279302
abbrev so:=3146508
abbrev sp:=2952953856
abbrev sq:=2487222784
abbrev sr:=1073795668
abbrev ss:=67628687360
abbrev su:=66537905984
abbrev sv:=65447116800
abbrev sw:=62292471482
abbrev sx:=57358
abbrev sy:=53700403250
abbrev s2:=48330181485
abbrev s3:=46182349504
abbrev s4:=45801802410
abbrev s5:=41886314496
abbrev s6:=40812306470
abbrev s7:=40812150822
abbrev s8:=39738298405
abbrev s9:=35987263488
abbrev ta:=35433615393
abbrev tb:=32220120990
abbrev tc:=29444015808
abbrev td:=28991031003
abbrev te:=19332145152
abbrev tf:=15036113806
abbrev tg:=14646775
abbrev th:=145635
abbrev ti:=13048896
abbrev tj:=11814044363
abbrev tk:=102425
abbrev tm:=0x7166946d5757612653
abbrev tn:=0x61b61a30f30e1891887a17a0003002495494
abbrev tp:=0x5dd59c4d955b49851a
abbrev tq:=0x5845025435c54804c158a5085495cb4864c7
abbrev tr:=0x49561b1897a100330f
abbrev ts:=973319808
abbrev tu:=939753472
abbrev tv:=822284288
abbrev tw:=5592405
abbrev tx:=409042944
abbrev ty:=352407552
abbrev tz:=234938382
abbrev ua:=1864135
abbrev ub:=171450376
abbrev uc:=117440967
abbrev ud:=117440960
abbrev ue:=0xdb01815d11c09a059
abbrev uf:=0x9a29a59659659659659659659238e38e5
abbrev ug:=7633633735
abbrev uh:=7518056896
abbrev ui:=7518028231
abbrev uj:=7518028224
abbrev uk:=7518027783
abbrev ul:=5452615680
abbrev um:=1022607360
abbrev uo:=87381
abbrev uq:=67158022
abbrev ur:=0xa25968a68a69a659649628e39a4925
abbrev ut:=0x8a28a2
abbrev uu:=0x820820820820820820820820820820
abbrev uv:=0x49588a8087898468cb7c700330f61b
abbrev uw:=0x49561b7c78cb78984688a80800330f
abbrev ux:=0x2c88e06537546977166d561214244e
abbrev uy:=0x14244e2c88e07167546d5697612653
abbrev uz:=822287424
abbrev va:=798723
abbrev vb:=647498112
abbrev vc:=511303680
abbrev vd:=503441310
abbrev ve:=436314138
abbrev vf:=391999488
abbrev vg:=203889
abbrev vh:=201327372
abbrev vi:=64340868859
abbrev vj:=62292467770
abbrev vk:=62292467712
abbrev vl:=61069299200
abbrev vm:=61069295616
abbrev vn:=57811619840
abbrev vo:=53700198450
abbrev vp:=51540131840
abbrev vq:=47248050441
abbrev vr:=46892494848
abbrev vs:=46171077355
abbrev vt:=44023585385
abbrev vu:=40802344960
abbrev vv:=38706880512
abbrev vw:=38168312000
abbrev vx:=38168309795
abbrev vy:=37590284515
abbrev vz:=36507361314
abbrev wc:=33286125535
abbrev wd:=32715694080
abbrev we:=30541987840
abbrev wf:=30072227584
abbrev wg:=30068516224
abbrev wh:=30064885788
abbrev wi:=30064844809
abbrev wj:=30064837888
abbrev wk:=28998217728
abbrev wl:=27924104832
abbrev wm:=27917289114
abbrev wn:=26172458496
abbrev wo:=25776096768
abbrev wp:=25082032151
abbrev wq:=24702186967
abbrev wr:=24702186944
abbrev wt:=21527076865
abbrev wu:=20401094675
abbrev wv:=19634061312
abbrev ww:=19629416448
abbrev wx:=18543280128
abbrev wy:=18538823697
abbrev wz:=18253612113
abbrev xc:=16361718735
abbrev xd:=16106128335
abbrev xe:=15267267456
abbrev xf:=15032442880
abbrev xg:=13086229248
abbrev xh:=12888842633
abbrev xi:=12888048396
abbrev xj:=12884910472
abbrev xk:=10740080640
abbrev xl:=0x9628a39659659659628a38e38e5
abbrev xm:=0x8668a49659659659659228a38e3
abbrev xn:=0x269a29659659659659648e38e5
abbrev xo:=0x268a49659659659659228a38e3
abbrev xp:=0x249249248a38648e49238e3863
abbrev xq:=0x218a29249269a69a48a68669a6
abbrev xr:=8569382
abbrev xt:=6391296
abbrev xu:=5857302
abbrev xv:=3728270
abbrev xw:=3727374
abbrev xx:=3680648
abbrev xy:=0x228a2
abbrev xz:=7635468743
abbrev ya:=7516192775
abbrev yb:=5453905920
abbrev yc:=4296810497
abbrev yd:=4294975489
abbrev ye:=3833745408
abbrev yf:=3560984598
abbrev yg:=3221278742
abbrev yh:=3221226050
abbrev yi:=3221225538
abbrev yj:=29127
abbrev yk:=229432
abbrev yl:=2151727616
abbrev ym:=2147533318
abbrev yn:=14683648
abbrev yo:=13847808
abbrev yp:=1082315364
abbrev yq:=0xa28a298e39659a29268e6967
abbrev yr:=0x8e18a29249a69a69a38e1861
abbrev yu:=0x7ffffffffffffffffffffff
abbrev yv:=0x239a79e59659e79a28a69e3
abbrev yw:=0x238e18648619238a28a28a2
abbrev yx:=0x218a29249a69a69a38e1861
abbrev yy:=885178368
abbrev yz:=86037
abbrev zd:=855850227
abbrev ze:=704815104
abbrev zf:=647498150
abbrev zg:=469876736
abbrev zh:=374956032
abbrev zi:=339739158
abbrev zj:=301991058
abbrev zk:=238551950
abbrev zl:=171443592
abbrev zm:=0x8a49a69a68668a4921866
abbrev zn:=0x820820820820820820820
abbrev zo:=9701733
abbrev zp:=7989120
abbrev zq:=6293016
abbrev zr:=143395
abbrev zt:=0x248629249248e49248e2
abbrev zu:=0x238638628a28628e28a1
abbrev zv:=0x208648619238a28a28a2
abbrev zw:=(gn,6)
abbrev zx:=(fu,5)
abbrev zy:=(dn,6)
abbrev zz:=(ky,5)
abbrev L0:=(gq,6)
abbrev L8:=(dv,7)
abbrev St:=(sx,5)
abbrev aa0:=(jw,6)
abbrev aa1:=(jm,6)
abbrev aa2:=(jd,5)
abbrev aa3:=(fk,6)
abbrev aa4:=(kn,5)
abbrev aa5:=(ig,6)
abbrev aa6:=(gu,7)
abbrev aa7:=(gf,6)
abbrev aa8:=(fq,9)
abbrev aa9:=(fm,8)
abbrev ab0:=(fh,9)
abbrev ab1:=(df,10)
abbrev ab2:=(mh,6)
abbrev ab3:=(lr,8)
abbrev ab4:=(kr,5)
abbrev ab5:=(jc,6)
abbrev ab6:=(iu,6)
abbrev ab7:=(ib,6)
abbrev ab8:=(gx,7)
abbrev ab9:=(fz,8)
abbrev ac0:=(fv,8)
abbrev ac1:=(eh,6)
abbrev ac2:=(eg,6)
lemma d9:X.all (fun x=>(Nat.land x b4==x)&&(x != 0)&&(x != b4))=true:=by decide +kernel
lemma e1:X.Nodup:=by decide +kernel
abbrev Wj:List (ℕ×ℕ):=[]
abbrev Wk:=[(fj,6)]
abbrev Up:List (ℕ×ℕ):=[]
abbrev Uq:List (ℕ×ℕ):=[]
abbrev Ur:=[(oa,5),(2730,4)]
abbrev Us:=[aa4]
abbrev Ut:List (ℕ×ℕ):=[]
abbrev Uu:=[(zp,7),(ow,7),aa2,(mx,5),(kh,8),(ei,8),(xk,5),(27917393920,5),(xf,5)]
abbrev Uv:=[(dx,11)]
abbrev Uw:=[(pt,5),(ka,5)]
abbrev Ux:=[(kw,8),(ry,8),(gx,8),(jj,8)]
abbrev Uy:=[(md,11)]
abbrev Uz:=[(jo,5),(wo,5)]
abbrev Va:=[(ka,5),(oa,5),(42949675560,5),(rm,5),(nv,7),(45097159338,7)]
abbrev Vb:=[ab8,(lw,5),(rb,7),(so,5),(nf,7),(ot,9)]
abbrev Vc:List (ℕ×ℕ):=[]
abbrev Vd:=[(ob,7),(vh,5),(kw,7),(ry,7),(jj,7),ab8]
abbrev Ve:=[(tb,10),(kw,7),ab8,(xe,8),(xg,5),(lw,5),(vh,5),(md,10)]
abbrev Vf:=[(kh,8),(jv,7),(ei,8),(wl,8),(ow,7)]
abbrev Vg:=[(dx,11)]
abbrev Vh:=[(jj,8)]
abbrev Vi:=[(xe,8)]
abbrev Vj:List (ℕ×ℕ):=[]
abbrev Vk:=[(rb,7),(xg,5),(wo,5),(jj,7),(204473088,5),(408946176,5),(wn,5)]
abbrev Gd:=[(so,5),(tb,10),(md,10),(kw,7),ab8,(nd,9),(wn,5),(dx,10),(oa,5),(vh,5),(lw,5),(zq,5),(ry,7),(28353496730,9)]
abbrev Ge:List (ℕ×ℕ):=[]
abbrev Gf:List (ℕ×ℕ):=[]
abbrev Gg:=[(pt,5),(s9,5),(tu,5),(53435633664,7),(tv,5)]
abbrev Gh:=[(pk,9),(tu,5),(ms,8),(687868480,5),(uz,7),(nr,7),(553785408,5),(ka,5)]
abbrev Gi:List (ℕ×ℕ):=[]
abbrev Gj:List (ℕ×ℕ):=[]
abbrev Gk:=[zx,ab4,(gv,5)]
abbrev Gl:List (ℕ×ℕ):=[]
abbrev Gm:List (ℕ×ℕ):=[]
abbrev Gn:=[(fr,7),(iv,5),(lj,5),(vz,5),(ta,5),(ib,8),(9318435,6),(36516274176,4),(zr,5)]
abbrev Go:List (ℕ×ℕ):=[]
abbrev Gp:List (ℕ×ℕ):=[]
abbrev Gq:=[(rf,4)]
abbrev Gr:=[(dv,6)]
abbrev Gs:List (ℕ×ℕ):=[]
abbrev Gt:=[(gc,6),(rf,4),(wh,5)]
abbrev Gu:List (ℕ×ℕ):=[]
abbrev Gv:=[(dv,6),zy,(22548578325,4),(1365,4),(1820,4)]
abbrev Gw:=[(nr,7)]
abbrev Gx:=[ac1,(gc,6),(dv,6),zy,(kl,6),(uo,6),(rd,5),(ml,4),(kp,7),(ic,7),(rr,4),(os,7),(ic,8)]
abbrev Gy:=[ac1,(gc,6),(dv,6),zy,(kl,6),(uo,6),(rd,5),(ml,4),(kp,7),(ic,7),(rr,4),(os,7),L8,(20805,5),(ld,5)]
abbrev Gz:=[ac1,(gc,6),(dv,6),zy,(kl,6),(uo,6),(rd,5),(ml,4),(kp,7),(ic,7),(rr,4),(os,7)]
abbrev Ha:=[(gq,7),(ij,5),(rp,5)]
abbrev Hb:=[(fg,6),(ie,9),(oh,6),(ij,5),(vz,5),(yk,5),(45097328682,7),(ks,8)]
abbrev Hc:=[(ie,9),ac1,(11811205120,5),(jc,7),(me,7),aa5]
abbrev Hd:=[(lc,4)]
abbrev He:=[(vo,5),(53687296050,6)]
abbrev Hf:=[(gp,6),(ru,6),(ow,6),(nf,6)]
abbrev Hg:=[(ii,8),(rj,6),(gc,6),(ic,7),(rr,4),(wm,6),(27917395610,7)]
abbrev Hh:=[(oy,5)]
abbrev Hi:=[(15978240,9)]
abbrev Hj:=[(eg,7),(yk,5),(ij,5),ab8,(jw,7),(gc,7),(kt,8)]
abbrev Hk:=[(jv,8)]
abbrev Hl:=[(jv,7),zz,(gx,6),(sk,5)]
abbrev Hm:=ac
abbrev Hn:=[(jv,7),(gx,6),(se,5),(ij,5),(sk,5),(eg,7)]
abbrev Ho:List (ℕ×ℕ):=[]
abbrev Hp:=[(pf,5),(1864128,4),(uj,4)]
abbrev Hq:List (ℕ×ℕ):=[]
abbrev Hr:=[(vb,4)]
abbrev Hs:=[(pg,6),ab2,(xv,7),(rp,5),(mg,7),(10119590,5),(11184768,5)]
abbrev Ht:=[(si,9),L0,(xv,7),(jv,7),(jx,8),ab2,(dj,10),(fl,9),(mg,7),(sd,7)]
abbrev Hu:=[(si,9),L0,(xv,7),(jv,7),(jx,8),ab2,(dj,10)]
abbrev Hv:=[zz,(gq,7),(mb,7),(vc,8),(pa,5),(jr,5),St,(tx,5),(402751512,5),(rv,8)]
abbrev Hw:=[(fl,10)]
abbrev Hx:=ac
abbrev Hy:=[(119304192,4),(fx,7),(fy,7),(fr,6),(7635496960,7)]
abbrev Hz:=[(gg,10)]
abbrev Ia:=[aa2,(lj,5),zx,(vu,5),(fy,7)]
abbrev Ib:=ah
abbrev Ic:=[(fg,8)]
abbrev Id:=[(jb,6),zw,(fr,7),(gj,7),(lj,5)]
abbrev Ie:=[(fg,7),(gj,6),(jb,7),zw]
abbrev If:=[St,(xf,5),ab4]
abbrev Ig:=[(fr,8)]
abbrev Ih:=[(fr,7),zw,(jb,6),(iv,5),(jl,5),(lj,5),(fg,7)]
abbrev Ii:=ag
abbrev Ij:=[aa0,ac2,(ob,7),(ku,7)]
abbrev Ik:=[(mb,8)]
abbrev Il:List (ℕ×ℕ):=[]
abbrev Im:=[(gp,7),(6442475904,5),(ru,7),ab4]
abbrev In:=ac
abbrev Io:=[(ij,5),(yk,5),(oy,5),(mb,7)]
abbrev Ip:=[(jw,7),(eg,7),(ph,8),(kt,8)]
abbrev Iq:=[(ph,8),aa9,(kt,8),(oy,5),(ij,5),(jr,5),(jv,6)]
abbrev Ir:=[(ft,6),(11814043659,4),(lx,5)]
abbrev Is:=[(xw,5),(tz,6)]
abbrev It:=[St,(rp,5),(mg,7),(kt,8)]
abbrev Iu:=[(gq,7),(dj,10),(rp,5),St,(sd,7),(jx,7),(zp,7),(fl,9),(mg,7)]
abbrev Iv:=ae
abbrev Iw:=ag
abbrev Ix:=[ab2,(pg,7),(jw,7),(ks,8)]
abbrev Iy:=[(gg,10)]
abbrev Iz:=ac
abbrev Ja:List (ℕ×ℕ):=[]
abbrev Jb:=[(pt,5),(ze,4),(45801799680,5),(s9,5),(38168166400,5),(oi,7)]
abbrev Jc:=ah
abbrev Jd:=[(ob,6),(xu,6),(jr,5),(jw,7),(ru,7)]
abbrev Je:=[(gg,9),(si,9),ab2,L0,(ru,6),(jx,7),(rp,5),(yo,5),(fl,9),(mg,7),(pg,6)]
abbrev Jf:=ag
abbrev Jg:=ah
abbrev Jh:=ae
abbrev Ji:=[(nx,6)]
abbrev Jj:=[ac2,aa0,aa9,(3640,4),(ku,6),(kt,7),(ph,7)]
abbrev Jk:List (ℕ×ℕ):=[]
abbrev Jl:=[St,(pa,5),(mb,6),(xu,6),(ve,6),L0]
abbrev Jm:=[(dj,9),ab2,(pg,6),(ph,7),(se,5),(11182122,6),(ks,8),(14377014,6),(fl,9)]
abbrev Jn:=[(xw,5)]
abbrev Jo:=[(zg,5),(jk,6),(zh,5),(ve,6),(rv,8)]
abbrev Jp:=[(zg,5),(jk,6),(zh,5),(ve,6)]
abbrev Jq:=[(dj,9),(si,9),(nh,5),zz,(jv,6),(gx,6),(fl,9)]
abbrev Jr:=ae
abbrev Js:=[aa9,(gg,9),L0,(mb,6),(jv,6),(ku,6),(xw,5),aa0,(pg,6),(yo,5)]
abbrev Jt:=[(dn,8)]
abbrev Ju:=[L8,(dn,7),(kd,7),ab8]
abbrev Jv:=[(dv,8)]
abbrev Jw:=[L8,(dn,7),(fj,6),(1311045,5),(so,5),(lw,5),(ml,5),(kd,7),(wz,5),(fj,7)]
abbrev Jx:=[L8,(so,5),(dn,7),(ml,5),(lw,5),(1311045,5),(kd,7)]
abbrev Jy:=[ab1,(14114165,10)]
abbrev Jz:=[(se,5),(iv,5),(ta,5),(mt,8),(vt,8),(s2,10),(kt,8)]
abbrev Ka:=[(se,5),(iv,5),(ta,5),(mt,8),(vt,8),(s2,10)]
abbrev Kb:=[(lf,11)]
abbrev Kc:=[ab8,(dj,10),(mu,7),(ku,7),(ir,8),(ic,8),(mm,8)]
abbrev Kd:=[(dq,11)]
abbrev Ke:=ac
abbrev Kf:=ac
abbrev Kg:=ac
abbrev Kh:=ad
abbrev Ki:=ac
abbrev Kj:=[ab9,L8,(fj,6),aa1,(20805,5),(nh,5),(ld,5),aa9,(tw,8),(gx,6)]
abbrev Kk:=[(ea,11)]
abbrev Kl:=ae
abbrev Km:=[(dq,11)]
abbrev Kn:=[(kc,7),(nt,7),(fx,7),(li,7)]
abbrev Ko:=[(fq,10)]
abbrev Kp:=[(fc,10)]
abbrev Kq:=[(we,7),(pm,5),(vm,5),(um,7)]
abbrev Kr:=[(dj,9),(pm,5),(ir,7),(64440483900,8),(47256177452,7),(mm,7)]
abbrev Ks:=[(mu,8),aa9]
abbrev Kt:=[(eg,7),(ic,8)]
abbrev Ku:=[(ug,8),(pe,7),(ui,7)]
abbrev Kv:=[(30072227612,9)]
abbrev Kw:=[(dj,9),(mu,7),(mm,7),(ir,7),(47256174636,4),(ku,6),(od,5),(pm,5)]
abbrev Kx:=[(iu,7),(fj,7),aa8,(fc,9),(oq,9),ac1,aa1,(dq,10)]
abbrev Ky:=af
abbrev Kz:=[(tw,8),aa9,ab9,aa8,(fd,9),(kp,7),aa0,aa5,(vg,6),ac2,zy,(zo,6),ab6,(gj,6),(mt,7),(fc,9),(od,5),ab1]
abbrev La:=[(tw,8),aa9,ab9,aa8,(fd,9),(kp,7),aa0,aa5,(vg,6),ac2,zy,(zo,6),ab6,(gj,6),(mt,7),(fc,9),(od,5)]
abbrev Lb:=[(kl,7),(ya,5),(gv,5),(ld,5),(sc,5),(wu,5),(yz,5),(fk,7),(ov,6)]
abbrev Lc:=[aa4,zx,aa2,zw,aa1,(6124992,7)]
abbrev Ld:=[(zd,9),(s3,10),(mq,10),(ks,8),(tg,11),(ct,11),(su,12),(vx,9),(pv,10),(49404185518,9),(vn,9),(s9,5),(44034162688,5),(pt,5),(fx,6),(iv,5),ab2,(fl,9),(56922427445,9),(9318435,6)]
abbrev Le:=[(ya,5),(gw,5),(gv,5),(ld,5),(20805,5),(sc,5),(7516193223,7),(yj,7)]
abbrev Lf:=[L8,St,(ru,7),ab5,(mj,9)]
abbrev Lg:=[(px,8)]
abbrev Lh:=[(6123543,9)]
abbrev Li:=ad
abbrev Lj:=[(me,7),aa3,aa2,aa4,zx,zw,(va,5),zz,(sc,5),(yz,5),(sj,7),(ei,8),ab4]
abbrev Lk:=[(me,7),aa3,aa2,aa4,zx,zw,(va,5),zz,(sc,5),(yz,5),(sj,7),(gm,9)]
abbrev Ll:=[(me,7),(sj,7),aa4,zx,zw,(gv,5),zz,(yz,5),(sc,5)]
abbrev Lm:=[(ou,10),(wp,10),(cu,10),(lq,8),(rk,8),(yb,5),(wv,5),(wx,5),(ww,5),(wy,5),(nt,7),(mw,7),(ns,9),(mv,9),(ds,10),(fj,8)]
abbrev Ln:=[(ou,10),(wp,10),(cu,10),(lq,8),(rk,8),(yb,5),(wv,5),(wx,5),(ww,5),(wy,5),(nt,7),(mw,7),(ns,9),(mv,9),(ds,10)]
abbrev Lo:=[(ri,8)]
abbrev Lp:=[(ri,8)]
abbrev Lq:=[(45801971712,7),(fw,7)]
abbrev Lr:=[(og,9),(fg,7),(jx,8),(jl,5),(te,5),(kh,8),(wl,8)]
abbrev Ls:=[(dh,11)]
abbrev Lt:=[(jb,7),(gj,8),(ti,8),(37590284480,9)]
abbrev Lu:=[(dl,11)]
abbrev Lv:=[(fc,11)]
abbrev Lw:=[(45108169344,8),(eg,8),(kh,8)]
abbrev Lx:=[(dh,11)]
abbrev Ly:=[aa2,(vu,5),(fx,8),(fy,8),(7633661952,7),(oi,7)]
abbrev Lz:=[(fc,11)]
abbrev Ma:=[(py,7),ac0,(jl,5),(gj,7),(te,5),(jb,7),(13581504,8)]
abbrev Mb:=[(te,5),(jl,5),(8788032,5),(dl,10),(13045760,5),(po,9),(ti,7),(25776193536,5),(42960161280,5),(4527168,5),(iv,5),(eg,7),(ig,7),(pu,7),(ln,9),(wk,9),(fc,10)]
abbrev Mc:=[ab0,(dn,8),(gc,7),(uo,7),(gl,5),(jr,5),(ov,6),(1625,5)]
abbrev Md:=[(so,5)]
abbrev Me:List (ℕ×ℕ):=[]
abbrev Mf:=[St,(167813130,5),(102236166,4)]
abbrev Mg:=[(mh,8),(ku,8),(12061568,6),(166440,5),(nh,5),(2622090,5),(2860,5),(ru,7),(mg,8),(pg,7)]
abbrev Mh:=[(vs,10),(og,9)]
abbrev Mi:=[(eh,7),(gl,5),St,ab5,ab0,(rj,7)]
abbrev Mj:=[(eh,7),(gl,5),St,ab5,ab0]
abbrev Mk:=[(vy,10)]
abbrev Ml:=[(s3,10),(s2,10)]
abbrev Mm:=[(mr,9),(fl,10)]
abbrev Mn:=[(fv,9)]
abbrev Mo:=[(ib,8)]
abbrev Mp:=[(fv,9)]
abbrev Mq:=[ac0,(gv,5),(me,7),(200753,5),(va,5),zw,aa3]
abbrev Mr:List (ℕ×ℕ):=[]
abbrev Ms:=[(ni,6)]
abbrev Mt:=[L8,(ua,7),(ui,7),(tf,9),(jn,10),(uh,7),(gu,9)]
abbrev Mu:List (ℕ×ℕ):=[]
abbrev Mv:=[aa7,(pf,5),(uk,5),(ni,5)]
abbrev Mw:=[aa6,L8,(ua,7),(ui,7),(tf,9),(jn,10)]
abbrev Mx:=[(lv,11)]
abbrev My:=[(po,9)]
abbrev Mz:=[(ko,9)]
abbrev Na:=[(mr,9)]
abbrev Nb:=[(ia,9)]
abbrev Nc:=[(mj,9)]
abbrev Nd:=[aa6,(fr,6),ab6,(ni,5),aa7,(s6,7),(fy,6),(kc,6),ab7,(s8,7),ab4,(fy,7),(zr,5)]
abbrev Nf:=[aa6,(fr,6),ab6,(ni,5),aa7,(s6,7),(fy,6),(kc,6),ab7,(s8,7),(ia,9)]
abbrev Ng:=[aa6,(fr,6),ab6,(ni,5),aa7,(s6,7),(fy,6),(kc,6),ab7,(s8,7)]
abbrev Nh:=[(jz,6),(lg,8),(xd,8),(kb,8),(ua,7),aa7,(zo,6),(fy,6),ab6,(th,6),(fr,6),(dv,6),(oh,6),(pu,6),(gz,9),(11184768,5),(pf,5)]
abbrev Ni:=ad
abbrev Nj:=ad
abbrev Nk:=ad
abbrev Nl:=[(31138631709,9)]
abbrev Nm:=[(mu,7),(ld,5),zz,aa1,(fj,6),ab9,ab6]
abbrev Nn:=[(ja,9)]
abbrev No:=[(ja,9)]
abbrev Np:=[(lq,8),(ty,5),(rz,5),aa2,aa4,zx,zw,(vf,8),(ja,8),aa1,(mv,9)]
abbrev Nq:=[(lq,8),(ty,5),(rz,5),aa2,aa4,zx,zw,(vf,8),(ja,8),aa1,(gm,9)]
abbrev Nr:=[(lq,8),(ty,5),(rz,5),aa2,aa4,zx,zw,(vf,8),(ja,8),aa1]
abbrev Ns:=[(rl,10),(kg,10)]
abbrev Nt:=[ab1,(31632656192,10)]
abbrev Nu:=[(nd,9),(ot,9)]
abbrev Nv:=[L8,(pe,8),(mz,9),(119275975,7),(zk,7),(rl,10),(15270937472,7)]
abbrev Nw:=[(xc,11)]
abbrev Nx:=[ab1,(tc,9)]
abbrev Ny:=[(mz,9)]
abbrev Nz:=[(ln,9)]
abbrev Oa:=af
abbrev Ob:=af
abbrev Oc:=[(kg,10)]
abbrev Od:=[(jb,6),(ug,8),ab3,(xd,8),(td,8),(28998107163,7),zy,(la,6),(wm,6),(nt,6),(mw,6),(ox,6),(22906404864,6),(357827904,6),(jj,6),(kw,6),(ob,6),(26850100800,6),(gx,6),(15267266574,5),(ou,9),(27924103194,5)]
abbrev Oe:=[(cx,12),(iw,10),(en,11),(tg,11),(po,9),(mz,9),(cy,12)]
abbrev Of:=[(ko,10)]
abbrev Og:=[(6389784,4),(pa,5),(gl,5)]
abbrev Oh:=[(rx,9)]
abbrev Oi:=ac
abbrev Oj:=[(ff,10)]
abbrev Ok:=[(md,10)]
abbrev Ol:=ac
abbrev Om:=[(rx,8),(si,9),(nh,5),(201376512,5),zz,(tz,6),(zk,7),(rv,8)]
abbrev On:=[L8,(mz,9),(pe,8),(tg,11),(ii,8),(jn,10),(su,12),(wd,8),(ns,9),(10385895,9),(ex,11),(en,11),(nh,5),(kw,6),(mw,6),(tz,6)]
abbrev Oo:=[(oe,9),(mv,9),(mx,5),(fw,7),(40812150784,5),(fx,7),(41439723520,5),(fb,9),(vk,9),(50176122880,10)]
abbrev Op:=[ab0,(mj,9),(24702092759,10),ab3,(wz,5),(uo,8)]
abbrev Oq:=[(my,9)]
abbrev Os:=[(wk,9)]
abbrev Ot:=[(fk,8)]
abbrev Ou:=[(fk,7),(ie,8),(wu,5),(gl,5),(me,6),(eh,7),(va,5)]
abbrev Ov:=[ab0,ab1,(14114165,10),(52613550129,7),(pv,10),(46892321515,10)]
abbrev Ow:=[(oq,11)]
abbrev Ox:=[(ff,11)]
abbrev Oy:=[(nc,11)]
abbrev Oz:=[(oo,11)]
abbrev Pa:=[(ko,10)]
abbrev Pb:=[(ie,9),(ty,5),ac1,(ds,10),(ff,10),aa5,(xk,5),(pa,5),(nx,7),(sj,7),(mb,7),(jr,5),(sc,5),(14176800768,6),(ko,9)]
abbrev Pc:=[(tg,11),ab0,(mj,9),ab1,(ct,11),(kg,10),(jw,7),(ov,6),(rc,9)]
abbrev Pd:=[(jv,7)]
abbrev Ev:=[(62277267072,8),(fg,7)]
abbrev Ew:=[(ir,8)]
abbrev Ex:=[(jz,6),(lc,4),(xt,4),(yn,4),(fg,6),(oh,6),ac2,(ir,7),(jx,8)]
abbrev Ey:=[(jz,6),(lc,4),(xt,4),(yn,4),(fg,6),(oh,6),ac2,(ir,7),(og,9)]
abbrev Ez:=[(jz,6),(lc,4),(xt,4),(yn,4),(fg,6),(oh,6),ac2,(ir,7)]
abbrev Fa:=[(vk,9),(vs,10)]
abbrev Fb:=[(s3,10),(mq,10)]
abbrev Fc:=[(gg,10),(62277267130,10)]
abbrev Fd:=[(ln,9),(dm,10)]
abbrev Fe:=[(dl,10)]
abbrev Ff:=[(ia,9)]
abbrev Fg:=[(mq,10)]
abbrev Fh:=[ab5,ac0,(pp,8),(rh,8),(lg,8),(dh,9),aa8,zy,aa5,(th,6),L0,(vg,6),aa0,aa3,ab3,(gg,9),(nj,9),ab7,(ep,10)]
abbrev Fi:=[ab5,ac0,(pp,8),(rh,8),(lg,8),(dh,9),aa8,zy,aa5,(th,6),L0,(vg,6),aa0,aa3,ab3,(gg,9),(nj,9),ab7,(kg,10)]
abbrev Fj:=[ab5,ac0,(pp,8),(rh,8),(lg,8),(dh,9),aa8,zy,aa5,(th,6),L0,(vg,6),aa0,aa3,ab3,(gg,9),(nj,9),ab7,(vy,10)]
abbrev Fk:=[ab5,ac0,(pp,8),(rh,8),(lg,8),(dh,9),aa8,zy,aa5,(th,6),L0,(vg,6),aa0,aa3,ab3,(gg,9),(nj,9),ab7]
abbrev Fl:=[ab0]
abbrev Fm:=[(gm,9)]
abbrev Fn:=[zw,zx,(gv,5),(mx,5),(lu,5),ab4,(my,8),aa6]
abbrev Fo:=[aa6,(fj,7),(me,7),ab0,(gm,8)]
abbrev Fp:=[(lu,5),zz,(20406075411,7),(sj,7),(gm,9)]
abbrev Fq:=[aa1,ab9,(kl,6),aa3,(me,6),(ni,5),(pf,5),(fj,6),(uk,5),(my,8),aa7,aa6,zz,(ld,5),ab4,(mx,5),zx]
abbrev Fr:=[aa1,ab9,(kl,6),aa3,(me,6),(ni,5),(pf,5),(fj,6),(uk,5),(my,8),aa7,aa6]
abbrev Fs:=[(kb,8),(rk,8),(ja,8),(lg,8),(ii,8),(38168168675,8),ab3,ac0,(lq,8),ab9,aa9,(rx,8),aa8,(vd,9),(zd,9),(lh,9),(gy,9),(63250345600,9),(dh,9),(dc,12),(vi,12),(su,12),(cx,12),(cy,12),(ct,11),(tg,11),(il,6),(ru,6),(fw,6),(cu,10),L0,(cw,12),(33806219231,12),(fy,6),(oo,9),(jx,7),(gx,6),(gc,6),(gp,6),(nj,9),ac1,(jk,6),(385971671,9),(fg,6),(nf,6),(sv,8),aa7,(li,6),(fx,6)]
lemma b6:((((((((((N (O 0x3dd45c35941b39a3182512d01cd28f20e18c8638620c50c4557556) jz fw X X)&&(N (O 0x3d13cc40d84b8c67898088877ca0e315e0210a011f0621015575525936dd6d8719) eh jz X X))&&(N (O 0x2442021c32c52801811d020e18f2d124c28d18a1891c65625204e15e359e49f4d64956dc65b658) ob eh X X))&&(N (O 0x7046c374551368109920781f38d600) jj ob X X))&&((((N (O 0x2ca75c1448e25d64502c77591418df5d344d2c67581408de5d244c) il jj X X)&&(N (O uw) li il X X))&&(N (O 0x9a8a311d70559728b4110180db059) fj li X X))&&(N (O 0x3c438234344540030135030f84a8087c98cb8867875625204e15e359e49f4964954d26dc65b658) zp kd aj ai)))&&((((N (O 0x18024620c2921d82de1c16c768d71375f2c284880e89475a8e02432cf1151611442ca8d08d675c4622c58d7) rm ud ak au)&&(N (O 0x5f16312201e0e10a00531571160120d5094) oa rm ak ak))&&(N (O 0x2076817456c36427046005195dd55b4da59c49850d5d154f4ce59048c81f) il nv ak ak))&&(N (O 0x18930f7a161b495003) pb il ak ak)))&&((((N (O 0x50780b08a68638949979d01c31b5df162461056355403) la pb an ak)&&(N (O 0x4d47da3606421c804e8dd46344535905f89c42240449579b32160318900f31801e) ow la ap an))&&(N (O 0x34744b3893c840a3067c18c58038428847804d95dd51b55a59c4987d38d7855814896792) jd oa aj ak))&&(N (O 0x407c61cc4d235865e10188728d59341971f80880e81a10340970f59589b2a18cb8d18dd) mx ud ap au)))&&(((((((N (O 0x2c78d97dd89c79885b81a5d314144d) ka rm ak ak)&&(N (O 0x64b70a6c77496066883513cd6e372275f66161e6a04d75530450c1) ra ka aw ak))&&(N (O 0x5dd49859c4d955b51a5d148c5904cd54f50e) jl ra al aw))&&(N (O 0xd311705515201609405901d0db11815c09a84788b7c98c678a8083df42336145e3223a00c13cd) gl jl ai al))&&((((N (O 0x5845425035c54804c13ce58a5085495cb4864c75a25605215e349e4df6da) sk gl al ai)&&(N (O 0x3d53124143533964571028497868887c780a8cb71a) kn sk aj al))&&(be.all (fun a=>aj.contains a)))&&(N (O 0x2888a03534144573963d531210271a) ei ei aF be)))&&((((N (O 0x6998d189080d84f7ce78c207081513) ei ei bd aF)&&(N (O 0x8451058e54f5d148c4cd20a82269c) ei ei az bd))&&(N (O 0x5542480c23ce8606da) kh ei az az))&&(N (O 0x34744b3c938840a3064d95dd55b51a59c498) pa oa aj ak)))&&((((N (O 0x8437808c58848027c1) xk pa aj aj)&&(N (O 0x34b1ca6477c94c604835074d8cf5cc14e76366271f66159e1206d95580da4d65530140440c1) 27917393920 ka ap ak))&&(N (O 0x34b1ca6477c94c604835074d8cf5cc14e76366271f66159e1206d95580da1570560d31155120940c40c1080) xf rt ap ak))&&(az.all (fun a=>aj.contains a)))))&&(((((((az.all (fun a=>ap.contains a))&&(N (O 0x8c45c27434402c189058e70f8d188c28d80a5086895cb5865078625606e176371e69f6964d465565265a61b) dx iw bw az))&&(N (O 0x5d54528d41537562d744f78e00d6101918c37808028016842052c98488c76ca7e066275b65a) pt sk aq al))&&(N (O 0x6d93cd8cb88a8477c98087860c1553) ka ra aw aw))&&((((aN.all (fun a=>aq.contains a))&&(aN.all (fun a=>aw.contains a)))&&(N (O 0x5d64506c36006826417447052ca8e2) dn ms bj aN))&&(N (O 0x14b0ca1070490860083d03cd38c7636e271f66169e62065c6d95565535120440c1) kw dn bc bj)))&&((((N (O 0x5564d54d24d70ca08804910600b1470441431400453d034f34c3516e26a066171e62375f65c75b75865d) ry dn bc bj)&&(N (O 0x3d63143954124573530ca00808910614b04708400385078e80f88c8d17cd7a28607a16dc61a61b) gx dn bc bj))&&(N (O 0x14400200300545030e30f31174a6086896cb7066475e24a052156359e4df5565544954976dc6da61b61d) jj ms bc aN))&&(N (O 0x54b5ca4c75894865088518d07cd88f78c80e6e376265f72161e6a05975560c50c4) jv il al ak)))&&((((N (O 0x2951922141d32562d710f00c08e04d0d01518a171b) gx jv ak al)&&(N (O 0x4d95dd59c49855b51a) jo rm ak ak))&&(N (O 0x20709f0601631220e101e0530941571160d501208138d699) lw jo ak ak))&&(N (O 0x2442022832c51801c155050e58f5d148c4cd8626dc) wo gl ak ai))))&&(((((((N (O 0x20709f0601631220e101e51338d699) so jo ak ak)&&(N (O 0x150920d405311615730f38c0830807898068487c788a8cb82181e61b698) eh jv ai al))&&(N (O nq) dv eh ai ai))&&(N (O 0x1c01812422032842c534c3ce4d25546586da7de860) nf dv ak ai))&&((((N (O 0x15d11c0590db01809a1571160530d5012094) 42949675560 ka ak ak)&&(N (O 0x2c88e05d414244e75a) 45097159338 nf ak ak))&&(N (O tp) mr s4 ak ak))&&(N (O 0x34738840b44a3c93068a359710571d) ie mr aj ak)))&&((((N (O oz) ot ie ak aj)&&(N (O 0x20b08569d391517823) kw nv ak ak))&&(N (O 0x45d3183dc35941b39a5cb48654a4c75895088620c4) xe ei bl aF))&&(N (O 0x2442822032c51801c16d070e68f75160c64d20a2488628606966d4715757612653) xg gl ak ai)))&&((((N (O 0x2802411821c32042c520628858c54d48e4cf5105d15125947186d971a89e85f8a0) zq 12483 ak ai)&&(N (O 0x28840e0530d51140961570126416c370268474560071a8a0) vh zq ak ak))&&(N (O 0x28b2881051024d959d55b5da51c4984cd51154f58e5d048c8a38a0) ob nv ak ak))&&(N (O 0x2202e35536d925f0c18473cd5566dc8620c424a3d026119e) ox la an an))))=true:=by decide +kernel
lemma b5:((((((((((N (O 0x819a78262049430e10a11c8840491db7c36614d534f7c705978601814b15d8c5) uc ox au an)&&(N (O 0x28024624c2121d82de7016c76cd69375f1020c828e11471a1604033c92954615845e25c544b) ry uc ak au))&&(N (O 0x2d425a2a01c218e8d785d8a37c528b79189355959f88128748d0dc1220107953db02148318930f01231801e) jj la ak an))&&(bl.all (fun a=>ak.contains a)))&&((((N (O 0xc23ce2488605546da) kh ei bd bd)&&(N (O 0xc229024e20f2d118c1cd8605546da) wl ei bd bd))&&(bd.all (fun a=>al.contains a)))&&(bd.all (fun a=>ap.contains a))))&&((((N (O 0xc46d068e70f75160c64d54a5085895cb4864c7862) dx iw bs bd)&&(N (O 0x20b08569d391517823) nd s4 ak ak))&&(N (O 0x2442022832c51801c16d068e70f75160c64d8627166946d57576126536dc) wn gl ak ai))&&(N (O 0x20720b6816456c37427046005194dd55b5da59c4984cd5d154f50e59048c51351781f823) 204473088 oa ak ak)))&&((((N (O 0x2442022832c51801c155050e58f5d148c4cd6ca68870974b6066476e26a072176361e65f) 408946176 rr ak ai)&&(ak.all (fun a=>a==cj||bl.contains a)))&&([cd,cj,cf,cg].all (fun r=>(cj::[cd,cf,cg]).contains r)))&&(ak.all (fun a=>a==cg||bw.contains a))))&&((((((([cd,cf,cg].all (fun r=>(cg::[cd,cf]).contains r))&&(ak.all (fun a=>a==cf||bc.contains a)))&&([cd,cf].all (fun r=>(cf::[cd]).contains r)))&&(ak.all (fun a=>a==cd||bs.contains a)))&&(((([cd].all (fun r=>(cd::[]).contains r))&&(N (O 0x10228840e59471a8a0) 28353496730 nd ak ak))&&([cd,cj,cf,cg].all (fun r=>(cd::[cj,cf,cg]).contains r)))&&([cj,cf,cg].all (fun r=>(cj::[cf,cg]).contains r))))&&(((([cf,cg].all (fun r=>(cf::[cg]).contains r))&&([cg].all (fun r=>(cg::[]).contains r)))&&(N (O 0x1444502ca8e25d675c) pn er ak ak))&&(N (O 0x8cb88a8477c97868081511100cd04f00c08e6d9553) 50176125824 pn ao ak)))&&((((d7 50176125824 11 14 cc)&&(cc.all (fun a=>ao.contains a)))&&(N (O 0xc01060cc05215809e3c14070cd0d345939f24228810e4142da2a05435895db4215c470a15045675c2e28dd) jr gw ai au))&&(N (O ik) sc jr ai ai))))&&(((((((N (O 0x6c07017426036446856066476886c970a74b3cc40d44e6d271375461565669785e89f8e0) tu sc aw ai)&&(N (O tn) tv tu aw aw))&&(N (O 0x45d8d845c2d95db15a40b88644a44758910831178c8d088d48f00e8a37de4e10604974d24d60d4005040044) s9 tv aq aw))&&(N (O 0xc704b10914800a0861010c50031026d96dd71b71a61c54d4d158f5ce49050c8537d78958d479681279f8a3821) gc ft ai ak))&&((((N (O je) eg gc al ai)&&(N (O 0x6d56126946537167576c36006826417047456e161e6a065f722763) nr eg aw al))&&(N (O tn) uz nr aw aw))&&(N (O 0x8cb78688a7c7849808) 53435633664 uz aw aw)))&&((((N (O 0x2c07411424435c48c56072c830948a78b6cd44e5508516126537546d56567d77986998da85b75c81d81f8e2) 687868480 12483 aq ai)&&(N (O 0x7444422c38c05c161030e18f8d178c48d70a60870974b8865876a27a062151f6d669471575761271365c61a) 553785408 jr aq ai))&&(d7 oc 10 14 aN))&&(N (O tm) fc oc bq aN)))&&((((d7 fc 10 14 bq)&&(N (O 0x5c44428c32c074149030e78f2d118c60d4ca6087c974b1c66475a24a05a15e34de71f51665449575761269361c65b) fr gc aq ai))&&(N (O 0x5c44428c32c074149030e78f2d118c60d58a4888895cb5867075225a05a15e349e69f5564946d36dc61a61b) iv jr aq ai))&&(N (O 0x4443023434053803c18d078e7cf89180c84d8ca7887c988b8068475d64944d575c61a65b) lj jr aj ai))))&&(((((((N (O 0x4044423433853c030130f34c88a8c87c980b8467877a17de5d44d54d275a65b658) vz nh aj ai)&&(N (O 0x1444428c32c55c07415d030e78f19148c60d2ca5c88895867075a24a04a15e351e69f5d64956d375c61a61b) ta jr aq ai))&&(N (O 0x50780b08a6893865df16276145e05665535270340064d68e7517106cf6cc61b) oy gw an ak))&&(N (O 0x3544da6607c21c804e45745d46344505335905f3413d655c6e284424a0d00d53db0e13c331231831e300) rp oy ap an))&&((((N (O 0x7c120969b8030a151538f20a69c08482251639018b61d785023497311802) fu rp ap ap)&&(N (O 0x3400461cc4d26587de1c13473823883c33c940440a44544b) gv gw ap au))&&(N (O 0x5f38c69851220609e80039069c51620a82208439169d51720b0a38050e1) kr gv ap ap))&&(bg.all (fun a=>ap.contains a))))&&((((N (O 0x420430458907ce80f85178c8cd1c81c91cb8e07e14d44d54d765a65b65d) ib gf bi bg)&&(N (O 0x20b20a69d69c8238223533974563123d5414085084411390) ov s7 ai ai))&&(N (O 0x5c44422c38c57408c149030e18f79160c74d58a48858988b7065c74e27605e17e365e51661449575769265369c61b) 9318435 ov aq ai))&&(N (O 0x7c40423431c54c06418d01ce44f2d15cc74d88a7c88c988b5867078226607217e351e69f7167546556976526d375c6da658) 36516274176 tk X X)))&&((((N (O 0x31118b02315e0e10a005f12249761d) zr lj aj aj)&&(bi.all (fun a=>aq.contains a)))&&(bi.all (fun a=>aj.contains a)))&&(d7 ia 9 14 bi))))=true:=by decide +kernel
lemma c5:((((((((((d7 pn 11 14 bL)&&(bL.all (fun a=>ak.contains a)))&&(N (O 0x9a11c0db05901815d) fq oc br aN))&&(d7 fq 10 14 br))&&((((N (O 0x2c775945f36342231e3e13a03534574163123d539414144d) th oj X X)&&(N (O 0x3cc24685e0c05526d8) pg th X X))&&(N (O 0x2872887017456c364268460069971a40d40e59359489f8a0) nr pg X X))&&(N (O tp) eg nr X X)))&&((((N (O 0x2c844e0530d515411609701275a8e0) gc eg X X)&&(N (O nq) dv eh X X))&&(N (O oz) dn eh X X))&&(N (O ji) kl gc X X)))&&((((N (O ip) uo gc X X)&&(N (O 0x8438220350580068181030e18f49178c60d78a80878958b8867078227a15636df51649449575369c61a61b) ml tk X X))&&(N (O 0x8537d78958d27968146d96dd71b71888784b7897c68ca8083df36342145e3223a04413053434003c4382) od lx X X))&&(N (O 0x88a51508369b80922138f8cb51308169920781f38d808786) yo od X X)))&&(((((((N (O 0x1160d401515209705388a8487898c680b7c70021433ce30f44c7a08e16da61b758) wh yo X X)&&(N (O 0x4c77c84cb34a04964659f8a036342212171e5531140573d60d56d21014023c538440368038d41174c6d971a6dd6dc) xt lc X X))&&(N (O 0x530d5094116157012) rr xt X X))&&(N (O 0x7848428838c58007c181088e78f8d184c7cd84a7888098cb8867c749655449561c6da61b) 22548578325 tk X X))&&((((N (O 0x1842422832c52001c121028e18f2d124c1cd24a1881897a28607a149655449561c6da61b) 1365 tk X X)&&(N (O 0x2442c22831852001c129018e24f2112cc1cd24a8628e07a35565d44976dc75a61d) 1820 tk X X))&&(N (O 0x4d95dd55b51a59c498) jx ts al aw))&&(N (O 0xd50d26d48532563d708f6cc68e80d2106910036027811846c518970888770b7a166066375a) ic jx ar al)))&&((((N (O 0x9a11c0db05901815d) dv ox an an)&&(N (O 0x20d69951380739f08118c78681069c51638a22208439169d51720b82308520e80824f849) 20805 gv an ap))&&(N (O 0x5845c25435054804c144e58a5085495cb4864c75a25e056152349e4df75a) ij jr al ai))&&(N (O 0x4153123943533d64571032898a171b) ij ij aj al)))&&((((N (O 0x68f50c39181008e20d61551779601419369d85c0da2590858c42c182329f20b) ul ij an aj)&&(N (O mf) ld ul an an))&&(X.all (fun a=>a==cj||an.contains a)))&&([cj,cf].all (fun r=>(cj::[cf]).contains r)))))&&(((((((X.all (fun a=>a==cf||ar.contains a))&&([cf].all (fun r=>(cf::[]).contains r)))&&(N (O 0x2443c25438455406c12d044e5cf8d184c74d2c858988b5867077227604e17e36de65f71665465575775269375b658) gg fd X X))&&(N (O 0x1897a149500330f61b) nj gg X X))&&((((N (O 0x6126536946d5716757) zd nj X X)&&(N (O 0x5dd4d959c55b51a498) fg fw X X))&&(N (O 0x54b58a4c75c94865083d18635dd59c4d955b49851a5570c5) oh jz X X))&&(N (O 0x3c444240338530034124a2c88628e05565d46dc75a) yk jr aj ai)))&&((((N (O 0x40b30a3473c944638831131012302205f0e115e0a071d61c597496005004) 45097328682 ft aj ak)&&(N (O 0x34740b3c944838a3061051024d959d55b5da51c49839140e5175948a38a0) gq nv aj ak))&&(N (O 0x35034e0d50121570561140930db01815d09c05a1197e27e01ca1c8) rp ij aj aj))&&(N (O 0x1840024833056007812d030e5cf74c8cd1885897068877a04e165e4946d261a) s3 vj aq aj)))&&((((N (O 0x3c430234340538044185078e7cf89180c8cd8ca7888897cb8068475564944d54d76dc61a65b65d) 11811205120 jr aj ai)&&(N (O 0x44b40a3473c9306388) jc ft aj ak))&&(N (O 0x30f49561b0037a1189) me gq aj aj))&&(N (O tq) ig eh X X))))&&(((((((N (O 0x1441422d028e24f21118c1cd20a2c88e28e05d65d475c75a) mq dm ak aj)&&(N (O 0x8c744874a5c91463606624e105e3d46d60d2302604690) mq mq aq ak))&&(N (O 0x14214344e44f2c82c98e08e15d45d575a75b) 53687296050 ov ai ai))&&(N (O 0x5c42c28c37404414d01ce7cf64c50a8096865626de712) ks sy aq ai))&&((((N (O 0x4c73594c14df58941b28312189570f88a58450b39d2050a381769180850248631848049e) nx nr X X)&&(N (O 0x81409a8d715d89311959f70128740d8550db792018) gp nx X X))&&(N (O ik) yj gc X X))&&(N (O o0) ru yj X X)))&&((((N (O 0x39138c20b20682381e08508051751269d698) ow jz X X)&&(N (O 0x8d37d785579289681415905d0db01811c09a2c744d) nf il X X))&&(N (O sg) rj eh X X))&&(N (O 0x8d37d785579281689415905d0db01809c11a2c720a44d390) wm il X X)))&&((((N (O 0x3c42428435458406c139020e80f51124c68d68a1c87c94cb6c66476626a06615a369e71f5164d44d54d27536da658) 27917395610 os X X)&&(N (O 0x443501ca4e25205615e349e59f65c) si rc X X))&&(N (O 0x40a4223c93e144b46334735f3883a030631e) gq ob X X))&&(N (O np) ua ic X X))))=true:=by decide +kernel
lemma c2:((((((((((N (O o0) xv ua X X)&&(N (O 0x38f38c51551269b69808308082181e209206) oy ij aj aj))&&(N (O 0x5d614475c2ca8e2450) mh ob X X))&&(N (O 0x200330e30f88a7888098cb8467c78607a17166146957576d26536da61b) 15978240 pk bq aN))&&((((N (O 0x6d33d78522560d435d7d81dc05a40b886108323020385) eg eg ar al)&&(N (O 0x2476d93c185f5530cd28971b4038a159510f404445382300) yk rp ar ap))&&(N (O 0x8606da0c25542483ce85e6d80c05522463cc) ij oy ar an))&&(N (O 0xc02463cc6d255885e08120738d69351981f10228840e71459a8a0716757) gx uc ar au)))&&((((N (O ng) jw gc ar ai)&&(N (O ro) gc gc ar ai))&&(N (O 0x1448c22c34457405c12d084e24f2516cc54d24a8887065877627a07216e361e49f6d6614755717692613658) kt ks ar aj))&&(bp.all (fun a=>ar.contains a))))&&((((N (O 0x44b40a3473893c63088d18907cd80f84c78e69b6981571160530950d2014003080) jv dn bx bj)&&(N (O 0x88058628c41271811e7c14c74cd10240858e29471a8a088328940f59571b12158a5908c55cb5d1) lu gw ax au))&&(N (O 0x39608469c20a5228103d53e145746381308169920739f50d31231e) ky lu an ax))&&(N (O 0x51308169920781f38d) gx ob X X)))&&(((((((aF.all (fun a=>al.contains a))&&(aF.all (fun a=>an.contains a)))&&(N (O je) se nh al ai))&&(al.all (fun a=>a==cj||aF.contains a)))&&(((([cj,cf,cg,ch].all (fun r=>(cj::[cf,cg,ch]).contains r))&&(al.all (fun a=>a==cg||bx.contains a)))&&([cf,cg,ch].all (fun r=>(cg::[cf,ch]).contains r)))&&(al.all (fun a=>a==cf||bp.contains a))))&&(((([cf,ch].all (fun r=>(cf::[ch]).contains r))&&(al.all (fun a=>a==ch||bq.contains a)))&&([ch].all (fun r=>(ch::[]).contains r)))&&(N (O 0x51551669b69c34744b3893063ca4088218223414454033003843c2) pf lx X X)))&&((((N (O np) 1864128 rf X X)&&(N (O 0x28288370540058189024e84f6d184c54d80968b8065077226a08e17636de5df5d565765261d) mg uh ap al))&&(N (O 0x39a3a045d46335935f41c4223db3e131831e) 10119590 zf X X))&&(N (O 0x51508369b20982138f51308169920781f38d) pm od X X))))&&(((((((N (O 0x8600da5426d42483ce15d5c585e5586c00d22463cc11c5840594c1) vm pm X X)&&(N (O gb) 11184768 vm X X))&&(N (O 0x5dc2d98db45a15851020d80f08c4ca7c90465620de484) 374957440 sd an aj))&&(N (O 0x5da5604824c858e6e360564b71125f18128d3e2304783) sd 374957440 al an))&&((((al.all (fun a=>a==cd||bd.contains a))&&(N (O 0x3c43824034453003416d068e70f75160c64d54a5085895cb4864c76e26a072176361e65f) rz nh aj ai))&&(N (O ue) ky rz aj aj))&&(N (O 0x44b34a4073c938630876366271f6e169e6201570561130d5092014) nx ft aj ak)))&&((((N (O ue) mb nx aj aj)&&(N (O 0x4c750b5895c854a4864c15c554350258448035939d41b45a3dc3185175958238a1) vc ts aj aw))&&(N (O 0x3c438240344530034124a8625566dc) jr jr aj ai))&&(N (O 0x3403c13823034044451c62473cc3cd4d25536586d97de85f) sx sc aj ai)))&&((((N (O 0x40b44a3473c93063888a371d597105) tx rt aj ak)&&(N (O 0x6d56127577166946530db01815d11c09a059) 402751512 tx aj aj))&&(N (O uy) rv ks aj aj))&&(N (O ju) fl ff ar aj))))&&(((((((bc.all (fun a=>ar.contains a))&&(N (O 0x3c438240344530034154a5085895cb4864c78626dc) fm fm bl aF))&&(N (O 0x806866476086c970a74b38c51281e) 119304192 1864128 X X))&&(N (O 0x64b4ca7c60493485dc8d815b45a4a20213201154143c2) fw pb ap ak))&&((((N (O 0x4cd48c51069c39620a8220845d154f) fx fw ap ap)&&(N (O 0x4cd4d948c49851039c69620a8220845d15dd68e51a54f55b) fy fw ap ap))&&(N (O 0x4c748b58a5c65495084d95dd59c49855b51a05f02312215e0e10a0497311) kc oj X X))&&(N (O 0x49361918779f3014453c3340404382) fr kc X X)))&&((((N (O 0x8007c17828438848c56866476086c970a74b38c5127987d981a85b89c8dd) 7635496960 ua X X)&&(N (O 0x11d29989b59a4181511102cd8cf5ce14c08b58a2078095085c60e381f5600de0055c1482513) gg gy bs bd))&&(N (O 0x4194533c731f3818988d28468007566ca68454b5053ce6da5542488602420c9) fu gv aj ap))&&(N (O 0x7c40423431c54c064181064e64f21150c68d8ca1c81c95c67477e07e159e71f7166946557576526d36da658) vu rr ap ai)))&&((((N (O 0x8845827038854002818d05ce74f89188c2cd80a50868958b5c65078625606e172375e69f6964d465565769275c61b) 11184810 s5 bL az)&&(N (O 0x4334f88a8087c98cb7868474d565b) px ms aN aN))&&(N (O 0x40738834b3ca30944659f5204e35624a15de3d33944173164553521011050c400370d68e6516d060f74c) fg px bg aN))&&(N (O 0x7c978688a8478cb8084c34805845415c550254f48c5904cd5d150e4d565b) jb dn X X))))=true:=by decide +kernel
lemma b9:((((((((((N (O 0x58f54c5d149050e4cd49559271b7188838408c57848027c17a189e289286) gn gq X X)&&(N (O 0x8d58528148937d679744f44c40d1431401017898c68087c788a84b89f75b758719) fr eg ao al))&&(N (O 0x49501219461379631730f14c2ce74d8d00032426c184478984628870788a8cb8a069f61b71a) gj eg au al))&&(N (O nl) lj tv ao aw))&&((((bv.all (fun a=>ao.contains a))&&(bv.all (fun a=>au.contains a)))&&(N (O 0x5da4a05824c854e62370564b6d119f28124d0220d0321) py la al an))&&(N (O 0x8937d78558d279681471971d71840734b3c944630a38879f8a33014053c334044438244d31140c) fg py ao al)))&&((((N (O 0x40d8cb7868498088877ca5c54805435025814c4719) gj th X X)&&(N (O 0x71459a8a010228840e59771d8a310528b4116537166d5612) jb la ax an))&&(bz.all (fun a=>ao.contains a)))&&(bz.all (fun a=>ax.contains a))))&&((((N (O 0x7cb84a7878898068c84d155048d58f50c5ce7a381f65d6dc6196980570d60131150921540850c4081080) ti gp bn az)&&(N (O 0x61d65c31135048b4ca5875495085c65e35a24df56152049e0050444974d6) fr ti cc bn))&&(N (O 0x8847828c38058407c130e44f31158a4885c950b5464c78607a355449761a75b61d) iv nh ao ai))&&(N (O 0x8d37d78557928968147592c714144d) jl jl ao al)))&&(((((((ao.all (fun a=>a==ch||cc.contains a))&&([ci,cd,cg,ch].all (fun r=>(ch::[ci,cd,cg]).contains r)))&&(ao.all (fun a=>a==cg||bz.contains a)))&&([ci,cd,cg].all (fun r=>(cg::[ci,cd]).contains r)))&&((((ao.all (fun a=>a==ci||bv.contains a))&&([ci,cd].all (fun r=>(ci::[cd]).contains r)))&&(ao.all (fun a=>a==cd||bg.contains a)))&&(N (O 0x8550d26d48532563d780f08c68e6cd2106917836027811846057c978664884784a6cb8a172066365b75a719) si dl ax ao)))&&((((bw.all (fun a=>ax.contains a))&&(N (O ma) jw gc X X))&&(N (O 0x15d11c0590db01809a) ku il ak ak))&&([cm,cd,cj,cf,cg,ch].all (fun r=>(cg::[cm,cd,cj,cf,ch]).contains r))))&&((((ak.all (fun a=>a==ch||bL.contains a))&&([cm,cd,cj,cf,ch].all (fun r=>(ch::[cm,cd,cj,cf]).contains r)))&&([cm,cd,cj,cf].all (fun r=>(cd::[cm,cj,cf]).contains r)))&&([cm,cj,cf].all (fun r=>(cj::[cm,cf]).contains r)))))&&((((((([cm,cf].all (fun r=>(cf::[cm]).contains r))&&(N (O 0x1ca56149e4e259f5e352004435065c) mb gp be az))&&(N (O 0x44b40a3473c938630816312205f0e109e020698512) gp ft aj ak))&&(N (O 0x34744840b3ca3893068e08a38623534143d73964553123413c238544440330075a71d6dc) 6442475904 jo aj ak))&&((((N (O 0x4404504035035134c1ca1cb1c67e27e37de4d64d74d265c65d658) ru gc ay ay)&&(N (O 0x80038620c51269809e7c13478433c988440a8c544b) kr gw an au))&&(ay.all (fun a=>aj.contains a)))&&(ay.all (fun a=>an.contains a))))&&((((N (O 0x28728b59f5204e35e256149e5d359710110540d41171971d) fm ii ay ay)&&(ca.all (fun a=>ar.contains a)))&&(N (O ma) jw gc bi ay))&&(N (O je) eg gc bi ay)))&&((((N (O 0x3844023034453403c151058e48f5d14cc54d80a8887898cb7c68477e17de51669c61b658) kt sy aj ai)&&(N (O 0x8847c28c380584078189078e80f7d18cc84d58a4c85c950b5464875a24a05214e35de55f65a75b65d658) kb ii X X))&&(N (O sh) tw kb X X))&&(N (O 0xc00c12462473cc3cd5525536d86d985e85f) fm tw X X))))&&(((((((N (O 0x2562142951922d71d33c43824033004453418626dc) jv gx X X)&&(aj.all (fun a=>a==ch||bi.contains a)))&&([cj,cf,cg,ch].all (fun r=>(ch::[cj,cf,cg]).contains r)))&&(aj.all (fun a=>a==cf||ca.contains a)))&&(((([cj,cf,cg].all (fun r=>(cf::[cj,cg]).contains r))&&(aj.all (fun a=>a==cj||ay.contains a)))&&([cj,cg].all (fun r=>(cj::[cg]).contains r)))&&(aj.all (fun a=>a==cg||be.contains a))))&&((((N (O 0x70cb14a0461090886196dd6dc79f8638624935575561050c430d3d13d0) ft oj X X)&&(N (O 0xd30571551120960148597dd8db89881c79a1470cb04908600a1088df86381e8223cd3d140c390) 11814043659 vb X X))&&(N (O 0x8937d78558128d67942991dd25b2182dc19a40734b3c938644a30835f4633e139e4223204414053c3380344302) we tj X X))&&(N (O 0x8e045a1422d45c874e3181928623dc0c425654a6d03591d3) vl we X X)))&&((((N (O gb) jx vl X X)&&(N (O 0x34744840b30a3c938605f1601230220e109e5d45974963414023053843c344075a71d61c) xw lx X X))&&(N (O sh) xu s7 ai ai))&&(N (O 0x7475c914844a8c668150338480071945d59b39a41c89840d4cf7cc59385289f) tz xu an ai))))=true:=by decide +kernel
lemma b7:((((((((((N (O 0x40839a4423203543ce70a3dc7446226566d03c92c31a11d56473595c149f74645814015e5d22cc44b45d8c5) mg jk aj an)&&(bu.all (fun a=>ar.contains a)))&&(bj.all (fun a=>ax.contains a)))&&(N (O 0xd501209411305615740d28789f719) pg eg ai al))&&((((N (O ma) jw gc ai ai)&&(br.all (fun a=>ai.contains a)))&&(br.all (fun a=>aq.contains a)))&&(N (O 0x50838254a6dc3c48622560d04c73414863005cb445) fm fm bh ay)))&&((((N (O 0x5d54528d41537562d714f34c7ce04d6501d11c30407826041852c98486ca8e17de6a275b658) 45801799680 sk aq al)&&(N (O 0x2c77494488ca5cb14674d6cf6ce8505510cc5d36557547d605214160360278469b81c8df821) 38168166400 zq aq ak))&&(N (O 0x8c77491485ca4467c18c56437c24c434085985a55c3d880d8d184f7ce5107cc89389489279f) oi ft aq ak))&&(N (O 0x8847025838854002818d074e5cf89188c2cd80a68850970b7466878626e05615a35de51f5d661449575361c65a75b) 11184810 vr bf aN)))&&((((N (O ik) yj gc ai ai)&&(N (O o0) ru yj ai ai))&&(ai.all (fun a=>a==cd||bf.contains a)))&&([cd,cj,cf,cg,ch].all (fun r=>(cd::[cj,cf,cg,ch]).contains r))))&&(((((((ai.all (fun a=>a==cj||bh.contains a))&&(ai.all (fun a=>a==ch||br.contains a)))&&([cf,cg,ch].all (fun r=>(ch::[cf,cg]).contains r)))&&(ai.all (fun a=>a==cg||bj.contains a)))&&(((([cf,cg].all (fun r=>(cg::[cf]).contains r))&&(ai.all (fun a=>a==cf||bu.contains a)))&&(bq.all (fun a=>al.contains a)))&&(N (O 0x2442022831852c01c129020e24f2d118c1cd24a18b8627a35564976dc61d) 3640 tk X X)))&&((((N (O 0x5915d0db01811c09a05f1630e101e1220a0) ku il X X)&&(N (O 0x2842422031852c01c13ce3115a25605214a35de4df6da61d) kt kp X X))&&(N (O 0x15d11c0590db01809a) ph um X X))&&(N (O 0x5cf74c2d014e8cd6d22560d485319c01a7992431802c528428288126119e2e32222a029f1ca) se ij aq aj)))&&((((N (O 0x7545da8e01422c844e6537166d5612) 11182122 tz aq an)&&(N (O o0) sx sc ai ai))&&(N (O 0xc708814b10a0490063df3a046342236131e5536d9) pa jo ai ak))&&(N (O ue) mb nx X X))))&&(((((((N (O 0x6d5612757716694653) ve gq X X)&&(N (O 0x58770b28940810a8865c17457034427448c051969d41b39a45c81854d41138f84c5175955947d28238a18a0) fl ff aq ai))&&(aq.all (fun a=>a==cs||bi.contains a)))&&([63,4032,cs,cm].all (fun r=>(cs::[63,4032,cm]).contains r)))&&((((aq.all (fun a=>a==cm||bq.contains a))&&([63,4032,cm].all (fun r=>(cm::[63,4032]).contains r)))&&(aq.all (fun a=>a==63||br.contains a)))&&([63,4032].all (fun r=>(63::[4032]).contains r))))&&((((aq.all (fun a=>a==4032||bL.contains a))&&([4032].all (fun r=>(4032::[]).contains r)))&&(N (O 0x843822038055006812103ce24f85154c6cd24a88b5867078228605de75f51655461369c6da) nh jr an ai))&&(N (O 0x69d69939138d20b20782381f085081517513) zg tu aw aw)))&&((((N (O 0x50780b08a38968659f0a08a312242171e5970563556521054437404116cc71d) zh lx X X)&&(N (O 0x7166d569708551d20b823391653612) rv ks an aq))&&(bt.all (fun a=>aw.contains a)))&&(bt.all (fun a=>an.contains a)))))&&(((((((aw.all (fun a=>a==cj||bt.contains a))&&([cj].all (fun r=>(cj::[]).contains r)))&&(N (O ju) fl ff an aw))&&([63,4032,cs,cm,cd,cj,cf,cg,ch].all (fun r=>(cf::[63,4032,cs,cm,cd,cj,cg,ch]).contains r)))&&(((([63,4032,cs,cm,cd,cj,cg,ch].all (fun r=>(cj::[63,4032,cs,cm,cd,cg,ch]).contains r))&&(X.all (fun a=>a==ch||aq.contains a)))&&([63,4032,cs,cm,cd,cg,ch].all (fun r=>(ch::[63,4032,cs,cm,cd,cg]).contains r)))&&(X.all (fun a=>a==cg||ax.contains a))))&&(((([63,4032,cs,cm,cd,cg].all (fun r=>(cg::[63,4032,cs,cm,cd]).contains r))&&(X.all (fun a=>a==cd||ap.contains a)))&&([63,4032,cs,cm,cd].all (fun r=>(cd::[63,4032,cs,cm]).contains r)))&&(X.all (fun a=>a==63||ai.contains a))))&&(((([63,4032,cs,cm].all (fun r=>(63::[4032,cs,cm]).contains r))&&(X.all (fun a=>a==cs||aj.contains a)))&&([4032,cs,cm].all (fun r=>(cs::[4032,cm]).contains r)))&&(X.all (fun a=>a==4032||ak.contains a)))))=true:=by decide +kernel
lemma c0:(((((((((([4032,cm].all (fun r=>(4032::[cm]).contains r))&&(X.all (fun a=>a==cm||al.contains a)))&&([cm].all (fun r=>(cm::[]).contains r)))&&(N (O 0x330f1897a149561b) tg ct X X))&&((((N (O oz) dn eh ai ai)&&(bu.all (fun a=>ai.contains a)))&&(N (O 0x51620a08439082269c) dv dn bh bj))&&(N (O 0x8400300521028e18f2512cc1cd2c918b5225a04a15635de4df5d549769c61b61d) 1311045 gl ai ai)))&&((((N (O 0x8421028e24f2d118c1cd5225a05615e349e4df69c) so gl ai ai)&&(N (O nq) lw gl ai ai))&&(N (O nn) ml 12483 ai ai))&&(N (O 0x300529020e18f2512cc1cd88a80878984b8c67c749549761b61d) wz rr ai ai)))&&((((N (O 0x18178248330460530628788858940a70b40d7ce4cf6515938546d77198da89f) fj dv au ai)&&(bo.all (fun a=>ai.contains a)))&&(bo.all (fun a=>au.contains a)))&&(ai.all (fun a=>a==ci||bo.contains a))))&&((((((([ci,cj,cf,cg].all (fun r=>(ci::[cj,cf,cg]).contains r))&&(N (O 0x1847824833056012d08ce5cf74d88858970752169f6d3) df df au ai))&&(N (O 0x330f1897a149561b) 14114165 dj au ar))&&(N (O 0xd26d48532563d714c74e8cd2d06027811846c960668880768a74b66066271a) mt ks aq aj))&&((((N (O 0xd50d26d48532563d714f14c74e8cd2d00036027811846096c668880768a74b7a166066271a) vt ks aq aj)&&(N (O 0x1445c28c34452c074145058e88f28c70d2ca4887896078e25606df5d669375c) s2 df aq ai))&&([cs].all (fun r=>(cs::[]).contains r)))&&(N (O tp) ir vl X X)))&&((((N (O 0x1160d5157053094012) mm ir X X)&&(N (O 0x58948654a4c750b5c88a18234033003c434138544271b69d) mu mm X X))&&(N (O 0x5470cb6c83ca8465c17424448c051939c8184cd5d154f50e4d07cc59389289f) ku nv ar ak))&&(N (O 0xd26d48532563d714c74e8cd2d06027811847088876e161e6a069f72276365a) ir jx ar al)))&&((((N (O 0x3dd25c8590db0da5582d08cd14f14e5cc8871091085860610604de083500515) mm ts ar aw)&&(N (O 0x4c75085cb48a5895464df5205e35624a159e3413824453044033c03d030f61c61b) fz fm bR aF))&&(N (O 0x6006416826c37047457867c780884988a8cb) lq tw X X))&&(N (O mf) fz lq X X))))&&(((((((N (O 0x5845425035c54804c13ce58a5085495cb4864c78605546da) jm eh X X)&&(an.all (fun a=>a==4032||bl.contains a)))&&([63,4032,cs,cm,cp].all (fun r=>(4032::[63,cs,cm,cp]).contains r)))&&(an.all (fun a=>a==cp||bR.contains a)))&&(((([63,cs,cm,cp].all (fun r=>(cp::[63,cs,cm]).contains r))&&(an.all (fun a=>a==63||bh.contains a)))&&([63,cs,cm].all (fun r=>(63::[cs,cm]).contains r)))&&(an.all (fun a=>a==cs||ay.contains a))))&&(((([cs,cm].all (fun r=>(cs::[cm]).contains r))&&(an.all (fun a=>a==cm||aF.contains a)))&&(N (O 0x8537d78d58927968146d96dd7188c784b7c978688a80889e3c134544340030438244d3d1) kc eg ao al))&&(N (O 0x8078cb88a7c67898488598dd89c8187db79a09f16312205e0210e051351251538d38c38f) nt ft ao ak)))&&((((N (O 0x8878cb78a7c684980871961c79f7a259349610100440d310) fx pb ao ak)&&(N (O 0x7c78cb88a786849808) li pb ao ak))&&(N (O 0x1470c800b04a0891065df5604a34e252159e4935974413c230534438340074d6ce61165068f70c) fc lh al ao))&&(N (O 0x531570d501211609405915d0db01811c09a) fq fc ai al))))&&(((((((N (O 0x7c78cb88a78684980805915d11c0180db09a) iu pb ao ak)&&(N (O 0x78f84c8d18907ce80d4954d485b7988dd89c81a7d90030427a17e01891c8) fj gq ao aj))&&(N (O ma) fq fd X X))&&(N (O 0x5c54805435024c1584) fc fq X X))&&((((N (O 0x3c438240344534030154a5085895cb4c64878627de6dc658) oq rc X X)&&(N (O mf) 64440483900 sv X X))&&(N (O 0x2c04415c28c31447453074887892ca60b4ce7cf4506518155d669789b75c8e2) 47256177452 kd aq ai))&&(N (O 0x44a8c75c974614888d58f70c10e4e165e06015d11c05951b69809a5120d4080) mu vc ax aj)))&&((((N (O 0x2c88e06537546977166d561214264d68e7517106cf60c75a) ug kb X X)&&(N (O 0x8007817c28438848c56866076486c970a74b7cc80d78e84f8908d1512513658699) pe ua X X))&&(N (O 0x4954d478f84c7ce80d8908d10030421891c861b65a) ui xv X X))&&(N (O 0x8dd89c81979b7da8588d18907cd84f80e78c20718981f7a1081003513495) tf xz an ap)))&&((((N (O 0x8557928148937d68d740d101287719) 30072227612 tf an an)&&(N (O 0x5075484cb58a4895c609f0e006312202115e0d301409711615505214114200500338d3ce3d130f6996da6dd61b) 47256174636 uj X X))&&([cf,cg,ch].all (fun r=>(cf::[cg,ch]).contains r)))&&([cg,ch].all (fun r=>(cg::[ch]).contains r)))))=true:=by decide +kernel
lemma c3:((((((((((N (O 0x2801cc2122d825e4013934593df5825da5608838db15c) df df ak au)&&(N (O 0x40d28789f101593719) vg th X X))&&(N (O 0x4954d45d618f24c1ce20d2d02910030421447a17e08e261b65a75c) zo gq X X))&&(N (O mf) iu li X X))&&((((N (O 0x5845c25435054804c144e2c88e075a) mt kp X X)&&(N (O 0x5828834052807015ce8cf2cc74d4887896075606df693) df df ax ai))&&([63,4032,cs,cm,cp,ci,cj,cf,cg,ch].all (fun r=>(cg::[63,4032,cs,cm,cp,ci,cj,cf,ch]).contains r)))&&([63,4032,cs,cm,cp,ci,cj,cf,ch].all (fun r=>(4032::[63,cs,cm,cp,ci,cj,cf,ch]).contains r))))&&((((X.all (fun a=>a==cp||ao.contains a))&&([63,cs,cm,cp,ci,cj,cf,ch].all (fun r=>(cp::[63,cs,cm,ci,cj,cf,ch]).contains r)))&&([63,cs,cm,ci,cj,cf,ch].all (fun r=>(cm::[63,cs,ci,cj,cf,ch]).contains r)))&&([63,cs,ci,cj,cf,ch].all (fun r=>(63::[cs,ci,cj,cf,ch]).contains r))))&&(((([cs,ci,cj,cf,ch].all (fun r=>(cs::[ci,cj,cf,ch]).contains r))&&([ci,cj,cf,ch].all (fun r=>(cj::[ci,cf,ch]).contains r)))&&([ci,cf,ch].all (fun r=>(cf::[ci,ch]).contains r)))&&([ci,ch].all (fun r=>(ch::[ci]).contains r))))&&(((((((X.all (fun a=>a==ci||au.contains a))&&([ci].all (fun r=>(ci::[]).contains r)))&&(N (O 0x7046826c3745600641) su cw X X))&&(N (O ji) kl gc ai ai))&&((((N (O nn) ya sc ai ai)&&(N (O 0x708814b10a0c904679f0530941571160d50123013824454043c3340619) gv gw ai ak))&&(N (O ji) ld nh ai ai))&&(N (O 0x2011a1540c804e62371d1057176cb6518988928467cc59c54a4d055b1cf4d9) wu ul ai an)))&&((((N (O ip) yz jr ai ai)&&(N (O 0x14b0ca00710904608815111004d0cf00c08e86279f6dc6195564930c4001) fk ft ai ak))&&(N (O sg) ko fh aj ai))&&(N (O 0x6d50d23d48536d625768f08c80d6902116037816041857096066888876ca6cb66166266375b) ns ko an aj)))&&((((N (O 0x8e075a1425d42c844e) vx ns aq an)&&(N (O 0x21581239369609724f84c20e24d6d00d12c38c02c174418978680884760a8cb7de66261b658) pv df aq ai))&&(N (O 0x49530f0031897a161b) 6124992 zp aj aj))&&(N (O 0x38b20a8076890865083908cd74f14c5ce82266105e4e05dd51c4d951b11859a5150d2084083) 49404185518 wr aq aj))))&&(((((((N (O 0x49588a8087898468cb7c77046826036c074564130f) vn dj X X)&&(N (O 0x1405c62cc4528d875e0c154724d3d38596df1424485ce2d475a8e03c954f1442ca4505d68dc7625cb5d1) 44034162688 ud aq au))&&(N (O nm) fx il X X))&&(N (O mf) 56922427445 vn X X))&&((((N (O 0x28b8a359710541171d) ou lh ao ao)&&(N (O 0xd509201411305615738c40d8438007828817c48c58498067888877ca8cb698719) jc mb X X))&&(N (O 0x420030458907ce78f81184c8cd1c81891cb8e07e34d44954d765a61b65d) gw nh ai ai))&&(N (O ip) 20805 nh ai ai)))&&((((N (O 0x150d211415309605778f84c88e8cd8107d11892882c761b71a759) 7516193223 eg ai al)&&(N (O 0x5955124d410f08c04e00d0d01518838007c27818448c57096866486076ca74b8a165865a) wp jn ao ai))&&(N (O 0x2448426c33c56c054121080e68f81184c50d1ca7c864950b5464c74e24e07217e365e59f5167554d769275c65a61b) 6123543 vw bk aN))&&(N (O uv) fz fm ay ay)))&&((((N (O 0x34740b44a3063c938835945d41c3183db39a8a33534174563123d5394105) fk oj X X)&&(N (O 0x31d45841c3593db39a48b5c658a4c754950802315e12205f0e10a0) va ra aj aw))&&(N (O 0x3403013823c34044451c64d26587de) sc sc aj ai))&&(N (O 0x3043824033c544034145030f18a18918b7a27a17a349649549761c61b61d) yz jr aj ai))))&&(((((((N (O 0x4003013823433c44455864875084c954a5cb3cc40d55259371871971b89e89f8a1) sj yj aj ai)&&(N (O 0x1d104c7cf64e4d018b00678960804748a62309e8216a065f5220056037425c449751571469b) oe ie ap aj))&&(N (O 0x40d71989328759f10144c7588d22c65de140814855) gm oe ax ap))&&(be.all (fun a=>ax.contains a)))&&((((N (O 0x44c41135034e0d515211705601409385b8d889d7dc79a81910004508404289e7e38227e02c628b1ca1c8) gv rz aj aj)&&([ci,cd,cj,cg].all (fun r=>(cg::[ci,cd,cj]).contains r)))&&(aj.all (fun a=>a==cd||az.contains a)))&&([ci,cd,cj].all (fun r=>(cd::[ci,cj]).contains r))))&&(((([ci,cj].all (fun r=>(cj::[ci]).contains r))&&(aj.all (fun a=>a==ci||bk.contains a)))&&(N (O 0x428907ce84f8d178c80d1c84d465a) cu cu ao aj))&&(N (O 0x34738840b44a3c93068a36536947177566d5612105) rk kb X X)))&&((((N (O 0x78f84c8d18907ce80d4954d485b7988dd89c81a7d97838408c58847c28011891c8) yb pa ao aj)&&(N (O 0x7c48028838458c07814d050e58f5515cc48d64a6887096cb7466077a27e17a37de4964d54974d261c65b61d658) wv rr ao ai))&&(N (O 0x78f84c8d189080e7cd49561b8437808c58848027c17a1189) wx tx ao aj))&&(N (O 0x7dd8dc89985b81a7981d12d028d24f20e18c28b1ca8a37e20450444d74d6) ww ra ao aw))))=true:=by decide +kernel
lemma c6:((((((((((N (O 0x88b8ca7c77898468088d18907cd84f78c80e8a37a171d61b1171560530150d2094) wy rt ao ak)&&(N (O 0x88b8ca8477c97868088d18907cd84f78c80e8a385f71d6d95975531050c1) mw il ao ak))&&(N (O 0x8847828038458c07c130e30f31158a48850954b5c64c78e07a15d449561a61b61d) ia mj ao ai))&&(N (O ux) ns ia ao ao))&&((((N (O 0x88d7998138c784128c1982122c68de24029c39644a3c42dd6976c521a54225b) mv oe ao ap)&&(N (O 0x7046c264374560068189084e7cf8d178c80d70a64868974b6066c77e07e15544d5) ds dm ao aj))&&(N (O 0x28058640c71289811e20150738d69381909f50268881481a2435496d585b2c45ca4507568dc1627458cb7578dd) fj px bv aN))&&(d7 iz 11 14 bz)))&&((((N (O 0x4d949859c5dd3ce55a6d42488600c2) fb oe ap ap)&&(N (O 0x1ca18920635030f38c76366271f62169e6e05dd4dc59949b51855a4d6044003080) ri ei cb aF))&&(N (O 0x1ca2471892067516506cd60f68c70e7636e261f6a171e6605dd4dc55949b51859a5165135155120440c1003080) ri ei bz aF))&&(N (O 0x8cb88a7877c98068488d189080d78f84c7ce5e35a249f4e151e5605dd59c4d955b49851a493495512001003080) 45801971712 il ao ak)))&&((((N (O 0x7878cb84a7c68098886196dc69b8228213134573d63523954143414453843004033c230d) fw pb ao ak)&&(ao.all (fun a=>a==cf||cb.contains a)))&&(N (O gb) og fb ap ao))&&(N (O 0x4d949859c5dd51a55b) fg fw ap ap)))&&(((((((N (O 0x58f54c4915d050e4cd5d559271b71871d8838407858c48027c18e189e28928628b) te pa al aj)&&(N (O 0x59759571d71b28b2898a38a110510341140f) jb py al al))&&(N (O 0x3844424033c53403015105ce58f5514cc48d54a5885c950b4c64878228e08e17de69c75a75b658) gj gp bn az))&&(N (O 0x28270388540058118e60f79148d68980b5077615df655) 37590284480 s5 bn az))&&((((bn.all (fun a=>al.contains a))&&(N (O 0x64770b74a6066896c805911d15c01809b0da8a38215975153414054443003833c2) 45108169344 ei bp aF))&&(N (O 0x4708b1091480ca0063413854034423c430069d71b4cd51158f5ce55048c8238a1) eg mb bp be))&&(N (O 0x20969b82151508338f) kh ei bp aF)))&&((((N (O 0x8078c888b84a7c978639f4604233e236131e5135d45975564013c23453844433003cd3ce3d13d069975a71d6dc) jd jo ao ak)&&(N (O 0x70760b64a7466896c859f4a34e25de5215601130170561520950d410100508340d31138f) fx dn bg bj))&&(N (O 0xc204504029024e20f1d12cc18d18b1c65a25605214e35de49f7166d46956577526136da) fy ms bg aN))&&(N (O 0x8007c17828438848c56866476086c970a74b38c7927d38148558968d781e) 7633661952 yj ao ai)))&&((((N (O nl) oi uz ao aw)&&(bg.all (fun a=>ao.contains a)))&&(N (O 0x840c20430053903ce34f31168a6c864960b7467075225604e14a35de59f5564d46dc65a) fc gy bx bg))&&(N (O 0x5845c24835055404c144e30f2c81895a25205615e349e4df5d449575a61b) 8788032 nh al ai))))&&(((((((N (O ma) lg ii X X)&&(N (O 0xd600409c00a06215048351b4894e15cf30539d30b363781819787602608180) fv lg X X))&&(N (O uw) gj eg al al))&&(N (O tr) 13581504 jx al al))&&((((N (O tr) 13045760 ij al al)&&(N (O 0x30b34a4473c940638841130d4a34e25df56159e52059d5dc49955b4d851a4d7496493005044001) po fb al ao))&&(N (O tr) ti eg al al))&&(N (O 0x49551230f38c0030807898068487c788a8cb82181e61b698) 25776193536 sk al al)))&&((((N (O nm) 42960161280 jl al al)&&(N (O 0x5845024835455c04c130f31118918b5a25205e14a355e4df61b61d) 4527168 rr al ai))&&(N (O 0x5845c24835055404c144e30f88a8c878980b8467c75a25205615e349e4df75a61b) iv nh al ai))&&(N (O tq) ig eh al ai)))&&((((N (O nm) pu py al al)&&(N (O 0x59771d28b8a3105411) ln po al al))&&(N (O 0x3473893c840a44b30651508369b821) gm ln al al))&&(N (O 0xc22483ce5546da860) wk gm al al))))&&((((((([ci,cd,cf,cg,ch].all (fun r=>(cg::[ci,cd,cf,ch]).contains r))&&([ci,cd,cf,ch].all (fun r=>(cf::[ci,cd,ch]).contains r)))&&([ci,cd,ch].all (fun r=>(ch::[ci,cd]).contains r)))&&(al.all (fun a=>a==ci||bn.contains a)))&&((((N (O uy) ol du aw al)&&(d7 ol 11 14 (B 3055)))&&((B 3055).all (fun a=>aw.contains a)))&&(d7 fc 10 14 bx)))&&((((N (O 0x5c42c27434408c151020e68f2d120c80d54a2486c974b6868474a26a06217636de6df55471571271361a65b) oq dl be bn)&&(d7 oq 10 14 be))&&(d7 dx 10 14 bw))&&(N (O ip) uo gc ai ai)))&&((((N (O 0x10f40c59129070e88d0d51120d72566d485301b29811d19c29a7991432402c42c28c12e119e2632222a029f2061ca) 1625 tx ax aj)&&(bj.all (fun a=>ai.contains a)))&&(d7 wc 11 14 bj))&&(N (O 0x40b70a8875891067087508cd5cf14c74e6624e105e6605dd6dc4d955b0d859a5150920c4083) 33294251968 pn ax ak))))=true:=by decide +kernel
lemma c8:((((((((((d7 33294251968 11 14 ax)&&(N (O rq) sw du ar al))&&(d7 sw 11 14 cb))&&(cb.all (fun a=>ar.contains a)))&&((((d7 ol 11 14 (B 3567))&&((B 3567).all (fun a=>aw.contains a)))&&(d7 dh 10 14 bp))&&(N (O 0x69421a0a06d725d0e384554b3d16531d905f71629c12261519b02178348930f01e) mh px bc aN)))&&((((N (O 0x61d6dc6d969b00b1460ca1070890483113d03cd38f4a35de56259f5214e05165530840c1) ku dn bc bj)&&(N (O 0x8475480cb3ca6c64e006336265e09739669244474070c) 12061568 xi ar ak))&&(N (O ng) 166440 jr ar ai))&&(N (O ro) nh jr ar ai)))&&((((N (O 0x5f0a01631220e101e) 2622090 jo ak ak)&&(N (O 0x2443c28455406c121081150c68d2ca8088498cb5c67478e259e71f5d661375c) 2860 rr ar ai))&&(N (O 0xc784854b6ca3c609f5236a239e15375645264434064d68e7517106cf70c61c) ru ft ar ak))&&(N (O 0xc714b04908810a0063c14453433824043006d93cd55385f) 167813130 oa ai ak)))&&(((((((N (O 0x4c74df54956150a69c08422281639080b69d08552321739148649e) 102236166 zj bf bf)&&(bf.all (fun a=>ai.contains a)))&&(N (O 0x88b70a7075891064088d175088d5cf14c8ce7a362211f4a101e16015d69c15951b09801a117156013015052094045084003) mg jk bc bf))&&(N (O 0x84b6ca0c73c654889171010d6cf70c58e76215f75e5e061c01949a496093004) pg ft ar ak))&&((((bc.all (fun a=>ak.contains a))&&(N (O 0x28470240328588058121068e68f71180c50d24a6c86896cb8465476e27607216a369e5df55665465565765261a75b) ff fl ca bc))&&(d7 ff 10 14 ca))&&(d7 fl 10 14 bc)))&&((((d7 sw 11 14 bu)&&(d7 sw 11 14 ar))&&(d7 iz 11 14 bR))&&(bR.all (fun a=>ao.contains a))))&&((((d7 ol 11 14 bt)&&(N (O 0x4c47c21c364534049078e18f61154a8486cb5e28e06e176361e65f5d471775a) vs jn ap ai))&&(N (O 0xc03c624c5528586de10140728d59389971f10228840e59471a8a040a89c44b8dd) rj uc ar au))&&(N (O 0x1843024836057812d044e5cf75160c8cd2c858970b8878e04e166371675475569761265375b) vy ll au ai))))&&(((((((N (O 0x2566d40d23d785370810640b88760230578171068e6cf60c69180d66066375a) nd gm ar al)&&(N (O 0x1c87da0424e065434e1ca4dc0446627d635085b56179849e8dd5e3) ot nd ar ar))&&(N (O 0x5d614475c2ca8e2450) mr ot ar ar))&&(N (O 0x7843024830051806018d044e5cf1912cc74d88a8c858978b8867078225217a369f6967544d561771265375c61a65b) fv fm az aF))&&((((N (O 0xd23d48532566d76cf14c44e8cd2d07511427811846052c888770b8e066375a) ep jn au ai)&&(bk.all (fun a=>au.contains a)))&&(N (O 0x34804b4ca7c964635f3a00a35223a169e41411741571244244374064d30e75171068f60c61b) fv fm be aF))&&(N (O 0x30f0150d21571160940530db01815d11c09a0590037a1189) 200753 ij aj aj)))&&(((([ci,cd,cg,ch].all (fun r=>(cg::[ci,cd,ch]).contains r))&&([ci,cd,ch].all (fun r=>(ci::[cd,ch]).contains r)))&&([cd,ch].all (fun r=>(ch::[cd]).contains r)))&&(N (O 0x50f08c39121068e80d0d25172566d485315869d2dc8d90851847818231e220b) jn ep an aj)))&&((((N (O 0x49530f0031897a161b) ni xw X X)&&(N (O 0x8120778c80d7ce84f8908d15137987d981a85b89c8dd81f) uk ni X X))&&(N (O 0x30178248318460540788858970b7ce4cf6518546d77987d981a85b89c81d8e0) td tw X X))&&(N (O 0x20a20b82282308408539039151651769c69d) xd td X X))))&&(((((((N (O 0x39138f50b4865c95484c758a8238215454805035c24c158469d69b) fy jz X X)&&(N (O 0x2ca2c78e28df5434805c45814c550254f48c4d05cd59150e75c759) pu dn X X))&&(N (O 0x4d54d288a8087c98468cb7874043823433c044530130f34c7a17de65b658) s6 kt X X))&&(N (O 0x2c88e05d414244e75a) ib gf X X))&&((((N (O uv) s8 kt X X)&&(N (O 0x18961b0037a149530f18a61c0047a249631018861a0027a049430e) zr rp ap ap))&&(N (O 0x4d955b59c5dd51a498) ia vx aq aq))&&([63,4032,cs,cm,cp,ci,cd,cj,cf,ch].all (fun r=>(63::[4032,cs,cm,cp,ci,cd,cj,cf,ch]).contains r))))&&(((([4032,cs,cm,cp,ci,cd,cj,cf,ch].all (fun r=>(cp::[4032,cs,cm,ci,cd,cj,cf,ch]).contains r))&&([4032,cs,cm,ci,cd,cj,cf,ch].all (fun r=>(4032::[cs,cm,ci,cd,cj,cf,ch]).contains r)))&&([cs,cm,ci,cd,cj,cf,ch].all (fun r=>(cs::[cm,ci,cd,cj,cf,ch]).contains r)))&&([cm,ci,cd,cj,cf,ch].all (fun r=>(cm::[ci,cd,cj,cf,ch]).contains r))))&&(((([ci,cd,cj,cf,ch].all (fun r=>(cj::[ci,cd,cf,ch]).contains r))&&(N (O 0x1034864c750858954a5cb60c64d68e70f6d07518a1) iw dx al ak))&&(N (O 0x8cb88a7c778984680830f61b495003) fz fm aF aF))&&(N (O 0x5d42c87047426c360068564144e8e0) 31138631709 pk bh aN))))=true:=by decide +kernel
lemma d1:(((((((((([63,cs,cm,cp].all (fun r=>(63::[cs,cm,cp]).contains r))&&([cs,cm,cp].all (fun r=>(cs::[cm,cp]).contains r)))&&([cm,cp].all (fun r=>(cm::[cp]).contains r)))&&([cp].all (fun r=>(cp::[]).contains r)))&&((((N (O 0x78400260330548018189078e70f89158c28d80a48868978b5064878626206e172355e69f6966556174d275b) tc ie ax aj)&&(N (O 0x82220a69c08451639082320b69d085517391) mz tc an ax))&&(N (O 0x6554d23540537d61d768f34c08d8102116030407841857097c680878788a88b6e165e6a061f6e272375b658) ja fm bk bh))&&(N (O 0x4083da30246035488a85c7848e27d64508496037616558c77591812df8d344d78615e1525e3) ja fm ay ay)))&&((((N (O 0x39d41831c45935b3da20b2862072093d138d82389e81f821517592513515085100081083) ty tv aj aw)&&(N (O 0x18930f7a161b495003) vf vc aj aj))&&(N (O 0x6007066cc75265869e6c14073cd4533d939f68288884e8d485a3c31091557047102d6745751) ja ug X X))&&(N (O 0x50738980a08b68654d8500d16cc7d60576528c474079c) mv ln ap al)))&&((((N (O 0x31d19c61949b79a0183511d000d4cf7ce04c00b00a0475c98c81467e37e279f52109e0450045834d74d6493) rl ds ap aj)&&(N (O 0x2568543d50d26d73d320a80838908668b8476848c24431407456c18507ce34f6cc65182269e723758) kg ds ap aj))&&(N (O 0x6d28543d32560d764c7ce1d00516c360078264118460570688870b69e6a3758) 31632656192 df au ai))&&(N (O 0x51309781521269639409915d8db2d815c45a20700b78900a30881f0e30e23e044110540238d) pe jx an al)))&&(((((((N (O 0x8468250338520080169070e58f69128c88d50a6c854958b5468476e26204a152355e55f6166544d56d775a) 119275975 kd an ai)&&(N (O 0x20038168250368480530760848960a78b60c40d70e58f6908916126936546957167d779889975a7db81c8dd81f8e1) zk kd an ai))&&(N (O 0x18430260348578121068f51180d70958b8876614e37166946d56d761265375b) rl dm an aj))&&(N (O 0x18148260378430548620750868980a38b78c80d58e70f8908915136557d68177987d981a75b8dc89d81f8a1) 15270937472 rb an ak))&&((((N (O 0xc21033063473c840938a44b40e40f6126536d471569675771a71b8608a1) mz gm aw al)&&(N (O 0x4d44d540a34838930644b3c77046426836007456c18907ce80f78c8d184d6da65b) kg ds ao aj))&&(N (O 0x28b8a359710541171d) lr kb X X))&&(N (O 0x8536d70d22563d48d91582dc45a88710640805e360302) 28998107163 tj X X)))&&((((N (O 0x2152522941d31962d768f6cc70e64d6107518038408827c17848c528920672169e62065f6e2763) la gq X X)&&(N (O 0x6536977556126d671471d69b20b20920a82382182208508308439138f390) nt kc X X))&&(N (O 0x59771d8a310528b411) mw fx X X))&&(N (O 0x7d37978158d28968541d919d21b2d829c25a00508331138f) ox il X X)))&&((((N (O 0x8a371d10559728b411) 22906404864 li X X)&&(N (O 0x18961b0037a149530f18761900179f49330d) 357827904 jj X X))&&(N (O 0x1c805a7c24e065434e1ca7dc4c46620563500db8435614d94c14df01878049e15d8c55e3) kw jj X X))&&(N (O 0x5434805844c15c550254f48c5904cd5d150e) 26850100800 dn X X))))&&(((((((N (O 0x68480338520050165050e7cf3511cc4cd70a68888964b7065876e27e36de55f7564d765261c) 15267266574 wh X X)&&(N (O ux) vd gg X X))&&(N (O 0x809a1020e015404e60a11c6e27566507890db8d57cf4871597418df5d35cd0182d22cc457) ou vd X X))&&(N (O 0x5536d78550d22563d46d98db1582dc45a8478cb7c904684a3488a111e4200c11033023cd40f) 27924103194 lx X X))&&(((([63,4032,cm,db,cp,ci,cd,cj,cf,cg].all (fun r=>(cp::[63,4032,cm,db,ci,cd,cj,cf,cg]).contains r))&&([63,4032,cm,db,ci,cd,cj,cf,cg].all (fun r=>(4032::[63,cm,db,ci,cd,cj,cf,cg]).contains r)))&&([63,cm,db,ci,cd,cj,cf,cg].all (fun r=>(63::[cm,db,ci,cd,cj,cf,cg]).contains r)))&&([cm,db,ci,cd,cj,cf,cg].all (fun r=>(cm::[db,ci,cd,cj,cf,cg]).contains r))))&&((((X.all (fun a=>a==db||aw.contains a))&&([db,ci,cd,cj,cf,cg].all (fun r=>(db::[ci,cd,cj,cf,cg]).contains r)))&&([ci,cd,cj,cf,cg].all (fun r=>(cg::[ci,cd,cj,cf]).contains r)))&&([ci,cd,cj,cf].all (fun r=>(cj::[ci,cd,cf]).contains r))))&&(((([ci,cd,cf].all (fun r=>(cf::[ci,cd]).contains r))&&(N (O 0x2045026835058003811d04ce64f4d17cc24a5486c968b8466478624a06214a36d66d471571761265369c75b) fh ia bf bi))&&(N (O 0x5564d224a1c63c43824033404453018627de6dc658) ko fh bk bf))&&(N (O 0x8847828438c58007c130e18849461a) nc nc ay bk))))&&(((((((d7 nc 10 14 ay)&&(d7 er 11 14 bl))&&(N (O 0x5d415a8e07422c844e05911c0db018) fd oc bh aN))&&(d7 fd 10 14 bh))&&((((N (O 0x3c42428455406c128e89158c70d80b5066875de75f613) 6389784 tk X X)&&(N (O 0x38480320550068135068e7cf1d14cc64d1ca8c95c67476626a066176359e71f7166946557576526d36dc658) wd ie an ai))&&(N (O 0x18961b0037a149530f) 10385895 fl an an))&&(N (O 0x2562142951922d71d33c43824033004453416d068e70f60c75164d6e26a072161e76365f) rx fm bt ay)))&&((((N (O 0x6417456c3682704600) rx fm X X)&&(N (O 0x2202022142e32c52d725e6d88400d25463cc5626dc2448560ca3d00e15432551df1c11d3) 201376512 ul an an))&&([63,4032,cs,cm,db].all (fun r=>(63::[4032,cs,cm,db]).contains r)))&&([4032,cs,cm,db].all (fun r=>(4032::[cs,cm,db]).contains r))))&&(((([cs,cm,db].all (fun r=>(cs::[cm,db]).contains r))&&([cm,db].all (fun r=>(cm::[db]).contains r)))&&(an.all (fun a=>a==db||bt.contains a)))&&([db].all (fun r=>(db::[]).contains r)))))=true:=by decide +kernel
lemma d2:((((((((((d7 gy 10 14 bg)&&(N (O 0x4c74c804b34a7c96465df06016346216175e51309739605569238134210540444370038d3d06cc69971d6dc) 40812150784 jo ap ak))&&(N (O 0x64b1ca3477c94c604871135088f58c10e6e37e255e0e065c5d815a1570561130d5512094080) 41439723520 rt ap ak))&&(N (O 0x3ce6da5542488600c2) vk oe ap ap))&&((((N (O 0x4447428c32c05c170e88f28c58d58a6487c95cb1c64c75a26207a15e34de49f6d44d561b658) 50176122880 md ap ak)&&(d7 ss 11 14 (B 3951)))&&((B 3951).all (fun a=>ap.contains a)))&&(d7 iw 10 14 bd)))&&((((N (O 0xc41426d074e70f69160c64d54a5c858950b4864c78628e07166946d5757612653) oo dh az bd)&&(d7 oo 10 14 az))&&(d7 dx 10 14 bs))&&(d7 fh 9 14 bf)))&&((((d7 ss 11 14 ap)&&(d7 iz 11 14 bv))&&(d7 ol 11 14 (B 4015)))&&((B 4015).all (fun a=>aw.contains a))))&&(((((((d7 dl 10 14 bn)&&(d7 ko 9 14 bk))&&(N (O 0x2cd2991d320719f24144c4182d238645e3c075029668a7626c41516dd25708b3e30c524e2140a05422550e1) nj gy (B 4029) bg))&&(d7 nj 10 14 (B 4029)))&&((((N (O 0x31501261401319679734f04c64e00d1d07d10036c22448456496c668860768a80b62165e7206df6a26a375a) 24702092759 dl au al)&&(N (O 0x3404c604c1d26587de3c15470cd2536d985f38250840358910f29571b8a14455cb) uo mb bo be))&&(d7 wq 11 14 bo))&&(N (O 0x18430248360578121050f69180d58970b8874e16636d7) fh mj au ai)))&&((((N (O 0x1519461379631714f2ce74d8d02426c184484978628870788a8cb8a069f71a) 52613550129 eg au al)&&(N (O 0x69621581209739360a80818978600b3077440038c044171068e60f88c75170d6626a06617de76371f6dc658) pv df au ak))&&(N (O 0x80050608c21269839e38120780d51369909f50888358910f29571b4214048908c55cb8d1) my ii bf ay))&&(N (O rn) dm dm ar al)))&&((((N (O rn) dm dm ax aj)&&(N (O 0x8047c28838458c07817d078e80f89184c8cd20a1c81c91cb1c67a28e07e15164d44d54d74d269c65a65b65d658) fk gp bo az))&&(N (O 0x30f49561b0037a1189) me gq X X))&&(N (O 0xd509201411305615738c40d2432001822811c42c520628781e89f698719) va sk ai al))))&&((((((([ci,cd,cf,cg].all (fun r=>(ci::[cd,cf,cg]).contains r))&&(N (O 0x1843026034857812d044e74f5d148c8cd2c870958b8878e06614e37167546d56d76126536da) 46892321515 dm au ai))&&(d7 iz 11 14 ao))&&(d7 ol 11 14 aw))&&((((d7 du 11 14 al)&&(N (O 0x24724b18a3c13454433823044004593dd35b39a41c3183108537d78d58147968928df863) 14176800768 xu aj ai))&&([ci,cd,cj,cf,cg].all (fun r=>(ci::[cd,cj,cf,cg]).contains r)))&&(d7 dz 12 14 aj)))&&((((d7 pn 11 14 ak)&&(N (O oz) kg dm ai ai))&&(N (O 0x6537576d5612716694) 38168168675 kb X X))&&(N (O 0x8153922142136960977cf34c1ce20d6500518c30402c22c174478920660a7de7e06e265865a) lh gg X X)))&&((((N (O 0x18761979f4933014454043403c3382) gy lh X X)&&(N (O 0x3554d21d40537d665734c24e0cd8506d10401827846056c96462c86078ca74b7de8e072375a) 62277267072 wf ap al))&&(N (O 0x8477c88cb88a80978681f8605535540c10c23cd3ce6d96da) yn lc X X))&&(N (O 0x8c780884b88a7c97865df5205635a24e149e4413823c54043433003cd3d17596dd) og mr ao ak))))&&((((((([cm,cp,cd,cf].all (fun r=>(cp::[cm,cd,cf]).contains r))&&([cm,cd,cf].all (fun r=>(cm::[cd,cf]).contains r)))&&(N (O tm) 63250345600 dh X X))&&(N (O 0x5cf14c2d074e8cd0d22566d48530db01815d19c01a79908020480181e1e2206) gg fc ar al))&&((((N (O rq) 62277267130 dl ar al)&&(N (O 0x49848059c5845dd5c54d94c155b54351a502) ln tc ax ax))&&(N (O 0x8532570d26d63d489929d11841a8c714644805e360302) pp kb X X))&&(N (O 0x3c930640a34744b388) rh td X X)))&&(((([63,4032,cs,cm,cp,ci,cd,cf,cg,ch].all (fun r=>(ci::[63,4032,cs,cm,cp,cd,cf,cg,ch]).contains r))&&([63,4032,cs,cm,cp,cd,cf,cg,ch].all (fun r=>(63::[4032,cs,cm,cp,cd,cf,cg,ch]).contains r)))&&([4032,cs,cm,cp,cd,cf,cg,ch].all (fun r=>(cs::[4032,cm,cp,cd,cf,cg,ch]).contains r)))&&([4032,cm,cp,cd,cf,cg,ch].all (fun r=>(4032::[cm,cp,cd,cf,cg,ch]).contains r))))&&(((([cm,cp,cd,cf,cg,ch].all (fun r=>(cp::[cm,cd,cf,cg,ch]).contains r))&&([cm,cd,cf,cg,ch].all (fun r=>(cm::[cd,cf,cg,ch]).contains r)))&&([cd,cf,cg,ch].all (fun r=>(cg::[cd,cf,ch]).contains r)))&&([cd,cf,ch].all (fun r=>(cf::[cd,ch]).contains r)))))=true:=by decide +kernel
lemma g7:(((((((N (O tm) vi dc X X)&&((N (O 0x7d604465c1ca4e23508558d7814792) lu lu ap ax)&&(N (O 0x4d949859c5dd51a55b) my rk X X)))&&(ap.all (fun a=>a==cs||az.contains a)))&&(([63,cs,cm,cp].all (fun r=>(cs::[63,cm,cp]).contains r))&&(ap.all (fun a=>a==cp||bg.contains a))))&&(((([63,cm,cp].all (fun r=>(cp::[63,cm]).contains r))&&((ap.all (fun a=>a==cm||bd.contains a))&&([63,cm].all (fun r=>(cm::[63]).contains r))))&&((ap.all (fun a=>a==63||bf.contains a))&&([63].all (fun r=>(63::[]).contains r))))&&((N (O 0x30661234765310240828e71459a8a010328940f59571b8a140a71644b757) me uc au au)&&(N (O 0x61479a4a000218830e7578dd71389959f10128740d89689c79549b62100318930f) gm wd au an))))&&((((N (O 0x4223e146351308169920739f80d31e) ky lu ax ax)&&((N (O 0x28b59d7171114058a318749961300d30179f55b0cf51a08e) 20406075411 oi ax aq)&&(N (O 0x71311741529289405d35b1d87da00b30978805f16346101e1221603410c53c330040444238f) sj eg ax al)))&&(N (O 0x80750b08a3896864e306236165e0530945971164157121054437404116cc71d) mx jo an ak))&&((N (O 0x6a009a50262301d48579718b31101e49866205c4c47d61ca3500614db7c36551c934f4df4d94c1) fu oy an an)&&([63,cs,cm,cp,ci,cd,cj,cg].all (fun r=>(cj::[63,cs,cm,cp,ci,cd,cg]).contains r)))))&&(((([63,cs,cm,cp,ci,cd,cg].all (fun r=>(63::[cs,cm,cp,ci,cd,cg]).contains r))&&(([cs,cm,cp,ci,cd,cg].all (fun r=>(cs::[cm,cp,ci,cd,cg]).contains r))&&([cm,cp,ci,cd,cg].all (fun r=>(cp::[cm,ci,cd,cg]).contains r))))&&(([cm,ci,cd,cg].all (fun r=>(cm::[ci,cd,cg]).contains r))&&(N (O 0x20b39182369d517085) 33806219231 vi X X)))&&((N (O 0x3d60c425c54a8626d06d53c939708521d50b8236913531d9347694388312198306) oo dh X X)&&(N (O 0x18961b0037a149530f) 385971671 vd X X))))=true:=by decide +kernel
lemma k7:(((((((a1 fw 2952921088 51573235712 jg 0 0 5 Wj)&&(a1 kd 1077936148 30068178953 jt 32 32 6 Wk))&&(a1 ud 67108928 50332032 255 0 0 4 Up))&&(a1 2730 546 2184 511 0 0 3 Uq))&&((((a1 nv 536871458 167774344 jg 2080 2209 6 Ur)&&(a1 ei 2151694336 21476483072 mi 32 34 7 Us))&&(a1 rt 545260032 136316928 511 0 0 4 Ut))&&(a1 iw yl wg ga dt 0x259658a29658e3 10 Uu)))&&((((a1 er lp ke eb 32 32 11 Uv)&&(a1 ms 1610613312 43100669952 jg 2080 2210 7 Uw))&&(a1 md zi zl co eu ut 10 Ux))&&(a1 er lp ke eb 32 32 11 Uy)))&&((((a1 rb 2151678464 30068442496 0x7ffffff 2080 2145 6 Uz)&&(a1 s4 2684355106 43117447304 dg dp 0x8618e38e3 8 Va))&&(a1 tb 2151678486 30068442504 dd dp 0x822922922 9 Vb))&&(a1 12483 4162 8321 511 0 0 4 Vc)))=true:=by decide +kernel
lemma k8:(((((((a1 md zi zl co dp 0x8a28a2922 9 Vd)&&(a1 er lp ke eb dw 0x8669a68e4921 11 Ve))&&(a1 iw yl wg ga ew 0x238a28e2 10 Vf))&&(a1 er lp ke eb 32 32 11 Vg))&&((((a1 dx sq re ga 32 33 9 Vh)&&(a1 dx sq re ga 32 33 9 Vi))&&(a1 rr 33296 66568 511 0 0 4 Vj))&&(a1 dx sq re ga da 0x249248a4922 9 Vk)))&&((((a1 er lp ke eb zn zm 11 Gd)&&(a1 gw yi 129 255 0 0 4 Ge))&&(a1 ft yh 8589934729 jg 0 0 6 Gf))&&(a1 pk 1879216128 60280602624 es ew 0x238638e3 8 Gg)))&&((((a1 oc 1879216704 60280605696 cq dw 0x9658e3962961 10 Gh)&&(a1 nh 49668 264 255 0 0 4 Gi))&&(a1 gw yi 129 255 0 0 4 Gj))&&(a1 gf nz yd mi jh xy 7 Gk)))=true:=by decide +kernel
lemma k9:(((((((a1 s7 2155872294 38656278528 jg 0 0 5 Gl)&&(a1 tk 36880 65545 511 0 0 3 Gm))&&(a1 ia 3229749282 34360532993 dg dt 0x24963864924922 9 Gn))&&(a1 oj 3221225570 34359740545 jg 0 0 5 Go))&&((((a1 rf 49664 wj mi 0 0 3 Gp)&&(a1 rd 1073795648 wj es 32 32 4 Gq))&&(a1 kp 1073795652 12884902153 dg 32 32 6 Gr))&&(a1 lx 3221226048 8592818304 jg 0 0 4 Gs)))&&((((a1 ic 49684 30064837896 dg jh 0x218a0 6 Gt)&&(a1 lc 2160066560 vp 511 0 0 3 Gu))&&(a1 os 1073742420 30064772361 dg ew 0x228a2820 6 Gv))&&(a1 ts 805470720 167849088 dg 32 32 7 Gw)))&&((((a1 fd sr rg cq iq zv 8 Gx)&&(a1 fd sr rg cq gr yw 8 Gy))&&(a1 fd sr rg cq fe 0x8648619238a28a28a2 8 Gz))&&(a1 ks 12746802 2695176 dg jh 0x228a0 7 Ha)))=true:=by decide +kernel
lemma l3:(((((((a1 vj 2160230450 60132237320 cq dw 0x862924923823 9 Hb)&&(a1 dm lm kk co dp 0x8e28a48e0 9 Hc))&&(a1 vo 2160066610 vp mi 32 32 4 Hd))&&(a1 sy 2160197682 51540205568 dg 2080 2146 7 He))&&((((a1 ii ym xj es eu 0x861861 7 Hf)&&(a1 rc 2147533334 30064846216 co da 0x218a48628a0 8 Hg))&&(a1 sd 12730368 1650048 jt 32 33 6 Hh))&&(a1 dj ej jf co 32 32 9 Hi)))&&((((a1 dj ej jf co da 0x218a28a4922 9 Hj)&&(a1 dj ej jf co 32 33 9 Hk))&&(a1 fm 4243988 3212552 es eu 0x8e28e1 8 Hl))&&(a1 dj ej jf co 32 32 9 Hm)))&&((((a1 dj ej jf co dp 0x8a49248e2 9 Hn)&&(a1 uj 3221225536 4296802688 mi 0 0 3 Ho))&&(a1 uh 3221246016 4296810880 dg jh 0x228a1 6 Hp))&&(a1 vb 612368384 35129728 mi 0 0 3 Hq)))=true:=by decide +kernel
lemma l4:(((((((a1 zf 612368422 35129728 es 32 32 4 Hr)&&(a1 fl xr xx cq da 0x238e18e18a2 8 Hs))&&(a1 ct dk dr ck di 0x8e38609228e3921 10 Ht))&&(a1 ct dk dr ck da 0x209228e3921 10 Hu))&&((((a1 ff pc pd cq di 0x8649249248628a4 9 Hv)&&(a1 ct dk dr ck 32 32 10 Hw))&&(a1 ct dk dr ck 32 33 10 Hx))&&(a1 gy ye vv cq ew 0x228e28a5 9 Hy)))&&((((a1 ct dk dr ck 32 32 10 Hz)&&(a1 s5 3229765632 38656548864 es ew 0x218e38e3 8 Ia))&&(a1 ct dk dr ck 32 33 10 Ib))&&(a1 dl im gk co 32 33 9 Ic)))&&((((a1 dl im gk co ew 0x248a28e3 9 Id)&&(a1 dl im gk co eu 0x8e28e2 9 Ie))&&(a1 gp 2147532806 12884910088 jg jh xy 7 If))&&(a1 dl im gk co 32 33 9 Ig)))=true:=by decide +kernel
lemma l5:(((((((a1 dl im gk co da 0x229249238e2 9 Ih)&&(a1 ct dk dr ck 32 32 10 Ii))&&(a1 ct dk dr ck eu 0x8e3924 10 Ij))&&(a1 dj ej jf co 32 33 9 Ik))&&((((a1 gc 49684 66824 jg 0 0 6 Il)&&(a1 ii ym xj es eu 0x8e18e1 8 Im))&&(a1 dj ej jf co 32 32 9 In))&&(a1 ph 12763188 3211272 jt eu 0x8228a2 7 Io)))&&((((a1 dj ej jf co eu 0x8618a2 9 Ip)&&(a1 dj ej jf co da 0x23924921861 9 Iq))&&(a1 tj yh 8592818313 dg jh 0x218a0 6 Ir))&&(a1 jk uq ub dg 2080 2081 6 Is)))&&((((a1 fl xr xx cq eu 0x8218e3 8 It)&&(a1 ct dk dr ck dt 0x238638e3965823 10 Iu))&&(a1 ct dk dr ck 32 32 10 Iv))&&(a1 ct dk dr ck 32 32 10 Iw)))=true:=by decide +kernel
lemma l6:(((((((a1 gg 12747314 2698376 cq eu 0x8628a3 9 Ix)&&(a1 ct dk dr ck 32 32 10 Iy))&&(a1 ct dk dr ck 32 33 10 Iz))&&(a1 ze 537034752 167780352 511 0 0 3 Ja))&&((((a1 vr 3758264320 43134230528 es dp 0x8638e3923 8 Jb)&&(a1 ct dk dr ck 32 33 10 Jc))&&(a1 ct dk dr ck ew 0x238e5924 10 Jd))&&(a1 ct dk dr ck et 0x248e19658e4924861 10 Je)))&&((((a1 ct dk dr ck 32 32 10 Jf)&&(a1 ct dk dr ck 32 33 10 Jg))&&(a1 ct dk dr ck 32 32 10 Jh))&&(a1 um yy 137428992 jt 32 32 6 Ji)))&&((((a1 dj ej jf co da 0x218629208a2 8 Jj)&&(a1 14377014 12730422 1646592 jt 0 0 5 Jk))&&(a1 ff pc pd cq dp 0x8a28a28e3 8 Jl))&&(a1 ct dk dr ck dt 0x219229258e4921 10 Jm)))=true:=by decide +kernel
lemma l7:(((((((a1 jk uq ub dg 32 32 5 Jn)&&(a1 ff pc pd cq ew 0x208a38a3 8 Jo))&&(a1 ff pc pd cq eu 0x8a38a3 8 Jp))&&(a1 ct dk dr ck da 0x21924965861 10 Jq))&&((((a1 ct dk dr ck 32 32 10 Jr)&&(a1 ct dk dr ck di 0x964925924924862 10 Js))&&(a1 df lz kf dd 32 33 9 Jt))&&(a1 df lz kf dd eu ut 9 Ju)))&&((((a1 df lz kf dd 32 33 9 Jv)&&(a1 df lz kf dd di 0x8a48a49249238a2 9 Jw))&&(a1 df lz kf dd da 0x22924922922 9 Jx))&&(a1 cw em ed ce 2080 2145 11 Jy)))&&((((a1 lf yp vq ck da 0x228228a5965 10 Jz)&&(a1 lf yp vq ck dp 0x8228a5965 10 Ka))&&(a1 cw em ed ce 32 32 11 Kb))&&(a1 dq ej gh cn da 0x228a28e3823 10 Kc)))=true:=by decide +kernel
lemma l8:(((((((a1 cw em ed ce 32 32 11 Kd)&&(a1 ea js iy cn 32 33 10 Ke))&&(a1 ea js iy cn 32 33 10 Kf))&&(a1 ea js iy cn 32 33 10 Kg))&&((((a1 ea js iy cn 32 33 10 Kh)&&(a1 ea js iy cn 32 33 10 Ki))&&(a1 ea js iy cn di 0x9228a59659248e2 10 Kj))&&(a1 cw em ed ce 32 32 11 Kk)))&&((((a1 dq ej gh cn 32 32 10 Kl)&&(a1 cw em ed ce 32 32 11 Km))&&(a1 lh 3833593894 38706872321 cq eu ut 9 Kn))&&(a1 cw em ed ce 32 33 11 Ko)))&&((((a1 cw em ed ce 32 33 11 Kp)&&(a1 sv yy 64561938432 cq eu 0x8228a0 7 Kq))&&(a1 dq ej gh cn dp 0x8a2862920 9 Kr))&&(a1 dq ej gh cn 2080 2145 9 Ks)))=true:=by decide +kernel
lemma l9:(((((((a1 dq ej gh cn 2080 2146 9 Kt)&&(a1 xz 3288334406 4347134337 0x3fffffffffffff jh 0x21860 8 Ku))&&(a1 dq ej gh cn 32 32 9 Kv))&&(a1 dq ej gh cn dw 0x9248e58a28a0 9 Kw))&&((((a1 cw em ed ce dw 0x8659628a2924 11 Kx)&&(a1 cw em ed ce 32 33 11 Ky))&&(a1 cw em ed ce kq xm 11 Kz))&&(a1 cw em ed ce de xo 11 La)))&&((((a1 fh 3221245974 21474910209 dg dt 0x228638e38e38e1 8 Lb)&&(a1 wr 3225440320 21476746624 dd dp 0x8628a38e3 8 Lc))&&(a1 b4 ev fa cl uu ur 14 Ld))&&(a1 mj 3221246022 4294975873 dg dw 0x8618e38e38e3 8 Le)))&&((((a1 jn sn 12884910473 co ew 0x208e2922 9 Lf)&&(a1 vw 3758231616 34410080384 es 32 32 8 Lg))&&(a1 cu ec dy cq 32 32 9 Lh))&&(a1 cu ec dy cq 32 32 9 Li)))=true:=by decide +kernel
lemma j6:(((((((a1 cu ec dy cq iq zt 9 Lj)&&(a1 cu ec dy cq fe 0x8229249248e49248e2 9 Lk))&&(a1 cu ec dy cq dt 0x249249239248a2 9 Ll))&&(a1 iz yf wt ck fs yr 11 Lm))&&((((a1 iz yf wt ck gr yx 11 Ln)&&(a1 fb sp pl dg 32 32 8 Lo))&&(a1 fb sp pl dg 32 32 8 Lp))&&(a1 fb sp pl dg 2080 2145 8 Lq)))&&((((a1 dh io gi dd da 0x228a59628e1 10 Lr)&&(a1 du jq it cn 32 32 11 Ls))&&(a1 dl im gk co eu 0x8628a3 10 Lt))&&(a1 du jq it cn 32 32 11 Lu)))&&((((a1 du jq it cn 32 32 11 Lv)&&(a1 dh io gi dd jh xy 10 Lw))&&(a1 du jq it cn 32 32 11 Lx))&&(a1 gy ye vv cq dp 0x8e38a2965 10 Ly)))=true:=by decide +kernel
lemma j7:(((((((a1 du jq it cn 32 32 11 Lz)&&(a1 dl im gk co da 0x218a48a4862 9 Ma))&&(a1 du jq it cn de xq 11 Mb))&&(a1 wc 3221279318 30064846217 ck dw 0x9a59a69248e2 11 Mc))&&((((a1 xi 516 12888047880 4095 32 32 5 Md)&&(a1 zj 268435474 33555584 511 0 0 3 Me))&&(a1 jk uq ub dg jh 0x238a2 7 Mf))&&(a1 fl xr xx cq di 0x8e28e59659648a2 10 Mg)))&&((((a1 cx el ee ce 2080 2209 11 Mh)&&(a1 ll yg wi sf dp 0x8a08e4922 9 Mi))&&(a1 ll yg wi sf ew 0x208e4922 9 Mj))&&(a1 cx el ee ce 32 33 11 Mk)))&&((((a1 cx el ee ce 2080 2145 11 Ml)&&(a1 cx el ee ce 2080 2146 11 Mm))&&(a1 ep ny mo co 32 32 9 Mn))&&(a1 ep ny mo co 32 33 9 Mo)))=true:=by decide +kernel
lemma j8:(((((((a1 ep ny mo co 32 32 9 Mp)&&(a1 ep ny mo co da 0x238e4922921 9 Mq))&&(a1 ni 20486 1843201 jg 0 0 5 Mr))&&(a1 gu nz yc es 32 34 8 Ms))&&((((a1 lv sn xh cn da 0x218e08638e3 10 Mt)&&(a1 gf nz yd mi 0 0 5 Mu))&&(a1 gu nz yc es eu 0x861860 6 Mv))&&(a1 lv sn xh cn dp 0x8218e38e3 10 Mw)))&&((((a1 cx el ee ce 32 32 11 Mx)&&(a1 cx el ee ce 32 34 11 My))&&(a1 cx el ee ce 32 34 11 Mz))&&(a1 cx el ee ce 32 34 11 Na)))&&((((a1 cx el ee ce 32 34 11 Nb)&&(a1 cx el ee ce 32 34 11 Nc))&&(a1 gz sl pw co iq zu 8 Nd))&&(a1 gz sl pw co et 0x1f8628a28628e28a1 8 Nf)))=true:=by decide +kernel
lemma j9:(((((((a1 gz sl pw co di 0x8628a28628e28a1 8 Ng)&&(a1 cx el ee ce de xn 11 Nh))&&(a1 en ly jy ck 32 33 10 Ni))&&(a1 en ly jy ck 32 33 10 Nj))&&((((a1 en ly jy ck 32 33 10 Nk)&&(a1 en ly jy ck 32 33 10 Nl))&&(a1 en ly jy ck da 0x248a4925963 10 Nm))&&(a1 ds lk km co 32 32 9 Nn)))&&((((a1 ds lk km co 32 32 9 No)&&(a1 ds lk km co et o8 9 Np))&&(a1 ds lk km co et o8 9 Nq))&&(a1 ds lk km co di 0x8e1863924924921 9 Nr)))&&((((a1 cy ek ef cr 2080 2145 11 Ns)&&(a1 cy ek ef cr 2080 2145 11 Nt))&&(a1 cy ek ef cr 2080 2210 11 Nu))&&(a1 xc 3288334918 13073383817 yu da 0x238238e18a3 10 Nv)))=true:=by decide +kernel
lemma k3:(((((((a1 cy ek ef cr 32 32 11 Nw)&&(a1 cy ek ef cr 2080 2209 11 Nx))&&(a1 cy ek ef cr 32 34 11 Ny))&&(a1 cy ek ef cr 32 34 11 Nz))&&((((a1 cy ek ef cr 32 33 11 Oa)&&(a1 cy ek ef cr 32 33 11 Ob))&&(a1 cy ek ef cr 32 33 11 Oc))&&(a1 cy ek ef cr ez uf 11 Od)))&&((((a1 b4 ev fa cl da 0x229658e3922 14 Oe)&&(a1 nc 3221278726 12888842249 co 32 32 10 Of))&&(a1 ie 2151710738 25772498952 dg jh 0x228a3 7 Og))&&(a1 ex kv kx cn 32 33 10 Oh)))&&((((a1 ex kv kx cn 32 33 10 Oi)&&(a1 ex kv kx cn 32 32 10 Oj))&&(a1 ex kv kx cn 32 32 10 Ok))&&(a1 ex kv kx cn 32 33 10 Ol)))=true:=by decide +kernel
lemma k4:(((((((a1 ex kv kx cn dw 0x8a3925965862 10 Om)&&(a1 b4 ev fa cl fs yq 14 On))&&(a1 ss 3032662016 64596025344 cn di 0x8628a69269268a2 11 Oo))&&(a1 wq 3225440342 21476746625 cn dp 0x8e68e18a2 11 Op))&&((((a1 dm lm kk co 32 32 9 Oq)&&(a1 dm lm kk co 32 32 9 Os))&&(a1 dm lm kk co 32 33 9 Ot))&&(a1 dm lm kk co da 0x248a3924862 9 Ou)))&&((((a1 b4 ev fa cl dp 0x9249e4925 14 Ov)&&(a1 dz jp ix cz 32 33 12 Ow))&&(a1 dz jp ix cz 32 33 12 Ox))&&(a1 dz jp ix cz 32 33 12 Oy)))&&((((a1 dz jp ix cz 32 33 12 Oz)&&(a1 dz jp ix cz 32 34 12 Pa))&&(a1 dz jp ix cz gr yv 12 Pb))&&(a1 b4 ev fa cl dt 0x25a27923925963 14 Pc)))=true:=by decide +kernel
lemma k5:(((((((a1 wf 4243968 30067983616 jt 32 32 7 Pd)&&(a1 dh io gi dd 2080 2144 8 Ev))&&(a1 dh io gi dd 32 32 8 Ew))&&(a1 dh io gi dd dt 0x208628a2924922 8 Ex))&&((((a1 dh io gi dd dt 0x1f8628a2924922 8 Ey)&&(a1 dh io gi dd dw 0x8628a2924922 8 Ez))&&(a1 dc ey eo ce 2080 2146 11 Fa))&&(a1 dc ey eo ce 2080 2145 11 Fb)))&&((((a1 dc ey eo ce 2080 2145 11 Fc)&&(a1 dc ey eo ce 2080 2146 11 Fd))&&(a1 dc ey eo ce 32 33 11 Fe))&&(a1 dc ey eo ce 32 34 11 Ff)))&&((((a1 dc ey eo ce 32 33 11 Fg)&&(a1 dc ey eo ce fp fo 11 Fh))&&(a1 dc ey eo ce fp fo 11 Fi))&&(a1 dc ey eo ce fp fo 11 Fj)))=true:=by decide +kernel
lemma r8:(((((a1 dc ey eo ce kq xl 11 Fk)&&(a1 cu ec dy cq 32 32 9 Fl))&&((a1 cu ec dy cq 32 32 9 Fm)&&(a1 cu ec dy cq dw 0x8a1924924923 9 Fn)))&&((a1 cu ec dy cq ew 0x218228a2 9 Fo)&&(a1 cu ec dy cq ew 0x208a2924 9 Fp)))&&((a1 cu ec dy cq de xp 9 Fq)&&((a1 cu ec dy cq fe 0x8a38648e49238e3863 9 Fr)&&(a1 b4 ev fa cl cv kz 14 Fs))))=true:=by decide +kernel
lemma q6F:a4 fw 2952921088 51573235712 jg 0 0 5 [] Wj X=true:=by decide +kernel
lemma s0:a6 fw 5:=g9 (G (G k7)) a2 q6F
lemma s1:a6 jz 5:=b2 (U (G (G (G b6))) (a3 s0))
lemma d8:a6 eh 5:=b2 (U (F (G (G b6))) (a3 s1))
lemma E7:a6 ob 5:=b2 (U (I (G (G b6))) (a3 d8))
lemma S4:a6 jj 5:=b2 (U (H (G (G b6))) (a3 E7))
lemma A6:a6 il 5:=b2 (U (G (F (G b6))) (a3 S4))
lemma S5:a6 li 5:=b2 (U (F (F (G b6))) (a3 A6))
lemma E8:a6 fj 5:=b2 (U (I (F (G b6))) (a3 S5))
lemma q6G:a4 kd 1077936148 30068178953 jt 32 32 6 [] Wk ai=true:=by decide +kernel
lemma A7:V kd ai 6:=c4 (F (G k7)) (E (Z 4094 E8) a2) q6G
lemma Cr:V zp aj 6:=U (H (F (G b6))) A7
lemma q5S:a4 ud 67108928 50332032 255 0 0 4 [] Up au=true:=by decide +kernel
lemma Cd:V ud au 4:=c4 (I (G k7)) a2 q5S
lemma R2:V rm ak 4:=U (G (I (G b6))) Cd
lemma A4:V oa ak 4:=U (F (I (G b6))) R2
lemma q5T:a4 2730 546 2184 511 0 0 3 [] Uq X=true:=by decide +kernel
lemma q6e:a6 2730 3:=g9 (H (G k7)) a2 q5T
lemma q5U:a4 nv 536871458 167774344 jg 2080 2209 6 [] Ur ak=true:=by decide +kernel
lemma D9:V nv ak 6:=c4 (G (F k7)) (E A4 (E (Z 4093 q6e) a2)) q5U
lemma J8:V il ak 6:=U (I (I (G b6))) D9
lemma E0:V pb ak 6:=U (H (I (G b6))) J8
lemma J9:V la an 6:=U (G (H (G b6))) E0
lemma Vl:V ow ap 6:=U (F (H (G b6))) J9
lemma x1:V jd aj 4:=U (I (H (G b6))) A4
lemma Ce:V mx ap 4:=U (H (H (G b6))) Cd
lemma R3:V ka ak 4:=U (G (G (F b6))) R2
lemma R4:V ra aw 4:=U (F (G (F b6))) R3
lemma E1:V jl al 4:=U (I (G (F b6))) R4
lemma p0:V gl ai 4:=U (H (G (F b6))) E1
lemma A5:V sk al 4:=U (G (F (F b6))) p0
lemma x2:V kn aj 4:=U (F (F (F b6))) A5
lemma q5V:a4 ei 2151694336 21476483072 mi 32 34 7 [] Us be=true:=by decide +kernel
lemma q6f:V ei be 7:=c4 (F (F k7)) (E (a5 (I (F (F b6))) x2) a2) q5V
lemma E2:V ei aF 7:=U (H (F (F b6))) q6f
lemma R5:V ei bd 7:=U (G (I (F b6))) E2
lemma Cf:V ei az 7:=U (F (I (F b6))) R5
lemma q6g:V kh az 7:=U (I (I (F b6))) Cf
lemma K0:V pa aj 4:=U (H (I (F b6))) A4
lemma Vm:V xk aj 4:=U (G (H (F b6))) K0
lemma q6h:V 27917393920 ap 4:=U (F (H (F b6))) R3
lemma q5W:a4 rt 545260032 136316928 511 0 0 4 [] Ut ak=true:=by decide +kernel
lemma R6:V rt ak 4:=c4 (I (F k7)) a2 q5W
lemma Vn:V xf ap 4:=U (I (H (F b6))) R6
set_option maxHeartbeats 0 in
lemma q5X:a4 iw yl wg ga dt 0x259658a29658e3 10 [] Uu az=true:=by decide +kernel
lemma q6i:V iw az 10:=c4 (H (F k7)) (E (a5 (H (H (F b6))) Cr) (E (a5 (G (G (I b6))) Vl) (E (a5 (H (H (F b6))) x1) (E (a5 (G (G (I b6))) Ce) (E q6g (E Cf (E (a5 (H (H (F b6))) Vm) (E (a5 (G (G (I b6))) q6h) (E (a5 (G (G (I b6))) Vn) a2))))))))) q5X
lemma Cg:V dx bw 10:=U (F (G (I b6))) q6i
lemma q5Y:a4 er lp ke eb 32 32 11 [] Uv bw=true:=by decide +kernel
lemma q6j:Y er bw 11 []:=a7 (G (I k7)) (E Cg a2) q5Y
lemma R7:V pt aq 4:=U (I (G (I b6))) A5
lemma Vo:V ka aw 4:=U (H (G (I b6))) R4
lemma q5Z:a4 ms 1610613312 43100669952 jg 2080 2210 7 [] Uw aN=true:=by decide +kernel
lemma K1:V ms aN 7:=c4 (F (I k7)) (E (a5 (G (F (I b6))) R7) (E (a5 (F (F (I b6))) Vo) a2)) q5Z
lemma u3:V dn bj 7:=U (I (F (I b6))) K1
lemma q6k:V kw bc 7:=U (H (F (I b6))) u3
lemma q6l:V ry bc 7:=U (G (I (I b6))) u3
lemma q6m:V gx bc 7:=U (F (I (I b6))) u3
lemma Vp:V jj bc 7:=U (I (I (I b6))) K1
lemma q60:a4 md zi zl co eu ut 10 [] Ux bc=true:=by decide +kernel
lemma q6n:V md bc 10:=c4 (I (I k7)) (E q6k (E q6l (E q6m (E Vp a2)))) q60
lemma q61:a4 er lp ke eb 32 32 11 [cg] Uy bc=true:=by decide +kernel
lemma q6o:Y er bc 11 [cg]:=a7 (H (I k7)) (E q6n a2) q61
lemma x3:V jv al 6:=U (H (I (I b6))) J8
lemma R8:V gx ak 6:=U (G (H (I b6))) x3
lemma u4:V jo ak 4:=U (F (H (I b6))) R2
lemma Ch:V lw ak 4:=U (I (H (I b6))) u4
lemma Vq:V wo ak 4:=U (H (H (I b6))) p0
lemma q62:a4 rb 2151678464 30068442496 0x7ffffff 2080 2145 6 [] Uz ak=true:=by decide +kernel
lemma Ci:V rb ak 6:=c4 (G (H k7)) (E u4 (E Vq a2)) q62
lemma Cj:V so ak 4:=U (G (G (H b6))) u4
lemma E3:V eh ai 6:=U (F (G (H b6))) x3
lemma E4:V dv ai 6:=U (I (G (H b6))) E3
lemma Vr:V nf ak 6:=U (H (G (H b6))) E4
lemma q6p:V 42949675560 ak 4:=U (G (F (H b6))) R3
lemma q6q:V 45097159338 ak 6:=U (F (F (H b6))) Vr
lemma q63:a4 s4 2684355106 43117447304 dg dp 0x8618e38e3 8 [] Va ak=true:=by decide +kernel
lemma Vs:V s4 ak 8:=c4 (F (H k7)) (E R3 (E A4 (E q6p (E R2 (E D9 (E q6q a2)))))) q63
lemma Ck:V mr ak 8:=U (I (F (H b6))) Vs
lemma E5:V ie aj 8:=U (H (F (H b6))) Ck
lemma q6r:V ot ak 8:=U (G (I (H b6))) E5
lemma q64:a4 tb 2151678486 30068442504 dd dp 0x822922922 9 [] Vb ak=true:=by decide +kernel
lemma Vt:V tb ak 9:=c4 (I (H k7)) (E R8 (E Ch (E Ci (E Cj (E Vr (E q6r a2)))))) q64
lemma Cl:V kw ak 6:=U (F (I (H b6))) D9
lemma Vu:V xe bl 7:=U (I (I (H b6))) E2
lemma Vv:V xg ak 4:=U (H (I (H b6))) p0
lemma q65:a4 12483 4162 8321 511 0 0 4 [] Vc ai=true:=by decide +kernel
lemma Cm:V 12483 ai 4:=c4 (H (H k7)) a2 q65
lemma Cn:V zq ak 4:=U (G (H (H b6))) Cm
lemma Co:V vh ak 4:=U (F (H (H b6))) Cn
lemma Vw:V ob ak 6:=U (I (H (H b6))) D9
lemma Vx:V ox an 6:=U (H (H (H b6))) J9
lemma R9:V uc au 6:=U (G (G (G b5))) Vx
lemma Vy:V ry ak 6:=U (F (G (G b5))) R9
lemma Vz:V jj ak 6:=U (I (G (G b5))) J9
lemma q66:a4 md zi zl co dp 0x8a28a2922 9 [] Vd ak=true:=by decide +kernel
lemma S0:V md ak 9:=c4 (G (G k8)) (E Vw (E Co (E Cl (E Vy (E Vz (E R8 a2)))))) q66
lemma q67:a4 er lp ke eb dw 0x8669a68e4921 11 [cf,cg] Ve bl=true:=by decide +kernel
lemma q6s:Y er bl 11 [cf,cg]:=a7 (F (G k8)) (E (a5 (H (G (G b5))) Vt) (E (a5 (H (G (G b5))) Cl) (E (a5 (H (G (G b5))) R8) (E Vu (E (a5 (H (G (G b5))) Vv) (E (a5 (H (G (G b5))) Ch) (E (a5 (H (G (G b5))) Co) (E (a5 (H (G (G b5))) S0) a2)))))))) q67
lemma Wa:V kh bd 7:=U (G (F (G b5))) R5
lemma Wb:V wl bd 7:=U (F (F (G b5))) R5
lemma q68:a4 iw yl wg ga ew 0x238a28e2 10 [] Vf bd=true:=by decide +kernel
lemma Wc:V iw bd 10:=c4 (I (G k8)) (E Wa (E (a5 (I (F (G b5))) x3) (E R5 (E Wb (E (a5 (H (F (G b5))) Vl) a2))))) q68
lemma Cp:V dx bs 10:=U (G (I (G b5))) Wc
lemma q69:a4 er lp ke eb 32 32 11 [cj,cf,cg] Vg bs=true:=by decide +kernel
lemma q6t:Y er bs 11 [cj,cf,cg]:=a7 (H (G k8)) (E Cp a2) q69
lemma Wd:V nd ak 8:=U (F (I (G b5))) Vs
lemma We:V wn ak 4:=U (I (I (G b5))) p0
lemma q6u:Y dx bs 9 []:=g8 [] (Wg (by decide) (Cp))
lemma q6a:a4 dx sq re ga 32 33 9 [cd] Vh bc=true:=by decide +kernel
lemma q6v:Y dx bc 9 [cd]:=a7 (G (F k8)) (E Vp a2) q6a
lemma q6w:Y dx bw 9 [cd,cf]:=g8 [cd,cf] (Wg (by decide) (Cg))
lemma q6b:a4 dx sq re ga 32 33 9 [cd,cf,cg] Vi bl=true:=by decide +kernel
lemma q6x:Y dx bl 9 [cd,cf,cg]:=a7 (F (F k8)) (E Vu a2) q6b
lemma q6y:V 204473088 ak 4:=U (H (I (G b5))) A4
lemma q6c:a4 rr 33296 66568 511 0 0 4 [] Vj ai=true:=by decide +kernel
lemma E6:V rr ai 4:=c4 (I (F k8)) a2 q6c
lemma q6z:V 408946176 ak 4:=U (G (H (G b5))) E6
lemma q6d:a4 dx sq re ga da 0x249248a4922 9 [cd,cj,cf,cg] Vk ak=true:=by decide +kernel
lemma q6A:Y dx ak 9 [cd,cj,cf,cg]:=a7 (H (F k8)) (E Ci (E Vv (E Vq (E Vz (E q6y (E q6z (E We a2))))))) q6d
lemma q6B:Y dx ak 9 [cd,cf,cg]:=a9 cj (F (H (G b5))) q6x (a8 (I (H (G b5))) q6A)
lemma q6C:Y dx ak 9 [cd,cf]:=a9 cg (H (H (G b5))) q6w (a8 (G (G (F b5))) q6B)
lemma q6D:Y dx ak 9 [cd]:=a9 cf (F (G (F b5))) q6v (a8 (I (G (F b5))) q6C)
lemma q6E:Y dx ak 9 []:=a9 cd (H (G (F b5))) q6u (a8 (G (F (F b5))) q6D)
lemma Wf:V dx ak 9:=f5 q6E
lemma rH:V 28353496730 ak 8:=U (F (F (F b5))) Wd
set_option maxHeartbeats 0 in
lemma iE:a4 er lp ke eb zn zm 11 [cd,cj,cf,cg] Gd ak=true:=by decide +kernel
lemma rI:Y er ak 11 [cd,cj,cf,cg]:=a7 (G (I k8)) (E Cj (E Vt (E S0 (E Cl (E R8 (E Wd (E We (E Wf (E A4 (E Co (E Ch (E Cn (E Vy (E rH a2)))))))))))))) iE
lemma rJ:Y er ak 11 [cj,cf,cg]:=a9 cd (H (G (F b5))) q6t (a8 (I (F (F b5))) rI)
lemma rK:Y er ak 11 [cf,cg]:=a9 cj (F (H (G b5))) q6s (a8 (H (F (F b5))) rJ)
lemma rL:Y er ak 11 [cg]:=a9 cf (F (G (F b5))) q6o (a8 (G (I (F b5))) rK)
lemma rM:Y er ak 11 []:=a9 cg (H (H (G b5))) q6j (a8 (F (I (F b5))) rL)
lemma Pi:V er ak 11:=f5 rM
lemma M6:V pn ak 11:=U (I (I (F b5))) Pi
lemma rN:V 50176125824 ao 11:=U (H (I (F b5))) M6
lemma rO:Y b4 cc 14 cc:=e0 d9 e1 (G (H (F b5))) (a5 (F (H (F b5))) rN)
lemma iF:a4 gw yi 129 255 0 0 4 [] Ge au=true:=by decide +kernel
lemma M7:V gw au 4:=c4 (F (I k8)) a2 iF
lemma k6:V jr ai 4:=U (I (H (F b5))) M7
lemma y3:V sc ai 4:=U (H (H (F b5))) k6
lemma M8:V tu aw 4:=U (G (G (I b5))) y3
lemma M9:V tv aw 4:=U (F (G (I b5))) M8
lemma X0:V s9 aq 4:=U (I (G (I b5))) M9
lemma iG:a4 ft yh 8589934729 jg 0 0 6 [] Gf ak=true:=by decide +kernel
lemma q2:V ft ak 6:=c4 (I (I k8)) a2 iG
lemma r9:V gc ai 6:=U (H (G (I b5))) q2
lemma o1:V eg al 6:=U (G (F (I b5))) r9
lemma X1:V nr aw 6:=U (F (F (I b5))) o1
lemma X2:V uz aw 6:=U (I (F (I b5))) X1
lemma rP:V 53435633664 aw 6:=U (H (F (I b5))) X2
lemma iH:a4 pk 1879216128 60280602624 es ew 0x238638e3 8 [] Gg aN=true:=by decide +kernel
lemma X3:V pk aN 8:=c4 (H (I k8)) (E (a5 (G (F (I b6))) R7) (E (a5 (G (F (I b6))) X0) (E (a5 (F (F (I b6))) M8) (E (a5 (F (F (I b6))) rP) (E (a5 (F (F (I b6))) M9) a2))))) iH
lemma rQ:V 687868480 aq 4:=U (G (I (I b5))) Cm
lemma rR:V 553785408 aq 4:=U (F (I (I b5))) k6
lemma iI:a4 oc 1879216704 60280605696 cq dw 0x9658e3962961 10 [] Gh aN=true:=by decide +kernel
lemma N0:V oc aN 10:=c4 (G (H k8)) (E X3 (E (a5 (F (F (I b6))) M8) (E K1 (E (a5 (G (F (I b6))) rQ) (E (a5 (F (F (I b6))) X2) (E (a5 (F (F (I b6))) X1) (E (a5 (G (F (I b6))) rR) (E (a5 (F (F (I b6))) Vo) a2)))))))) iI
lemma rS:Y b4 aN 14 aN:=e0 d9 e1 (I (I (I b5))) N0
lemma Pj:V fc bq 10:=U (H (I (I b5))) N0
lemma rT:Y b4 bq 14 bq:=e0 d9 e1 (G (H (I b5))) Pj
lemma rU:V fr aq 6:=U (F (H (I b5))) r9
lemma N1:V iv aq 4:=U (I (H (I b5))) k6
lemma X4:V lj aj 4:=U (H (H (I b5))) k6
lemma iJ:a4 nh 49668 264 255 0 0 4 [] Gi ai=true:=by decide +kernel
lemma t0:V nh ai 4:=c4 (F (H k8)) a2 iJ
lemma Pk:V vz aj 4:=U (G (G (H b5))) t0
lemma X5:V ta aq 4:=U (F (G (H b5))) k6
lemma iK:a4 gw yi 129 255 0 0 4 [] Gj ak=true:=by decide +kernel
lemma Pl:V gw ak 4:=c4 (I (H k8)) a2 iK
lemma X6:V oy an 4:=U (I (G (H b5))) Pl
lemma H2:V rp ap 4:=U (H (G (H b5))) X6
lemma Pm:V fu ap 4:=U (G (F (H b5))) H2
lemma H3:V gv ap 4:=U (F (F (H b5))) M7
lemma H4:V kr ap 4:=U (I (F (H b5))) H3
lemma iL:a4 gf nz yd mi jh xy 7 [] Gk bg=true:=by decide +kernel
lemma rV:V gf bg 7:=c4 (H (H k8)) (E (a5 (H (F (H b5))) Pm) (E (a5 (H (F (H b5))) H4) (E (a5 (H (F (H b5))) H3) a2))) iL
lemma Pn:V ib bi 7:=U (G (I (H b5))) rV
lemma iM:a4 s7 2155872294 38656278528 jg 0 0 5 [] Gl ai=true:=by decide +kernel
lemma Po:V s7 ai 5:=c4 (G (G k9)) a2 iM
lemma H5:V ov ai 5:=U (F (I (H b5))) Po
lemma Pp:V 9318435 aq 5:=U (I (I (H b5))) H5
lemma iN:a4 tk 36880 65545 511 0 0 3 [] Gm X=true:=by decide +kernel
lemma y4:a6 tk 3:=g9 (F (G k9)) a2 iN
lemma rW:a6 36516274176 3:=b2 (U (H (I (H b5))) (a3 y4))
lemma rX:V zr aj 4:=U (G (H (H b5))) X4
set_option maxHeartbeats 0 in
lemma iO:a4 ia 3229749282 34360532993 dg dt 0x24963864924922 9 [] Gn bi=true:=by decide +kernel
lemma Pq:V ia bi 9:=c4 (I (G k9)) (E (a5 (F (H (H b5))) rU) (E (a5 (F (H (H b5))) N1) (E (a5 (I (H (H b5))) X4) (E (a5 (I (H (H b5))) Pk) (E (a5 (F (H (H b5))) X5) (E Pn (E (a5 (F (H (H b5))) Pp) (E (Z 2043 rW) (E (a5 (I (H (H b5))) rX) a2))))))))) iO
lemma rY:Y b4 bi 14 bi:=e0 d9 e1 (H (H (H b5))) Pq
lemma rZ:Y b4 bL 14 bL:=e0 d9 e1 (G (G (G c5))) (a5 (F (G (G c5))) M6)
lemma sB:V fq br 10:=U (I (G (G c5))) N0
lemma sC:Y b4 br 14 br:=e0 d9 e1 (H (G (G c5))) sB
lemma iP:a4 oj 3221225570 34359740545 jg 0 0 5 [] Go X=true:=by decide +kernel
lemma N2:a6 oj 5:=g9 (H (G k9)) a2 iP
lemma w3:a6 th 5:=b2 (U (G (F (G c5))) (a3 N2))
lemma H6:a6 pg 5:=b2 (U (F (F (G c5))) (a3 w3))
lemma Pr:a6 nr 5:=b2 (U (I (F (G c5))) (a3 H6))
lemma w4:a6 eg 5:=b2 (U (H (F (G c5))) (a3 Pr))
lemma q3:a6 gc 5:=b2 (U (G (I (G c5))) (a3 w4))
lemma C6:a6 dv 5:=b2 (U (F (I (G c5))) (a3 d8))
lemma n2:a6 dn 5:=b2 (U (I (I (G c5))) (a3 d8))
lemma H7:a6 kl 5:=b2 (U (H (I (G c5))) (a3 q3))
lemma X7:a6 uo 5:=b2 (U (G (H (G c5))) (a3 q3))
lemma iQ:a4 rf 49664 wj mi 0 0 3 [] Gp X=true:=by decide +kernel
lemma X8:a6 rf 3:=g9 (G (F k9)) a2 iQ
lemma iR:a4 rd 1073795648 wj es 32 32 4 [] Gq X=true:=by decide +kernel
lemma X9:a6 rd 4:=g9 (F (F k9)) (E X8 a2) iR
lemma Y0:a6 ml 3:=b2 (U (F (H (G c5))) (a3 y4))
lemma iS:a4 kp 1073795652 12884902153 dg 32 32 6 [] Gr X=true:=by decide +kernel
lemma y5:a6 kp 6:=g9 (I (F k9)) (E C6 a2) iS
lemma iT:a4 lx 3221226048 8592818304 jg 0 0 4 [] Gs X=true:=by decide +kernel
lemma C7:a6 lx 4:=g9 (H (F k9)) a2 iT
lemma H8:a6 od 4:=b2 (U (I (H (G c5))) (a3 C7))
lemma Y1:a6 yo 4:=b2 (U (H (H (G c5))) (a3 H8))
lemma Ps:a6 wh 4:=b2 (U (G (G (F c5))) (a3 Y1))
lemma iU:a4 ic 49684 30064837896 dg jh 0x218a0 6 [] Gt X=true:=by decide +kernel
lemma H9:a6 ic 6:=g9 (G (I k9)) (E q3 (E X8 (E Ps a2))) iU
lemma iV:a4 lc 2160066560 vp 511 0 0 3 [] Gu X=true:=by decide +kernel
lemma C8:a6 lc 3:=g9 (F (I k9)) a2 iV
lemma N3:a6 xt 3:=b2 (U (F (G (F c5))) (a3 C8))
lemma N4:a6 rr 3:=b2 (U (I (G (F c5))) (a3 N3))
lemma sD:a6 22548578325 3:=b2 (U (H (G (F c5))) (a3 y4))
lemma sE:a6 1365 3:=b2 (U (G (F (F c5))) (a3 y4))
lemma sF:a6 1820 3:=b2 (U (F (F (F c5))) (a3 y4))
lemma iW:a4 os 1073742420 30064772361 dg ew 0x228a2820 6 [] Gv X=true:=by decide +kernel
lemma N5:a6 os 6:=g9 (I (I k9)) (E C6 (E n2 (E sD (E sE (E sF a2))))) iW
lemma iX:a4 ts 805470720 167849088 dg 32 32 7 [] Gw aw=true:=by decide +kernel
lemma Y2:V ts aw 7:=c4 (H (I k9)) (E X1 a2) iX
lemma w5:V jx al 7:=U (I (F (F c5))) Y2
lemma Y3:V ic ar 7:=U (H (F (F c5))) w5
lemma iY:a4 fd sr rg cq iq zv 8 [] Gx ar=true:=by decide +kernel
lemma sG:Y fd ar 8 []:=a7 (G (H k9)) (E (Z 3583 d8) (E (Z 3583 q3) (E (Z 3583 C6) (E (Z 3583 n2) (E (Z 3583 H7) (E (Z 3583 X7) (E (Z 3583 X9) (E (Z 3583 Y0) (E (Z 3583 y5) (E (Z 3583 H9) (E (Z 3583 N4) (E (Z 3583 N5) (E Y3 a2))))))))))))) iY
lemma C9:V dv an 6:=U (G (I (F c5))) Vx
lemma Pt:V 20805 an 4:=U (F (I (F c5))) H3
lemma Y4:V ij al 4:=U (I (I (F c5))) k6
lemma t1:V ij aj 4:=U (H (I (F c5))) Y4
lemma Y5:V ul an 4:=U (G (H (F c5))) t1
lemma N6:V ld an 4:=U (F (H (F c5))) Y5
lemma iZ:a4 fd sr rg cq gr yw 8 [cf] Gy an=true:=by decide +kernel
lemma sH:Y fd an 8 [cf]:=a7 (F (H k9)) (E (Z 3839 d8) (E (Z 3839 q3) (E (Z 3839 C6) (E (Z 3839 n2) (E (Z 3839 H7) (E (Z 3839 X7) (E (Z 3839 X9) (E (Z 3839 Y0) (E (Z 3839 y5) (E (Z 3839 H9) (E (Z 3839 N4) (E (Z 3839 N5) (E C9 (E Pt (E N6 a2))))))))))))))) iZ
lemma jA:a4 fd sr rg cq fe 0x8648619238a28a28a2 8 [cj,cf] Gz X=true:=by decide +kernel
lemma sI:Y fd X 8 [cj,cf]:=a7 (I (H k9)) (E (a3 d8) (E (a3 q3) (E (a3 C6) (E (a3 n2) (E (a3 H7) (E (a3 X7) (E (a3 X9) (E (a3 Y0) (E (a3 y5) (E (a3 H9) (E (a3 N4) (E (a3 N5) a2)))))))))))) jA
lemma sJ:Y fd X 8 [cf]:=a9 cj (I (H (F c5))) sH (a8 (H (H (F c5))) sI)
lemma sK:Y fd X 8 []:=a9 cf (G (G (I c5))) sG (a8 (F (G (I c5))) sJ)
lemma N7:a6 fd 8:=b2 (f5 sK)
lemma t4:a6 gg 8:=b2 (U (I (G (I c5))) (a3 N7))
lemma D0:a6 nj 8:=b2 (U (H (G (I c5))) (a3 t4))
lemma Pu:a6 zd 8:=b2 (U (G (F (I c5))) (a3 D0))
lemma I0:a6 fg 5:=b2 (U (F (F (I c5))) (a3 s0))
lemma I1:a6 oh 5:=b2 (U (I (F (I c5))) (a3 s1))
lemma Pv:V yk aj 4:=U (H (F (I c5))) k6
lemma sL:V 45097328682 aj 6:=U (G (I (I c5))) q2
lemma I2:V gq aj 6:=U (F (I (I c5))) D9
lemma Y6:V rp aj 4:=U (I (I (I c5))) t1
lemma jB:a4 ks 12746802 2695176 dg jh 0x228a0 7 [] Ha aj=true:=by decide +kernel
lemma I3:V ks aj 7:=c4 (H (H k9)) (E I2 (E t1 (E Y6 a2))) jB
lemma jC:a4 vj 2160230450 60132237320 cq dw 0x862924923823 9 [] Hb aj=true:=by decide +kernel
lemma sM:V vj aj 9:=c4 (G (G l3)) (E (Z 4091 I0) (E E5 (E (Z 4091 I1) (E t1 (E Pk (E Pv (E sL (E I3 a2)))))))) jC
lemma Y7:V s3 aq 9:=U (H (I (I c5))) sM
lemma sN:V 11811205120 aj 4:=U (G (H (I c5))) k6
lemma sO:V jc aj 6:=U (F (H (I c5))) q2
lemma I4:V me aj 6:=U (I (H (I c5))) I2
lemma w6:a6 ig 5:=b2 (U (H (H (I c5))) (a3 d8))
lemma jD:a4 dm lm kk co dp 0x8e28a48e0 9 [] Hc aj=true:=by decide +kernel
lemma N8:V dm aj 9:=c4 (F (G l3)) (E E5 (E (Z 4091 d8) (E sN (E sO (E I4 (E (Z 4091 w6) a2)))))) jD
lemma Pw:V mq ak 9:=U (G (G (H c5))) N8
lemma Px:V mq aq 9:=U (F (G (H c5))) Pw
lemma jE:a4 vo 2160066610 vp mi 32 32 4 [] Hd X=true:=by decide +kernel
lemma sP:a6 vo 4:=g9 (I (G l3)) (E C8 a2) jE
lemma sQ:V 53687296050 ai 5:=U (I (G (H c5))) H5
lemma jF:a4 sy 2160197682 51540205568 dg 2080 2146 7 [] He ai=true:=by decide +kernel
lemma Py:V sy ai 7:=c4 (H (G l3)) (E (Z 4094 sP) (E sQ a2)) jF
lemma N9:V ks aq 7:=U (H (G (H c5))) Py
lemma Y8:a6 nx 5:=b2 (U (G (F (H c5))) (a3 Pr))
lemma Pz:a6 gp 5:=b2 (U (F (F (H c5))) (a3 Y8))
lemma sR:a6 yj 5:=b2 (U (I (F (H c5))) (a3 q3))
lemma Y9:a6 ru 5:=b2 (U (H (F (H c5))) (a3 sR))
lemma sS:a6 ow 5:=b2 (U (G (I (H c5))) (a3 s1))
lemma Qa:a6 nf 5:=b2 (U (F (I (H c5))) (a3 A6))
lemma jG:a4 ii ym xj es eu 0x861861 7 [] Hf X=true:=by decide +kernel
lemma I5:a6 ii 7:=g9 (G (F l3)) (E Pz (E Y9 (E sS (E Qa a2)))) jG
lemma sT:a6 rj 5:=b2 (U (I (I (H c5))) (a3 d8))
lemma Qb:a6 wm 5:=b2 (U (H (I (H c5))) (a3 A6))
lemma sU:a6 27917395610 6:=b2 (U (G (H (H c5))) (a3 N5))
lemma jH:a4 rc 2147533334 30064846216 co da 0x218a48628a0 8 [] Hg X=true:=by decide +kernel
lemma Z0:a6 rc 8:=g9 (F (F l3)) (E I5 (E sT (E q3 (E H9 (E N4 (E Qb (E sU a2))))))) jH
lemma I6:a6 si 8:=b2 (U (F (H (H c5))) (a3 Z0))
lemma m4:a6 gq 5:=b2 (U (I (H (H c5))) (a3 E7))
lemma D1:a6 ua 6:=b2 (U (H (H (H c5))) (a3 H9))
lemma O0:a6 xv 6:=b2 (U (G (G (G c2))) (a3 D1))
lemma Z1:V oy aj 4:=U (F (G (G c2))) t1
lemma jI:a4 sd 12730368 1650048 jt 32 33 6 [] Hh aj=true:=by decide +kernel
lemma Qc:V sd aj 6:=c4 (I (F l3)) (E Z1 a2) jI
lemma y6:a6 mh 5:=b2 (U (I (G (G c2))) (a3 E7))
lemma sV:V 15978240 bq 8:=U (H (G (G c2))) X3
lemma jJ:a4 dj ej jf co 32 32 9 [] Hi bq=true:=by decide +kernel
lemma sW:Y dj bq 9 []:=a7 (H (F l3)) (E sV a2) jJ
lemma Qd:V eg ar 6:=U (G (F (G c2))) o1
lemma sX:V yk ar 4:=U (F (F (G c2))) H2
lemma sY:V ij ar 4:=U (I (F (G c2))) X6
lemma Z2:V gx ar 6:=U (H (F (G c2))) R9
lemma sZ:V jw ar 6:=U (G (I (G c2))) r9
lemma tA:V gc ar 6:=U (F (I (G c2))) r9
lemma tB:V kt ar 7:=U (I (I (G c2))) I3
lemma jK:a4 dj ej jf co da 0x218a28a4922 9 [] Hj ar=true:=by decide +kernel
lemma D2:V dj ar 9:=c4 (G (I l3)) (E Qd (E sX (E sY (E Z2 (E sZ (E tA (E tB a2))))))) jK
lemma tC:Y dj bp 9 [ch]:=g8 [ch] (a5 (H (I (G c2))) D2)
lemma tD:V jv bx 7:=U (G (H (G c2))) u3
lemma jL:a4 dj ej jf co 32 33 9 [cf,ch] Hk bx=true:=by decide +kernel
lemma tE:Y dj bx 9 [cf,ch]:=a7 (F (I l3)) (E tD a2) jL
lemma O1:V lu ax 4:=U (F (H (G c2))) M7
lemma I7:V ky an 4:=U (I (H (G c2))) O1
lemma y7:a6 gx 5:=b2 (U (H (H (G c2))) (a3 E7))
lemma jM:a4 fm 4243988 3212552 es eu 0x8e28e1 8 [] Hl aF=true:=by decide +kernel
lemma w7:V fm aF 8:=c4 (I (I l3)) (E (a5 (G (G (F c2))) x3) (E (a5 (F (G (F c2))) I7) (E (Z 3831 y7) (E (a5 (G (G (F c2))) A5) a2)))) jM
lemma jN:a4 dj ej jf co 32 32 9 [cf,cg,ch] Hm aF=true:=by decide +kernel
lemma tF:Y dj aF 9 [cf,cg,ch]:=a7 (H (I l3)) (E w7 a2) jN
lemma tG:V se al 4:=U (I (G (F c2))) t0
lemma jO:a4 dj ej jf co dp 0x8a49248e2 9 [cj,cf,cg,ch] Hn al=true:=by decide +kernel
lemma tH:Y dj al 9 [cj,cf,cg,ch]:=a7 (G (H l3)) (E x3 (E (Z 4087 y7) (E tG (E Y4 (E A5 (E o1 a2)))))) jO
lemma tI:Y dj al 9 [cf,cg,ch]:=a9 cj (H (G (F c2))) tF (a8 (G (F (F c2))) tH)
lemma tJ:Y dj al 9 [cf,ch]:=a9 cg (F (F (F c2))) tE (a8 (I (F (F c2))) tI)
lemma tK:Y dj al 9 [ch]:=a9 cf (H (F (F c2))) tC (a8 (G (I (F c2))) tJ)
lemma tL:Y dj al 9 []:=a9 ch (F (I (F c2))) sW (a8 (I (I (F c2))) tK)
lemma Z3:V dj al 9:=f5 tL
lemma I8:a6 pf 4:=b2 (U (H (I (F c2))) (a3 C7))
lemma Qe:a6 1864128 3:=b2 (U (G (H (F c2))) (a3 X8))
lemma jP:a4 uj 3221225536 4296802688 mi 0 0 3 [] Ho X=true:=by decide +kernel
lemma Qf:a6 uj 3:=g9 (F (H l3)) a2 jP
lemma jQ:a4 uh 3221246016 4296810880 dg jh 0x228a1 6 [] Hp al=true:=by decide +kernel
lemma Qg:V uh al 6:=c4 (I (H l3)) (E (Z 4087 I8) (E (Z 4087 Qe) (E (Z 4087 Qf) a2))) jQ
lemma Z4:V mg ap 6:=U (F (H (F c2))) Qg
lemma jR:a4 vb 612368384 35129728 mi 0 0 3 [] Hq X=true:=by decide +kernel
lemma Qh:a6 vb 3:=g9 (H (H l3)) a2 jR
lemma jS:a4 zf 612368422 35129728 es 32 32 4 [] Hr X=true:=by decide +kernel
lemma tM:a6 zf 4:=g9 (G (G l4)) (E Qh a2) jS
lemma tN:a6 10119590 4:=b2 (U (I (H (F c2))) (a3 tM))
lemma O2:a6 pm 4:=b2 (U (H (H (F c2))) (a3 H8))
lemma Qi:a6 vm 4:=b2 (U (G (G (I c2))) (a3 O2))
lemma Qj:a6 11184768 4:=b2 (U (F (G (I c2))) (a3 Qi))
lemma jT:a4 fl xr xx cq da 0x238e18e18a2 8 [] Hs ap=true:=by decide +kernel
lemma Qk:V fl ap 8:=c4 (F (G l4)) (E (Z 3967 H6) (E (Z 3967 y6) (E (Z 3967 O0) (E H2 (E Z4 (E (Z 3967 tN) (E (Z 3967 Qj) a2))))))) jT
lemma tO:V 374957440 an 6:=U (I (G (I c2))) Qc
lemma tP:V sd al 6:=U (H (G (I c2))) tO
set_option maxHeartbeats 0 in
lemma jU:a4 ct dk dr ck di 0x8e38609228e3921 10 [] Ht bd=true:=by decide +kernel
lemma tQ:Y ct bd 10 []:=a7 (I (G l4)) (E (Z 3959 I6) (E (Z 3959 m4) (E (Z 3959 O0) (E (a5 (I (F (G b5))) x3) (E (a5 (I (F (G b5))) w5) (E (Z 3959 y6) (E (a5 (I (F (G b5))) Z3) (E (a5 (H (F (G b5))) Qk) (E (a5 (H (F (G b5))) Z4) (E (a5 (I (F (G b5))) tP) a2)))))))))) jU
lemma jV:a4 ct dk dr ck da 0x209228e3921 10 [cd] Hu al=true:=by decide +kernel
lemma tR:Y ct al 10 [cd]:=a7 (H (G l4)) (E (Z 4087 I6) (E (Z 4087 m4) (E (Z 4087 O0) (E x3 (E w5 (E (Z 4087 y6) (E Z3 a2))))))) jV
lemma tS:Y ct al 10 []:=a9 cd (G (F (I c2))) tQ (a8 (G (F (F b5))) tR)
lemma I9:V rz aj 4:=U (F (F (I c2))) t0
lemma O3:V ky aj 4:=U (I (F (I c2))) I9
lemma Ql:V nx aj 6:=U (H (F (I c2))) q2
lemma Z5:V mb aj 6:=U (G (I (I c2))) Ql
lemma Z6:V vc aj 7:=U (F (I (I c2))) Y2
lemma Z7:V jr aj 4:=U (I (I (I c2))) k6
lemma O4:V sx aj 4:=U (H (I (I c2))) y3
lemma O5:V tx aj 4:=U (G (H (I c2))) R6
lemma tT:V 402751512 aj 4:=U (F (H (I c2))) O5
lemma tU:V rv aj 7:=U (I (H (I c2))) I3
lemma jW:a4 ff pc pd cq di 0x8649249248628a4 9 [] Hv aj=true:=by decide +kernel
lemma Z8:V ff aj 9:=c4 (G (F l4)) (E O3 (E I2 (E Z5 (E Z6 (E K0 (E Z7 (E O4 (E O5 (E tT (E tU a2)))))))))) jW
lemma Qm:V fl ar 9:=U (H (H (I c2))) Z8
lemma jX:a4 ct dk dr ck 32 32 10 [cm] Hw bc=true:=by decide +kernel
lemma tV:Y ct bc 10 [cm]:=a7 (F (F l4)) (E (a5 (G (G (H c2))) Qm) a2) jX
lemma Qn:V fm bl 8:=U (F (G (H c2))) w7
lemma jY:a4 ct dk dr ck 32 33 10 [cm,cf] Hx bl=true:=by decide +kernel
lemma tW:Y ct bl 10 [cm,cf]:=a7 (I (F l4)) (E Qn a2) jY
lemma tX:a6 119304192 3:=b2 (U (I (G (H c2))) (a3 Qe))
lemma O6:V fw ap 6:=U (H (G (H c2))) E0
lemma Qo:V fx ap 6:=U (G (F (H c2))) O6
lemma Z9:V fy ap 6:=U (F (F (H c2))) O6
lemma J0:a6 kc 5:=b2 (U (I (F (H c2))) (a3 N2))
lemma J1:a6 fr 5:=b2 (U (H (F (H c2))) (a3 J0))
lemma tY:a6 7635496960 6:=b2 (U (G (I (H c2))) (a3 D1))
set_option maxHeartbeats 0 in
lemma jZ:a4 gy ye vv cq ew 0x228e28a5 9 [] Hy bd=true:=by decide +kernel
lemma tZ:V gy bd 9:=c4 (H (F l4)) (E (Z 3959 tX) (E (a5 (H (F (G b5))) Qo) (E (a5 (H (F (G b5))) Z9) (E (Z 3959 J1) (E (Z 3959 tY) a2))))) jZ
lemma uA:V gg bs 9:=U (F (I (H c2))) tZ
lemma kA:a4 ct dk dr ck 32 32 10 [cm,cj,cf] Hz bs=true:=by decide +kernel
lemma uB:Y ct bs 10 [cm,cj,cf]:=a7 (G (I l4)) (E uA a2) kA
lemma w8:V fu aj 4:=U (I (I (H c2))) H3
lemma Qp:V vu ap 4:=U (H (I (H c2))) E6
lemma kB:a4 s5 3229765632 38656548864 es ew 0x218e38e3 8 [] Ia az=true:=by decide +kernel
lemma Qq:V s5 az 8:=c4 (F (I l4)) (E (a5 (H (H (F b6))) x1) (E (a5 (H (H (F b6))) X4) (E (a5 (H (H (F b6))) w8) (E (a5 (G (G (I b6))) Qp) (E (a5 (G (G (I b6))) Z9) a2))))) kB
lemma Qr:V 11184810 bL 8:=U (G (H (H c2))) Qq
lemma kC:a4 ct dk dr ck 32 33 10 [cm,cd,cj,cf] Ib bL=true:=by decide +kernel
lemma uC:Y ct bL 10 [cm,cd,cj,cf]:=a7 (I (I l4)) (E Qr a2) kC
lemma O7:V px aN 7:=U (F (H (H c2))) K1
lemma uD:V fg bg 7:=U (I (H (H c2))) O7
lemma kD:a4 dl im gk co 32 33 9 [] Ic bg=true:=by decide +kernel
lemma uE:Y dl bg 9 []:=a7 (H (I l4)) (E uD a2) kD
lemma Aa:a6 jb 5:=b2 (U (H (H (H c2))) (a3 n2))
lemma o9:a6 gn 5:=b2 (U (G (G (G b9))) (a3 m4))
lemma Qs:V fr ao 6:=U (F (G (G b9))) o1
lemma uF:V gj au 6:=U (I (G (G b9))) o1
lemma Qt:V lj ao 4:=U (H (G (G b9))) M9
lemma kE:a4 dl im gk co ew 0x248a28e3 9 [cd] Id bv=true:=by decide +kernel
lemma uG:Y dl bv 9 [cd]:=a7 (G (H l4)) (E (Z 3999 Aa) (E (Z 3999 o9) (E (a5 (G (F (G b9))) Qs) (E (a5 (F (F (G b9))) uF) (E (a5 (G (F (G b9))) Qt) a2))))) kE
lemma O8:V py al 6:=U (I (F (G b9))) J9
lemma Qu:V fg ao 6:=U (H (F (G b9))) O8
lemma Ab:a6 gj 5:=b2 (U (G (I (G b9))) (a3 w3))
lemma uH:V jb ax 6:=U (F (I (G b9))) J9
lemma kF:a4 dl im gk co eu 0x8e28e2 9 [ci,cd] Ie bz=true:=by decide +kernel
lemma uI:Y dl bz 9 [ci,cd]:=a7 (F (H l4)) (E (a5 (I (I (G b9))) Qu) (E (Z 3039 Ab) (E (a5 (H (I (G b9))) uH) (E (Z 3039 o9) a2)))) kF
lemma kG:a4 gp 2147532806 12884910088 jg jh xy 7 [] If az=true:=by decide +kernel
lemma O9:V gp az 7:=c4 (I (H l4)) (E (a5 (H (H (F b6))) O4) (E (a5 (G (G (I b6))) Vn) (E (a5 (G (G (I b6))) H4) a2))) kG
lemma Qv:V ti bn 7:=U (G (H (G b9))) O9
lemma uJ:V fr cc 7:=U (F (H (G b9))) Qv
lemma kH:a4 dl im gk co 32 33 9 [ci,cd,cg] Ig cc=true:=by decide +kernel
lemma uK:Y dl cc 9 [ci,cd,cg]:=a7 (H (H l4)) (E uJ a2) kH
lemma uL:V iv ao 4:=U (I (H (G b9))) t0
lemma uM:V jl ao 4:=U (H (H (G b9))) E1
lemma kI:a4 dl im gk co da 0x229249238e2 9 [ci,cd,cg,ch] Ih ao=true:=by decide +kernel
lemma uN:Y dl ao 9 [ci,cd,cg,ch]:=a7 (G (G l5)) (E Qs (E (Z 4063 o9) (E (Z 4063 Aa) (E uL (E uM (E Qt (E Qu a2))))))) kI
lemma uO:Y dl ao 9 [ci,cd,cg]:=a9 ch (G (G (F b9))) uK (a8 (F (G (F b9))) uN)
lemma uQ:Y dl ao 9 [ci,cd]:=a9 cg (I (G (F b9))) uI (a8 (H (G (F b9))) uO)
lemma uR:Y dl ao 9 [cd]:=a9 ci (G (F (F b9))) uG (a8 (F (F (F b9))) uQ)
lemma uS:Y dl ao 9 []:=a9 cd (I (F (F b9))) uE (a8 (G (F (F b5))) uR)
lemma uT:V dl ao 9:=f5 uS
lemma Ac:V si ax 9:=U (H (F (F b9))) uT
lemma kJ:a4 ct dk dr ck 32 32 10 [cm,cd,cj,cf,ch] Ii bw=true:=by decide +kernel
lemma uU:Y ct bw 10 [cm,cd,cj,cf,ch]:=a7 (F (G l5)) (E (a5 (G (I (F b9))) Ac) a2) kJ
lemma t5:a6 jw 5:=b2 (U (F (I (F b9))) (a3 q3))
lemma uV:V ku ak 6:=U (I (I (F b9))) J8
set_option maxHeartbeats 0 in
lemma kK:a4 ct dk dr ck eu 0x8e3924 10 [cm,cd,cj,cf,cg,ch] Ij ak=true:=by decide +kernel
lemma uW:Y ct ak 10 [cm,cd,cj,cf,cg,ch]:=a7 (I (G l5)) (E (Z 4093 t5) (E (Z 4093 w4) (E Vw (E uV a2)))) kK
lemma uX:Y ct ak 10 [cm,cd,cj,cf,ch]:=a9 cg (H (H (G b5))) uU (a8 (H (I (F b9))) uW)
lemma uY:Y ct ak 10 [cm,cd,cj,cf]:=a9 ch (G (H (F b9))) uC (a8 (F (H (F b9))) uX)
lemma uZ:Y ct ak 10 [cm,cj,cf]:=a9 cd (H (G (F b5))) uB (a8 (I (H (F b9))) uY)
lemma vA:Y ct ak 10 [cm,cf]:=a9 cj (F (H (G b5))) tW (a8 (H (H (F b9))) uZ)
lemma vB:Y ct ak 10 [cm]:=a9 cf (F (G (F b5))) tV (a8 (G (G (I b9))) vA)
lemma Ad:V mb be 7:=U (F (G (I b9))) O9
lemma kL:a4 dj ej jf co 32 33 9 [] Ik be=true:=by decide +kernel
lemma vC:Y dj be 9 []:=a7 (H (G l5)) (E Ad a2) kL
lemma vD:V gp aj 6:=U (I (G (I b9))) q2
lemma vE:V 6442475904 aj 4:=U (H (G (I b9))) u4
lemma kM:a4 gc 49684 66824 jg 0 0 6 [] Il ay=true:=by decide +kernel
lemma Ae:V gc ay 6:=c4 (G (F l5)) a2 kM
lemma vF:V ru ay 6:=U (G (F (I b9))) Ae
lemma Fx:V kr an 4:=U (F (F (I b9))) M7
lemma kN:a4 ii ym xj es eu 0x8e18e1 8 [] Im ay=true:=by decide +kernel
lemma Qw:V ii ay 8:=c4 (F (F l5)) (E (a5 (I (F (I b9))) vD) (E (a5 (I (F (I b9))) vE) (E vF (E (a5 (H (F (I b9))) Fx) a2)))) kN
lemma D3:V fm ay 8:=U (G (I (I b9))) Qw
lemma kO:a4 dj ej jf co 32 32 9 [cg] In ay=true:=by decide +kernel
lemma vG:Y dj ay 9 [cg]:=a7 (I (F l5)) (E D3 a2) kO
lemma vH:Y dj ca 9 [cj,cg]:=g8 [cj,cg] (a5 (F (I (I b9))) D2)
lemma vI:V jw bi 6:=U (I (I (I b9))) Ae
lemma vJ:V eg bi 6:=U (H (I (I b9))) Ae
lemma kP:a4 ph 12763188 3211272 jt eu 0x8228a2 7 [] Io aj=true:=by decide +kernel
lemma Qx:V ph aj 7:=c4 (H (F l5)) (E t1 (E Pv (E Z1 (E Z5 a2)))) kP
lemma P0:V kt aj 7:=U (G (H (I b9))) Py
lemma kQ:a4 dj ej jf co eu 0x8618a2 9 [cj,cf,cg] Ip bi=true:=by decide +kernel
lemma vK:Y dj bi 9 [cj,cf,cg]:=a7 (G (I l5)) (E vI (E vJ (E (a5 (I (H (H b5))) Qx) (E (a5 (I (H (H b5))) P0) a2)))) kQ
lemma w9:a6 kb 7:=b2 (U (F (H (I b9))) (a3 I5))
lemma D4:a6 tw 7:=b2 (U (I (H (I b9))) (a3 w9))
lemma t6:a6 fm 7:=b2 (U (H (H (I b9))) (a3 D4))
lemma Af:a6 jv 5:=b2 (U (G (G (H b9))) (a3 y7))
lemma kR:a4 dj ej jf co da 0x23924921861 9 [cj,cf,cg,ch] Iq aj=true:=by decide +kernel
lemma vL:Y dj aj 9 [cj,cf,cg,ch]:=a7 (F (I l5)) (E Qx (E (Z 4091 t6) (E P0 (E Z1 (E t1 (E Z7 (E (Z 4091 Af) a2))))))) kR
lemma vM:Y dj aj 9 [cj,cf,cg]:=a9 ch (F (G (H b9))) vK (a8 (I (G (H b9))) vL)
lemma vN:Y dj aj 9 [cj,cg]:=a9 cf (H (G (H b9))) vH (a8 (G (F (H b9))) vM)
lemma vO:Y dj aj 9 [cg]:=a9 cj (F (F (H b9))) vG (a8 (I (F (H b9))) vN)
lemma vQ:Y dj aj 9 []:=a9 cg (H (F (H b9))) vC (a8 (F (I (F b5))) vO)
lemma Qy:V dj aj 9:=f5 vQ
lemma vR:a6 ft 5:=b2 (U (G (I (H b9))) (a3 N2))
lemma vS:a6 11814043659 3:=b2 (U (F (I (H b9))) (a3 Qh))
lemma kS:a4 tj yh 8592818313 dg jh 0x218a0 6 [] Ir X=true:=by decide +kernel
lemma Qz:a6 tj 6:=g9 (I (I l5)) (E vR (E vS (E C7 a2))) kS
lemma Ra:a6 we 6:=b2 (U (I (I (H b9))) (a3 Qz))
lemma Rb:a6 vl 6:=b2 (U (H (I (H b9))) (a3 Ra))
lemma Ag:a6 jx 6:=b2 (U (G (H (H b9))) (a3 Rb))
lemma P1:a6 xw 4:=b2 (U (F (H (H b9))) (a3 C7))
lemma P2:V xu ai 5:=U (I (H (H b9))) Po
lemma P3:V tz an 5:=U (H (H (H b9))) P2
lemma kT:a4 jk uq ub dg 2080 2081 6 [] Is an=true:=by decide +kernel
lemma vT:V jk an 6:=c4 (H (I l5)) (E (Z 3839 P1) (E P3 a2)) kT
lemma Rc:V mg aj 6:=U (G (G (G b7))) vT
lemma kU:a4 fl xr xx cq eu 0x8218e3 8 [] It aj=true:=by decide +kernel
lemma vU:V fl aj 8:=c4 (G (H l5)) (E O4 (E Y6 (E Rc (E P0 a2)))) kU
set_option maxHeartbeats 0 in
lemma kV:a4 ct dk dr ck dt 0x238638e3965823 10 [] Iu aj=true:=by decide +kernel
lemma Rd:V ct aj 10:=c4 (F (H l5)) (E I2 (E Qy (E Y6 (E O4 (E Qc (E (Z 4091 Ag) (E Cr (E vU (E Rc a2))))))))) kV
lemma vV:Y ct aj 10 [4032,cm]:=g8 [4032,cm] Rd
lemma kW:a4 ct dk dr ck 32 32 10 [] Iv bu=true:=by decide +kernel
lemma vW:Y ct bu 10 []:=a7 (I (H l5)) (E (a5 (F (G (G b7))) D2) a2) kW
lemma kX:a4 ct dk dr ck 32 32 10 [cf] Iw bj=true:=by decide +kernel
lemma vX:Y ct bj 10 [cf]:=a7 (H (H l5)) (E (a5 (I (G (G b7))) Ac) a2) kX
lemma vY:V pg ai 6:=U (H (G (G b7))) o1
lemma Ah:V jw ai 6:=U (G (F (G b7))) r9
lemma kY:a4 gg 12747314 2698376 cq eu 0x8628a3 9 [] Ix br=true:=by decide +kernel
lemma vZ:V gg br 9:=c4 (G (G l6)) (E (Z 2046 y6) (E (a5 (F (F (G b7))) vY) (E (a5 (F (F (G b7))) Ah) (E (a5 (I (F (G b7))) N9) a2)))) kY
lemma kZ:a4 ct dk dr ck 32 32 10 [cf,cg] Iy br=true:=by decide +kernel
lemma wB:Y ct br 10 [cf,cg]:=a7 (F (G l6)) (E vZ a2) kZ
lemma P4:V fm bh 8:=U (H (F (G b7))) D3
lemma lA:a4 ct dk dr ck 32 33 10 [cf,cg,ch] Iz bh=true:=by decide +kernel
lemma wC:Y ct bh 10 [cf,cg,ch]:=a7 (I (G l6)) (E P4 a2) lA
lemma lB:a4 ze 537034752 167780352 511 0 0 3 [] Ja aN=true:=by decide +kernel
lemma wD:V ze aN 3:=c4 (H (G l6)) a2 lB
lemma wE:V 45801799680 aq 4:=U (G (I (G b7))) A5
lemma wF:V 38168166400 aq 4:=U (F (I (G b7))) Cn
lemma Re:V oi aq 6:=U (I (I (G b7))) q2
lemma lC:a4 vr 3758264320 43134230528 es dp 0x8638e3923 8 [] Jb aN=true:=by decide +kernel
lemma wG:V vr aN 8:=c4 (G (F l6)) (E (a5 (G (F (I b6))) R7) (E wD (E (a5 (G (F (I b6))) wE) (E (a5 (G (F (I b6))) X0) (E (a5 (G (F (I b6))) wF) (E (a5 (G (F (I b6))) Re) a2)))))) lC
lemma wH:V 11184810 bf 8:=U (H (I (G b7))) wG
lemma lD:a4 ct dk dr ck 32 33 10 [cj,cf,cg,ch] Jc bf=true:=by decide +kernel
lemma wI:Y ct bf 10 [cj,cf,cg,ch]:=a7 (F (F l6)) (E wH a2) lD
lemma P5:V yj ai 6:=U (G (H (G b7))) r9
lemma Rf:V ru ai 6:=U (F (H (G b7))) P5
lemma lE:a4 ct dk dr ck ew 0x238e5924 10 [cd,cj,cf,cg,ch] Jd ai=true:=by decide +kernel
lemma wJ:Y ct ai 10 [cd,cj,cf,cg,ch]:=a7 (I (F l6)) (E (Z 4094 E7) (E P2 (E k6 (E Ah (E Rf a2))))) lE
lemma wK:Y ct ai 10 [cj,cf,cg,ch]:=a9 cd (I (H (G b7))) wI (a8 (H (H (G b7))) wJ)
lemma wL:Y ct ai 10 [cf,cg,ch]:=a9 cj (G (G (F b7))) wC (a8 (G (F (F c2))) wK)
lemma wM:Y ct ai 10 [cf,cg]:=a9 ch (F (G (F b7))) wB (a8 (I (G (F b7))) wL)
lemma wN:Y ct ai 10 [cf]:=a9 cg (H (G (F b7))) vX (a8 (G (F (F b7))) wM)
lemma wO:Y ct ai 10 []:=a9 cf (F (F (F b7))) vW (a8 (F (G (I c5))) wN)
lemma Ai:V ct ai 10:=f5 wO
lemma wP:Y ct ai 10 [4032,cs,cm]:=g8 [4032,cs,cm] Ai
abbrev hC:=f8 ct dk Je ap
abbrev hO:=n8 ct dk dr ck et
abbrev W4:=j2 ck et 0x248e19658e4924861 10 [63,4032,cs,cm] ct hC
abbrev H0:=W4.flatMap (fun s=>i6 ct ck et 9 (true,s))
abbrev G3:=r4 ct dk dr ck et 9
set_option maxHeartbeats 0 in
lemma bV:(H0.take 21).all (G3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bW:((H0.drop 21).take 12).all (G3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bX:((H0.drop 33).take 8).all (G3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bY:(H0.drop 41).all (G3)=true:=by decide +kernel
lemma dU:H0.all (G3)=true:=u6 bV (j3 bW (j3 bX bY))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lF:W4.all (hO 10)=true:=u7 ct dk dr ck et 7 W4 (by decide +kernel) dU
lemma wQ:Y ct ap 10 [63,4032,cs,cm]:=a7 (H (F l6)) (E (Z 3967 t4) (E (Z 3967 I6) (E (Z 3967 y6) (E (Z 3967 m4) (E (Z 3967 Y9) (E (Z 3967 Ag) (E H2 (E (Z 3967 Y1) (E Qk (E Z4 (E (Z 3967 H6) a2))))))))))) lF
lemma lG:a4 ct dk dr ck 32 32 10 [63,4032,cs,cm,cd] Jf ax=true:=by decide +kernel
lemma wR:Y ct ax 10 [63,4032,cs,cm,cd]:=a7 (G (I l6)) (E Ac a2) lG
lemma lH:a4 ct dk dr ck 32 33 10 [] Jg bL=true:=by decide +kernel
lemma wS:Y ct bL 10 []:=a7 (F (I l6)) (E Qr a2) lH
lemma wT:Y ct br 10 [4032]:=g8 [4032] (a5 (F (F (G b7))) Ai)
lemma lI:a4 ct dk dr ck 32 32 10 [63,4032] Jh bq=true:=by decide +kernel
lemma wU:Y ct bq 10 [63,4032]:=a7 (I (I l6)) (E (a5 (I (F (F b7))) Z3) a2) lI
lemma wV:Y ct bi 10 [63,4032,cm]:=g8 [63,4032,cm] (a5 (I (H (H b5))) Rd)
lemma wW:a6 3640 3:=b2 (U (H (F (F b7))) (a3 y4))
lemma Aj:a6 ku 5:=b2 (U (G (I (F b7))) (a3 A6))
lemma Ak:a6 kt 6:=b2 (U (F (I (F b7))) (a3 y5))
lemma lJ:a4 um yy 137428992 jt 32 32 6 [] Ji X=true:=by decide +kernel
lemma Rg:a6 um 6:=g9 (H (I l6)) (E Y8 a2) lJ
lemma Rh:a6 ph 6:=b2 (U (I (I (F b7))) (a3 Rg))
lemma lK:a4 dj ej jf co da 0x218629208a2 8 [] Jj X=true:=by decide +kernel
lemma J2:a6 dj 8:=g9 (G (H l6)) (E w4 (E t5 (E t6 (E wW (E Aj (E Ak (E Rh a2))))))) lK
lemma Al:V se aq 4:=U (H (I (F b7))) t1
lemma wX:V 11182122 aq 5:=U (G (H (F b7))) P3
lemma lL:a4 14377014 12730422 1646592 jt 0 0 5 [] Jk aq=true:=by decide +kernel
lemma wY:V 14377014 aq 5:=c4 (F (H l6)) a2 lL
lemma J3:V sx ai 4:=U (F (H (F b7))) y3
lemma Ri:V pa ai 4:=U (I (H (F b7))) u4
lemma Am:a6 mb 5:=b2 (U (H (H (F b7))) (a3 Y8))
lemma An:a6 ve 5:=b2 (U (G (G (I b7))) (a3 m4))
lemma lM:a4 ff pc pd cq dp 0x8a28a28e3 8 [] Jl ai=true:=by decide +kernel
lemma wZ:V ff ai 8:=c4 (I (H l6)) (E J3 (E Ri (E (Z 4094 Am) (E P2 (E (Z 4094 An) (E (Z 4094 m4) a2)))))) lM
lemma Rj:V fl aq 8:=U (F (G (I b7))) wZ
set_option maxHeartbeats 0 in
lemma lN:a4 ct dk dr ck dt 0x219229258e4921 10 [63,4032,cs,cm] Jm aq=true:=by decide +kernel
lemma xA:Y ct aq 10 [63,4032,cs,cm]:=a7 (H (H l6)) (E (Z 2047 J2) (E (Z 2047 y6) (E (Z 2047 H6) (E (Z 2047 Rh) (E Al (E wX (E N9 (E wY (E Rj a2))))))))) lN
lemma xB:Y ct aq 10 [63,4032,cm]:=a9 cs (I (G (I b7))) wV (a8 (H (G (I b7))) xA)
lemma xC:Y ct aq 10 [63,4032]:=a9 cm (G (F (I b7))) wU (a8 (F (F (I b7))) xB)
lemma xD:Y ct aq 10 [4032]:=a9 63 (I (F (I b7))) wT (a8 (H (F (I b7))) xC)
lemma xE:Y ct aq 10 []:=a9 4032 (G (I (I b7))) wS (a8 (F (I (I b7))) xD)
lemma Rk:V ct aq 10:=f5 xE
lemma xF:Y ct aq 10 [63,4032,cs,cm,cd,cg]:=g8 [63,4032,cs,cm,cd,cg] Rk
lemma P6:V nh an 4:=U (I (I (I b7))) k6
lemma Rl:V zg aw 4:=U (H (I (I b7))) M8
lemma lO:a4 jk uq ub dg 32 32 5 [] Jn X=true:=by decide +kernel
lemma Ao:a6 jk 5:=g9 (G (G l7)) (E P1 a2) lO
lemma Rm:a6 zh 4:=b2 (U (G (H (I b7))) (a3 C7))
lemma Rn:V rv an 7:=U (F (H (I b7))) N9
lemma lP:a4 ff pc pd cq ew 0x208a38a3 8 [] Jo bt=true:=by decide +kernel
lemma xG:Y ff bt 8 []:=a7 (F (G l7)) (E (a5 (I (H (I b7))) Rl) (E (Z 3823 Ao) (E (Z 3823 Rm) (E (Z 3823 An) (E (a5 (H (H (I b7))) Rn) a2))))) lP
lemma lQ:a4 ff pc pd cq eu 0x8a38a3 8 [cj] Jp aw=true:=by decide +kernel
lemma xH:Y ff aw 8 [cj]:=a7 (I (G l7)) (E Rl (E (Z 4079 Ao) (E (Z 4079 Rm) (E (Z 4079 An) a2)))) lQ
lemma xI:Y ff aw 8 []:=a9 cj (G (G (H b7))) xG (a8 (F (G (H b7))) xH)
lemma xJ:V ff aw 8:=f5 xI
lemma Ro:V fl an 8:=U (I (G (H b7))) xJ
set_option maxHeartbeats 0 in
lemma lR:a4 ct dk dr ck da 0x21924965861 10 [63,4032,cs,cm,cd,cg,ch] Jq an=true:=by decide +kernel
lemma xK:Y ct an 10 [63,4032,cs,cm,cd,cg,ch]:=a7 (H (G l7)) (E (Z 3839 J2) (E (Z 3839 I6) (E P6 (E I7 (E (Z 3839 Af) (E (Z 3839 y7) (E Ro a2))))))) lR
lemma lS:a4 ct dk dr ck 32 32 10 [63,4032,cs,cm,cd,cj,cg,ch] Jr ar=true:=by decide +kernel
lemma xL:Y ct ar 10 [63,4032,cs,cm,cd,cj,cg,ch]:=a7 (G (F l7)) (E D2 a2) lS
abbrev hE:=f8 ct dk Js X
abbrev hQ:=n8 ct dk dr ck di
abbrev W5:=j2 ck di 0x964925924924862 10 [63,4032,cs,cm,cd,cj,cf,cg,ch] ct hE
abbrev H1:=W5.flatMap (fun s=>i6 ct ck di 9 (true,s))
abbrev G4:=r4 ct dk dr ck di 9
set_option maxHeartbeats 0 in
lemma bZ:(H1.take 23).all (G4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cA:((H1.drop 23).take 8).all (G4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cB:((H1.drop 31).take 14).all (G4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cC:(H1.drop 45).all (G4)=true:=by decide +kernel
lemma dV:H1.all (G4)=true:=u6 bZ (j3 cA (j3 cB cC))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:W5.all (hQ 10)=true:=u7 ct dk dr ck di 7 W5 (by decide +kernel) dV
lemma xM:Y ct X 10 [63,4032,cs,cm,cd,cj,cf,cg,ch]:=a7 (F (F l7)) (E (a3 t6) (E (a3 t4) (E (a3 m4) (E (a3 Am) (E (a3 Af) (E (a3 Aj) (E (a3 P1) (E (a3 t5) (E (a3 H6) (E (a3 Y1) a2)))))))))) lT
lemma xN:Y ct X 10 [63,4032,cs,cm,cd,cj,cg,ch]:=a9 cf (G (G (I c5))) xL (a8 (H (G (H b7))) xM)
lemma xO:Y ct X 10 [63,4032,cs,cm,cd,cg,ch]:=a9 cj (I (H (F c5))) xK (a8 (G (F (H b7))) xN)
lemma xP:Y ct X 10 [63,4032,cs,cm,cd,cg]:=a9 ch (F (F (H b7))) xF (a8 (I (F (H b7))) xO)
lemma xQ:Y ct X 10 [63,4032,cs,cm,cd]:=a9 cg (H (F (H b7))) wR (a8 (G (I (H b7))) xP)
lemma xR:Y ct X 10 [63,4032,cs,cm]:=a9 cd (F (I (H b7))) wQ (a8 (I (I (H b7))) xQ)
lemma xS:Y ct X 10 [4032,cs,cm]:=a9 63 (H (I (H b7))) wP (a8 (G (H (H b7))) xR)
lemma xT:Y ct X 10 [4032,cm]:=a9 cs (F (H (H b7))) vV (a8 (I (H (H b7))) xS)
lemma xU:Y ct X 10 [cm]:=a9 4032 (H (H (H b7))) vB (a8 (G (G (G c0))) xT)
lemma xV:Y ct X 10 []:=a9 cm (F (G (G c0))) tS (a8 (I (G (G c0))) xU)
lemma Rp:a6 ct 10:=b2 (f5 xV)
lemma J4:a6 tg 10:=b2 (U (H (G (G c0))) (a3 Rp))
lemma lU:a4 df lz kf dd 32 33 9 [] Jt bj=true:=by decide +kernel
lemma xW:Y df bj 9 []:=a7 (I (F l7)) (E u3 a2) lU
lemma Ap:V dn ai 6:=U (G (F (G c0))) E3
lemma lV:a4 df lz kf dd eu ut 9 [cg] Ju bu=true:=by decide +kernel
lemma xX:Y df bu 9 [cg]:=a7 (H (F l7)) (E (a5 (F (F (G c0))) E4) (E (a5 (F (F (G c0))) Ap) (E (a5 (F (F (G c0))) A7) (E (a5 (F (G (G b7))) Z2) a2)))) lV
lemma xY:V dv bh 7:=U (I (F (G c0))) u3
lemma lW:a4 df lz kf dd 32 33 9 [cf,cg] Jv bh=true:=by decide +kernel
lemma xZ:Y df bh 9 [cf,cg]:=a7 (G (I l7)) (E xY a2) lW
lemma Rq:V 1311045 ai 4:=U (H (F (G c0))) p0
lemma Rr:V so ai 4:=U (G (I (G c0))) p0
lemma Rs:V lw ai 4:=U (F (I (G c0))) p0
lemma Rt:V ml ai 4:=U (I (I (G c0))) Cm
lemma Ru:V wz ai 4:=U (H (I (G c0))) E6
lemma Rv:V fj au 6:=U (G (H (G c0))) E4
lemma lX:a4 df lz kf dd di 0x8a48a49249238a2 9 [cj,cf,cg] Jw bo=true:=by decide +kernel
lemma yA:Y df bo 9 [cj,cf,cg]:=a7 (F (I l7)) (E (a5 (F (H (G c0))) E4) (E (a5 (F (H (G c0))) Ap) (E (Z 4030 E8) (E (a5 (F (H (G c0))) Rq) (E (a5 (F (H (G c0))) Rr) (E (a5 (F (H (G c0))) Rs) (E (a5 (F (H (G c0))) Rt) (E (a5 (F (H (G c0))) A7) (E (a5 (F (H (G c0))) Ru) (E (a5 (I (H (G c0))) Rv) a2)))))))))) lX
lemma lY:a4 df lz kf dd da 0x22924922922 9 [ci,cj,cf,cg] Jx ai=true:=by decide +kernel
lemma yB:Y df ai 9 [ci,cj,cf,cg]:=a7 (I (I l7)) (E E4 (E Rr (E Ap (E Rt (E Rs (E Rq (E A7 a2))))))) lY
lemma yC:Y df ai 9 [cj,cf,cg]:=a9 ci (H (H (G c0))) yA (a8 (G (G (F c0))) yB)
lemma yD:Y df ai 9 [cf,cg]:=a9 cj (G (G (F b7))) xZ (a8 (H (F (F b5))) yC)
lemma yE:Y df ai 9 [cg]:=a9 cf (F (F (F b7))) xX (a8 (G (I (F b5))) yD)
lemma yF:Y df ai 9 []:=a9 cg (H (G (F b7))) xW (a8 (F (I (F b5))) yE)
lemma y8:V df ai 9:=f5 yF
lemma P7:V df au 9:=U (F (G (F c0))) y8
lemma Rw:V 14114165 au 9:=U (I (G (F c0))) D2
lemma lZ:a4 cw em ed ce 2080 2145 11 [] Jy au=true:=by decide +kernel
lemma yG:Y cw au 11 []:=a7 (H (I l7)) (E P7 (E Rw a2)) lZ
lemma Rx:V mt aq 7:=U (H (G (F c0))) I3
lemma Ry:V vt aq 7:=U (G (F (F c0))) I3
lemma Aq:V s2 aq 9:=U (F (F (F c0))) y8
lemma mA:a4 lf yp vq ck da 0x228228a5965 10 [] Jz bi=true:=by decide +kernel
lemma yH:Y lf bi 10 []:=a7 (G (H l7)) (E (a5 (F (H (H b5))) Al) (E (a5 (F (H (H b5))) N1) (E (a5 (F (H (H b5))) X5) (E (a5 (F (H (H b5))) Rx) (E (a5 (F (H (H b5))) Ry) (E (a5 (F (H (H b5))) Aq) (E (a5 (I (H (H b5))) P0) a2))))))) mA
lemma mB:a4 lf yp vq ck dp 0x8228a5965 10 [cs] Ka aq=true:=by decide +kernel
lemma yI:Y lf aq 10 [cs]:=a7 (F (H l7)) (E Al (E N1 (E X5 (E Rx (E Ry (E Aq a2)))))) mB
lemma yJ:Y lf aq 10 []:=a9 cs (I (G (I b7))) yH (a8 (I (F (F c0))) yI)
lemma yK:V lf aq 10:=f5 yJ
lemma mC:a4 cw em ed ce 32 32 11 [ci] Kb aq=true:=by decide +kernel
lemma yL:Y cw aq 11 [ci]:=a7 (I (H l7)) (E yK a2) mC
lemma D5:a6 ir 6:=b2 (U (H (F (F c0))) (a3 Rb))
lemma Ar:a6 mm 6:=b2 (U (G (I (F c0))) (a3 D5))
lemma As:a6 mu 6:=b2 (U (F (I (F c0))) (a3 Ar))
lemma yM:V ku ar 6:=U (I (I (F c0))) D9
lemma Rz:V ir ar 7:=U (H (I (F c0))) w5
lemma yN:V mm ar 7:=U (G (H (F c0))) Y2
lemma mD:a4 dq ej gh cn da 0x228a28e3823 10 [] Kc ar=true:=by decide +kernel
lemma yO:V dq ar 10:=c4 (H (H l7)) (E Z2 (E D2 (E (Z 3583 As) (E yM (E Rz (E Y3 (E yN a2))))))) mD
lemma mE:a4 cw em ed ce 32 32 11 [ci,ch] Kd ar=true:=by decide +kernel
lemma yP:Y cw ar 11 [ci,ch]:=a7 (G (G l8)) (E yO a2) mE
lemma mF:a4 ea js iy cn 32 33 10 [] Ke aF=true:=by decide +kernel
lemma yQ:Y ea aF 10 []:=a7 (F (G l8)) (E w7 a2) mF
lemma mG:a4 ea js iy cn 32 33 10 [cm] Kf ay=true:=by decide +kernel
lemma yR:Y ea ay 10 [cm]:=a7 (I (G l8)) (E D3 a2) mG
lemma mH:a4 ea js iy cn 32 33 10 [cs,cm] Kg bh=true:=by decide +kernel
lemma yS:Y ea bh 10 [cs,cm]:=a7 (H (G l8)) (E P4 a2) mH
lemma Sa:V fz bR 8:=U (F (H (F c0))) w7
lemma mI:a4 ea js iy cn 32 33 10 [63,cs,cm] Kh bR=true:=by decide +kernel
lemma yT:Y ea bR 10 [63,cs,cm]:=a7 (G (F l8)) (E Sa a2) mI
lemma mJ:a4 ea js iy cn 32 33 10 [63,cs,cm,cp] Ki bl=true:=by decide +kernel
lemma yU:Y ea bl 10 [63,cs,cm,cp]:=a7 (F (F l8)) (E Qn a2) mJ
lemma y9:a6 lq 7:=b2 (U (I (H (F c0))) (a3 D4))
lemma z3:a6 fz 7:=b2 (U (H (H (F c0))) (a3 y9))
lemma t7:a6 jm 5:=b2 (U (G (G (I c0))) (a3 d8))
lemma mK:a4 ea js iy cn di 0x9228a59659248e2 10 [63,4032,cs,cm,cp] Kj an=true:=by decide +kernel
lemma yV:Y ea an 10 [63,4032,cs,cm,cp]:=a7 (I (F l8)) (E (Z 3839 z3) (E C9 (E (Z 3839 E8) (E (Z 3839 t7) (E Pt (E P6 (E N6 (E (Z 3839 t6) (E (Z 3839 D4) (E (Z 3839 y7) a2)))))))))) mK
lemma yW:Y ea an 10 [63,cs,cm,cp]:=a9 4032 (F (G (I c0))) yU (a8 (I (G (I c0))) yV)
lemma yX:Y ea an 10 [63,cs,cm]:=a9 cp (H (G (I c0))) yT (a8 (G (F (I c0))) yW)
lemma yY:Y ea an 10 [cs,cm]:=a9 63 (F (F (I c0))) yS (a8 (I (F (I c0))) yX)
lemma yZ:Y ea an 10 [cm]:=a9 cs (H (F (I c0))) yR (a8 (G (I (I c0))) yY)
lemma zA:Y ea an 10 []:=a9 cm (F (I (I c0))) yQ (a8 (I (G (G c0))) yZ)
lemma zB:V ea an 10:=f5 zA
lemma mL:a4 cw em ed ce 32 32 11 [ci,cf,ch] Kk an=true:=by decide +kernel
lemma zC:Y cw an 11 [ci,cf,ch]:=a7 (H (F l8)) (E zB a2) mL
lemma mM:a4 dq ej gh cn 32 32 10 [] Kl aj=true:=by decide +kernel
lemma zD:V dq aj 10:=c4 (G (I l8)) (E Qy a2) mM
lemma mN:a4 cw em ed ce 32 32 11 [ci,cj,cf,ch] Km aj=true:=by decide +kernel
lemma zE:Y cw aj 11 [ci,cj,cf,ch]:=a7 (F (I l8)) (E zD a2) mN
lemma zF:V kc ao 6:=U (I (I (I c0))) o1
lemma At:V nt ao 6:=U (H (I (I c0))) q2
lemma zG:V fx ao 6:=U (G (H (I c0))) E0
lemma zH:V li ao 6:=U (F (H (I c0))) E0
lemma mO:a4 lh 3833593894 38706872321 cq eu ut 9 [] Kn ao=true:=by decide +kernel
lemma Sb:V lh ao 9:=c4 (I (I l8)) (E zF (E At (E zG (E zH a2)))) mO
lemma P8:V fc al 9:=U (I (H (I c0))) Sb
lemma zI:V fq ai 9:=U (H (H (I c0))) P8
lemma mP:a4 cw em ed ce 32 33 11 [cs,ci,cj,cf,ch] Ko ai=true:=by decide +kernel
lemma zJ:Y cw ai 11 [cs,ci,cj,cf,ch]:=a7 (H (I l8)) (E zI a2) mP
lemma mQ:a4 cw em ed ce 32 33 11 [63,cs,ci,cj,cf,ch] Kp al=true:=by decide +kernel
lemma zK:Y cw al 11 [63,cs,ci,cj,cf,ch]:=a7 (G (H l8)) (E P8 a2) mQ
lemma zL:V iu ao 6:=U (G (G (H c0))) E0
lemma zM:V fj ao 6:=U (F (G (H c0))) I2
lemma t8:a6 fq 8:=b2 (U (I (G (H c0))) (a3 N7))
lemma Au:a6 fc 8:=b2 (U (H (G (H c0))) (a3 t8))
lemma zN:a6 oq 8:=b2 (U (G (F (H c0))) (a3 Z0))
lemma mR:a4 sv yy 64561938432 cq eu 0x8228a0 7 [] Kq X=true:=by decide +kernel
lemma Sc:a6 sv 7:=g9 (F (H l8)) (E Ra (E O2 (E Qi (E Rg a2)))) mR
lemma zO:a6 64440483900 7:=b2 (U (F (F (H c0))) (a3 Sc))
lemma zP:V 47256177452 aq 6:=U (I (F (H c0))) A7
lemma mS:a4 dq ej gh cn dp 0x8a2862920 9 [] Kr aq=true:=by decide +kernel
lemma zQ:Y dq aq 9 []:=a7 (I (H l8)) (E (Z 2047 J2) (E (Z 2047 O2) (E (Z 2047 D5) (E (Z 2047 zO) (E zP (E (Z 2047 Ar) a2)))))) mS
lemma zR:V mu ax 7:=U (H (F (H c0))) Z6
lemma mT:a4 dq ej gh cn 2080 2145 9 [ch] Ks ax=true:=by decide +kernel
lemma zS:Y dq ax 9 [ch]:=a7 (H (H l8)) (E zR (E (Z 3071 t6) a2)) mT
lemma mU:a4 dq ej gh cn 2080 2146 9 [cg,ch] Kt ar=true:=by decide +kernel
lemma zT:Y dq ar 9 [cg,ch]:=a7 (G (G l9)) (E Qd (E Y3 a2)) mU
lemma Av:a6 ug 7:=b2 (U (G (I (H c0))) (a3 w9))
lemma zU:a6 pe 6:=b2 (U (F (I (H c0))) (a3 D1))
lemma Aw:a6 ui 6:=b2 (U (I (I (H c0))) (a3 O0))
lemma mV:a4 xz 3288334406 4347134337 0x3fffffffffffff jh 0x21860 8 [] Ku ap=true:=by decide +kernel
lemma zV:V xz ap 8:=c4 (F (G l9)) (E (Z 3967 Av) (E (Z 3967 zU) (E (Z 3967 Aw) a2))) mV
lemma Ax:V tf an 8:=U (H (I (H c0))) zV
lemma zW:V 30072227612 an 8:=U (G (H (H c0))) Ax
lemma mW:a4 dq ej gh cn 32 32 9 [cf,cg,ch] Kv an=true:=by decide +kernel
lemma zX:Y dq an 9 [cf,cg,ch]:=a7 (I (G l9)) (E zW a2) mW
lemma zY:a6 47256174636 3:=b2 (U (F (H (H c0))) (a3 Qf))
set_option maxHeartbeats 0 in
lemma mX:a4 dq ej gh cn dw 0x9248e58a28a0 9 [cj,cf,cg,ch] Kw X=true:=by decide +kernel
lemma zZ:Y dq X 9 [cj,cf,cg,ch]:=a7 (H (G l9)) (E (a3 J2) (E (a3 As) (E (a3 Ar) (E (a3 D5) (E (a3 zY) (E (a3 Aj) (E (a3 H8) (E (a3 O2) a2)))))))) mX
lemma qa:Y dq X 9 [cf,cg,ch]:=a9 cj (I (H (F c5))) zX (a8 (G (F (F c2))) zZ)
lemma qb:Y dq X 9 [cg,ch]:=a9 cf (G (G (I c5))) zT (a8 (I (H (H c0))) qa)
lemma qc:Y dq X 9 [ch]:=a9 cg (H (F (H b7))) zS (a8 (H (H (H c0))) qb)
lemma qd:Y dq X 9 []:=a9 ch (F (F (H b7))) zQ (a8 (I (I (F c2))) qc)
lemma qe:a6 dq 9:=b2 (f5 qd)
lemma mY:a4 cw em ed ce dw 0x8659628a2924 11 [63,cs,cm,ci,cj,cf,ch] Kx ao=true:=by decide +kernel
lemma qf:Y cw ao 11 [63,cs,cm,ci,cj,cf,ch]:=a7 (G (F l9)) (E zL (E zM (E (Z 4063 t8) (E (Z 4063 Au) (E (Z 4063 zN) (E (Z 4063 d8) (E (Z 4063 t7) (E (Z 4063 qe) a2)))))))) mY
lemma Ay:V df ak 9:=U (G (G (G c3))) P7
lemma mZ:a4 cw em ed ce 32 33 11 [63,cs,cm,cp,ci,cj,cf,ch] Ky ak=true:=by decide +kernel
lemma qg:Y cw ak 11 [63,cs,cm,cp,ci,cj,cf,ch]:=a7 (F (F l9)) (E Ay a2) mZ
lemma D6:a6 vg 5:=b2 (U (F (G (G c3))) (a3 w3))
lemma Az:a6 zo 5:=b2 (U (I (G (G c3))) (a3 m4))
lemma z4:a6 iu 5:=b2 (U (H (G (G c3))) (a3 S5))
lemma Sd:a6 mt 6:=b2 (U (G (F (G c3))) (a3 y5))
lemma Se:V df ax 9:=U (F (F (G c3))) y8
lemma nA:a4 cw em ed ce kq xm 11 [63,4032,cs,cm,cp,ci,cj,cf,ch] Kz ax=true:=by decide +kernel
lemma qh:Y cw ax 11 [63,4032,cs,cm,cp,ci,cj,cf,ch]:=a7 (I (F l9)) (E (Z 3071 D4) (E (Z 3071 t6) (E (Z 3071 z3) (E (Z 3071 t8) (E (Z 3071 N7) (E (Z 3071 y5) (E (Z 3071 t5) (E (Z 3071 w6) (E (Z 3071 D6) (E (Z 3071 w4) (E (Z 3071 n2) (E (Z 3071 Az) (E (Z 3071 z4) (E (Z 3071 Ab) (E (Z 3071 Sd) (E (Z 3071 Au) (E (Z 3071 H8) (E Se a2)))))))))))))))))) nA
abbrev hH:=f8 cw em La X
abbrev hU:=n8 cw em ed ce de
abbrev W6:=j2 ce de xo 11 [63,4032,cs,cm,cp,ci,cj,cf,cg,ch] cw hH
abbrev W0:=W6.flatMap (fun s=>i6 cw ce de 10 (true,s))
abbrev V2:=r4 cw em ed ce de 10
set_option maxHeartbeats 0 in
lemma cD:(W0.take 16).all (V2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cE:(W0.drop 16).all (V2)=true:=by decide +kernel
lemma dW:W0.all (V2)=true:=u6 cD cE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nB:W6.all (hU 11)=true:=u7 cw em ed ce de 8 W6 (by decide +kernel) dW
lemma qi:Y cw X 11 [63,4032,cs,cm,cp,ci,cj,cf,cg,ch]:=a7 (H (F l9)) (E (a3 D4) (E (a3 t6) (E (a3 z3) (E (a3 t8) (E (a3 N7) (E (a3 y5) (E (a3 t5) (E (a3 w6) (E (a3 D6) (E (a3 w4) (E (a3 n2) (E (a3 Az) (E (a3 z4) (E (a3 Ab) (E (a3 Sd) (E (a3 Au) (E (a3 H8) a2))))))))))))))))) nB
lemma qj:Y cw X 11 [63,4032,cs,cm,cp,ci,cj,cf,ch]:=a9 cg (H (F (H b7))) qh (a8 (I (F (G c3))) qi)
lemma qk:Y cw X 11 [63,cs,cm,cp,ci,cj,cf,ch]:=a9 4032 (H (H (H b7))) qg (a8 (H (F (G c3))) qj)
lemma ql:Y cw X 11 [63,cs,cm,ci,cj,cf,ch]:=a9 cp (G (I (G c3))) qf (a8 (F (I (G c3))) qk)
lemma qm:Y cw X 11 [63,cs,ci,cj,cf,ch]:=a9 cm (F (G (G c0))) zK (a8 (I (I (G c3))) ql)
lemma qn:Y cw X 11 [cs,ci,cj,cf,ch]:=a9 63 (H (I (H b7))) zJ (a8 (H (I (G c3))) qm)
lemma qo:Y cw X 11 [ci,cj,cf,ch]:=a9 cs (F (H (H b7))) zE (a8 (G (H (G c3))) qn)
lemma qp:Y cw X 11 [ci,cf,ch]:=a9 cj (I (H (F c5))) zC (a8 (F (H (G c3))) qo)
lemma qq:Y cw X 11 [ci,ch]:=a9 cf (G (G (I c5))) yP (a8 (I (H (G c3))) qp)
lemma qr:Y cw X 11 [ci]:=a9 ch (F (F (H b7))) yL (a8 (H (H (G c3))) qq)
lemma qs:Y cw X 11 []:=a9 ci (G (G (F c3))) yG (a8 (F (G (F c3))) qr)
lemma Sf:a6 cw 11:=b2 (f5 qs)
lemma Ba:a6 su 11:=b2 (U (I (G (F c3))) (a3 Sf))
lemma qt:V kl ai 6:=U (H (G (F c3))) r9
lemma Sg:V ya ai 4:=U (G (F (F c3))) y3
lemma Sh:V gv ai 4:=U (F (F (F c3))) Pl
lemma Si:V ld ai 4:=U (I (F (F c3))) t0
lemma Sj:V wu ai 4:=U (H (F (F c3))) Y5
lemma qu:V yz ai 4:=U (G (I (F c3))) k6
lemma Sk:V fk ai 6:=U (F (I (F c3))) q2
lemma nC:a4 fh 3221245974 21474910209 dg dt 0x228638e38e38e1 8 [] Lb ai=true:=by decide +kernel
lemma z5:V fh ai 8:=c4 (G (I l9)) (E qt (E Sg (E Sh (E Si (E y3 (E Sj (E qu (E Sk (E H5 a2))))))))) nC
lemma Bb:V ko aj 8:=U (I (I (F c3))) z5
lemma Sl:V ns an 8:=U (H (I (F c3))) Bb
lemma Sm:V vx aq 8:=U (G (H (F c3))) Sl
lemma qv:V pv aq 9:=U (F (H (F c3))) y8
lemma qw:V 6124992 aj 6:=U (I (H (F c3))) Cr
lemma nD:a4 wr 3225440320 21476746624 dd dp 0x8628a38e3 8 [] Lc aj=true:=by decide +kernel
lemma qx:V wr aj 8:=c4 (F (I l9)) (E x2 (E w8 (E x1 (E (Z 4091 o9) (E (Z 4091 t7) (E qw a2)))))) nD
lemma qy:V 49404185518 aq 8:=U (H (H (F c3))) qx
lemma Sn:a6 vn 8:=b2 (U (G (G (I c3))) (a3 J2))
lemma qz:V 44034162688 aq 4:=U (F (G (I c3))) Cd
lemma Bc:a6 fx 5:=b2 (U (I (G (I c3))) (a3 A6))
lemma q10:a6 56922427445 8:=b2 (U (H (G (I c3))) (a3 Sn))
abbrev Fy:=f8 b4 ev Ld aq
abbrev hV:=n8 b4 ev fa cl uu
abbrev rD:List e6:=[⟨0,Nat.sub ur (d3 Fy),Fy⟩]
set_option maxHeartbeats 0 in
lemma nE:rD.all (hV 14)=true:=by decide +kernel
lemma q11:Y b4 aq 14 aq:=A8 (I (I l9)) (E (Z 2047 Pu) (E Y7 (E Px (E N9 (E (Z 2047 J4) (E Rk (E (Z 2047 Ba) (E Sm (E qv (E qy (E (Z 2047 Sn) (E X0 (E qz (E R7 (E (Z 2047 Bc) (E N1 (E (Z 2047 y6) (E Rj (E (Z 2047 q10) (E Pp a2)))))))))))))))))))) nE
lemma So:V ou ao 9:=U (G (F (I c3))) Sb
lemma z6:a6 jc 5:=b2 (U (F (F (I c3))) (a3 Am))
lemma q12:V gw ai 4:=U (I (F (I c3))) t0
lemma q13:V 20805 ai 4:=U (H (F (I c3))) t0
lemma q14:V 7516193223 ai 6:=U (G (I (I c3))) o1
lemma nF:a4 mj 3221246022 4294975873 dg dw 0x8618e38e38e3 8 [] Le ai=true:=by decide +kernel
lemma D7:V mj ai 8:=c4 (H (I l9)) (E Sg (E q12 (E Sh (E Si (E q13 (E y3 (E q14 (E P5 a2)))))))) nF
lemma nG:a4 jn sn 12884910473 co ew 0x208e2922 9 [] Lf ai=true:=by decide +kernel
lemma Bd:V jn ai 9:=c4 (G (H l9)) (E E4 (E J3 (E Rf (E (Z 4094 z6) (E D7 a2))))) nG
lemma Sp:V wp ao 9:=U (F (I (I c3))) Bd
lemma nH:a4 vw 3758231616 34410080384 es 32 32 8 [] Lg aN=true:=by decide +kernel
lemma q15:V vw aN 8:=c4 (F (H l9)) (E O7 a2) nH
lemma q16:V 6123543 bk 8:=U (I (I (I c3))) q15
lemma nI:a4 cu ec dy cq 32 32 9 [] Lh bk=true:=by decide +kernel
lemma q17:Y cu bk 9 []:=a7 (I (H l9)) (E q16 a2) nI
lemma Sq:V fz ay 8:=U (H (I (I c3))) D3
lemma nJ:a4 cu ec dy cq 32 32 9 [ci] Li ay=true:=by decide +kernel
lemma q18:Y cu ay 9 [ci]:=a7 (H (H l9)) (E Sq a2) nJ
lemma t9:a6 fk 5:=b2 (U (G (H (I c3))) (a3 N2))
lemma Be:V va aj 4:=U (F (H (I c3))) R4
lemma P9:V sc aj 4:=U (I (H (I c3))) y3
lemma Bf:V yz aj 4:=U (H (H (I c3))) k6
lemma Q0:V sj aj 6:=U (G (G (H c3))) P5
lemma nK:a4 cu ec dy cq iq zt 9 [ci,cj] Lj az=true:=by decide +kernel
lemma q19:Y cu az 9 [ci,cj]:=a7 (G (G j6)) (E (a5 (H (H (F b6))) I4) (E (Z 3963 t9) (E (a5 (H (H (F b6))) x1) (E (a5 (H (H (F b6))) x2) (E (a5 (H (H (F b6))) w8) (E (Z 3963 o9) (E (a5 (H (H (F b6))) Be) (E (a5 (H (H (F b6))) O3) (E (a5 (H (H (F b6))) P9) (E (a5 (H (H (F b6))) Bf) (E (a5 (H (H (F b6))) Q0) (E Cf (E (a5 (G (G (I b6))) H4) a2))))))))))))) nK
lemma J5:V oe ap 8:=U (F (G (H c3))) E5
lemma Bg:V gm ax 8:=U (I (G (H c3))) J5
lemma nL:a4 cu ec dy cq fe 0x8229249248e49248e2 9 [ci,cd,cj] Lk be=true:=by decide +kernel
lemma q1a:Y cu be 9 [ci,cd,cj]:=a7 (F (G j6)) (E (a5 (I (F (F b6))) I4) (E (Z 3067 t9) (E (a5 (I (F (F b6))) x1) (E (a5 (I (F (F b6))) x2) (E (a5 (I (F (F b6))) w8) (E (Z 3067 o9) (E (a5 (I (F (F b6))) Be) (E (a5 (I (F (F b6))) O3) (E (a5 (I (F (F b6))) P9) (E (a5 (I (F (F b6))) Bf) (E (a5 (I (F (F b6))) Q0) (E (a5 (H (G (H c3))) Bg) a2)))))))))))) nL
lemma Sr:V gv aj 4:=U (G (F (H c3))) I9
lemma nM:a4 cu ec dy cq dt 0x249249239248a2 9 [ci,cd,cj,cg] Ll aj=true:=by decide +kernel
lemma q1b:Y cu aj 9 [ci,cd,cj,cg]:=a7 (I (G j6)) (E I4 (E Q0 (E x2 (E w8 (E (Z 4091 o9) (E Sr (E O3 (E Bf (E P9 a2))))))))) nM
lemma q1c:Y cu aj 9 [ci,cd,cj]:=a9 cg (H (F (H b9))) q1a (a8 (F (F (H c3))) q1b)
lemma q1d:Y cu aj 9 [ci,cj]:=a9 cd (I (F (H c3))) q19 (a8 (H (F (H c3))) q1c)
lemma q1e:Y cu aj 9 [ci]:=a9 cj (F (F (H b9))) q18 (a8 (G (I (H c3))) q1d)
lemma q1f:Y cu aj 9 []:=a9 ci (F (I (H c3))) q17 (a8 (F (G (F c3))) q1e)
lemma Bh:V cu aj 9:=f5 q1f
lemma Q1:V cu ao 9:=U (I (I (H c3))) Bh
lemma Q2:a6 rk 7:=b2 (U (H (I (H c3))) (a3 w9))
lemma Ss:V yb ao 4:=U (G (H (H c3))) K0
lemma Su:V wv ao 4:=U (F (H (H c3))) E6
lemma Sv:V wx ao 4:=U (I (H (H c3))) O5
lemma Sw:V ww ao 4:=U (H (H (H c3))) R4
lemma Sx:V wy ao 4:=U (G (G (G c6))) R6
lemma Sy:V mw ao 6:=U (F (G (G c6))) J8
lemma Bi:V ia ao 8:=U (I (G (G c6))) D7
lemma Sz:V ns ao 8:=U (H (G (G c6))) Bi
lemma Ta:V mv ao 8:=U (G (F (G c6))) J5
lemma Tb:V ds ao 9:=U (F (F (G c6))) N8
lemma q1g:V fj bv 7:=U (I (F (G c6))) O7
lemma nN:a4 iz yf wt ck fs yr 11 [] Lm bv=true:=by decide +kernel
lemma q1h:Y iz bv 11 []:=a7 (H (G j6)) (E (a5 (G (F (G b9))) So) (E (a5 (G (F (G b9))) Sp) (E (a5 (G (F (G b9))) Q1) (E (Z 3999 y9) (E (Z 3999 Q2) (E (a5 (G (F (G b9))) Ss) (E (a5 (G (F (G b9))) Su) (E (a5 (G (F (G b9))) Sv) (E (a5 (G (F (G b9))) Sw) (E (a5 (G (F (G b9))) Sx) (E (a5 (G (F (G b9))) At) (E (a5 (G (F (G b9))) Sy) (E (a5 (G (F (G b9))) Sz) (E (a5 (G (F (G b9))) Ta) (E (a5 (G (F (G b9))) Tb) (E q1g a2)))))))))))))))) nN
set_option maxHeartbeats 0 in
lemma nO:a4 iz yf wt ck gr yx 11 [ci] Ln ao=true:=by decide +kernel
lemma q1i:Y iz ao 11 [ci]:=a7 (G (F j6)) (E So (E Sp (E Q1 (E (Z 4063 y9) (E (Z 4063 Q2) (E Ss (E Su (E Sv (E Sw (E Sx (E At (E Sy (E Sz (E Ta (E Tb a2))))))))))))))) nO
lemma q1j:Y iz ao 11 []:=a9 ci (G (F (F b9))) q1h (a8 (F (G (F c3))) q1i)
lemma Q3:V iz ao 11:=f5 q1j
lemma q1k:Y b4 bz 14 bz:=e0 d9 e1 (H (F (G c6))) (a5 (I (I (G b9))) Q3)
lemma Tc:V fb ap 8:=U (G (I (G c6))) J5
lemma q1l:Y fb bg 8 []:=g8 [] (a5 (H (F (H b5))) Tc)
lemma q1m:V ri cb 7:=U (F (I (G c6))) E2
lemma nP:a4 fb sp pl dg 32 32 8 [cd] Lo cb=true:=by decide +kernel
lemma q1n:Y fb cb 8 [cd]:=a7 (F (F j6)) (E q1m a2) nP
lemma q1o:V ri bz 7:=U (I (I (G c6))) E2
lemma nQ:a4 fb sp pl dg 32 32 8 [cd,cf] Lp bz=true:=by decide +kernel
lemma q1p:Y fb bz 8 [cd,cf]:=a7 (I (F j6)) (E q1o a2) nQ
lemma q1q:V 45801971712 ao 6:=U (H (I (G c6))) J8
lemma q1r:V fw ao 6:=U (G (H (G c6))) E0
lemma nR:a4 fb sp pl dg 2080 2145 8 [cd,cf,cg] Lq ao=true:=by decide +kernel
lemma q1s:Y fb ao 8 [cd,cf,cg]:=a7 (H (F j6)) (E q1q (E q1r a2)) nR
lemma q1t:Y fb ao 8 [cd,cf]:=a9 cg (I (G (F b9))) q1p (a8 (G (G (F b5))) q1s)
lemma q1u:Y fb ao 8 [cd]:=a9 cf (F (H (G c6))) q1n (a8 (I (G (F b5))) q1t)
lemma q1v:Y fb ao 8 []:=a9 cd (I (F (F b9))) q1l (a8 (G (F (F b5))) q1u)
lemma Td:V fb ao 8:=f5 q1v
lemma Te:V og ap 8:=U (I (H (G c6))) Td
lemma Tf:V fg ap 6:=U (H (H (G c6))) O6
lemma Bj:V te al 4:=U (G (G (F c6))) K0
lemma nS:a4 dh io gi dd da 0x228a59628e1 10 [] Lr bd=true:=by decide +kernel
lemma Tg:V dh bd 10:=c4 (G (I j6)) (E (a5 (H (F (G b5))) Te) (E (a5 (H (F (G b5))) Tf) (E (a5 (I (F (G b5))) w5) (E (a5 (I (F (G b5))) E1) (E (a5 (I (F (G b5))) Bj) (E Wa (E Wb a2))))))) nS
lemma nT:a4 du jq it cn 32 32 11 [] Ls bd=true:=by decide +kernel
lemma q1w:Y du bd 11 []:=a7 (F (I j6)) (E Tg a2) nT
lemma Th:V jb al 6:=U (F (G (F c6))) O8
lemma q1x:V gj bn 7:=U (I (G (F c6))) O9
lemma q1y:V 37590284480 bn 8:=U (H (G (F c6))) Qq
lemma nU:a4 dl im gk co eu 0x8628a3 10 [] Lt bn=true:=by decide +kernel
lemma Bk:V dl bn 10:=c4 (I (I j6)) (E (a5 (G (F (F c6))) Th) (E q1x (E Qv (E q1y a2)))) nU
lemma nV:a4 du jq it cn 32 32 11 [cd] Lu bn=true:=by decide +kernel
lemma q1z:Y du bn 11 [cd]:=a7 (H (I j6)) (E Bk a2) nV
lemma nW:a4 du jq it cn 32 32 11 [ci,cd] Lv bq=true:=by decide +kernel
lemma q1A:Y du bq 11 [ci,cd]:=a7 (G (H j6)) (E Pj a2) nW
lemma q1B:V 45108169344 bp 7:=U (F (F (F c6))) E2
lemma q1C:V eg bp 7:=U (I (F (F c6))) Ad
lemma q1D:V kh bp 7:=U (H (F (F c6))) E2
lemma nX:a4 dh io gi dd jh xy 10 [] Lw bp=true:=by decide +kernel
lemma Ti:V dh bp 10:=c4 (F (H j6)) (E q1B (E q1C (E q1D a2))) nX
lemma nY:a4 du jq it cn 32 32 11 [ci,cd,ch] Lx bp=true:=by decide +kernel
lemma q1E:Y du bp 11 [ci,cd,ch]:=a7 (I (H j6)) (E Ti a2) nY
lemma q1F:V jd ao 4:=U (G (I (F c6))) u4
lemma q1G:V fx bg 7:=U (F (I (F c6))) u3
lemma q1H:V fy bg 7:=U (I (I (F c6))) K1
lemma q1I:V 7633661952 ao 6:=U (H (I (F c6))) P5
lemma q1J:V oi ao 6:=U (G (H (F c6))) X2
lemma nZ:a4 gy ye vv cq dp 0x8e38a2965 10 [] Ly bg=true:=by decide +kernel
lemma Bl:V gy bg 10:=c4 (H (H j6)) (E (a5 (F (H (F c6))) q1F) (E (a5 (H (F (H b5))) Qp) (E q1G (E q1H (E (a5 (F (H (F c6))) q1I) (E (a5 (F (H (F c6))) q1J) a2)))))) nZ
lemma Tj:V fc bx 10:=U (I (H (F c6))) Bl
lemma oA:a4 du jq it cn 32 32 11 [ci,cd,cf,ch] Lz bx=true:=by decide +kernel
lemma q1K:Y du bx 11 [ci,cd,cf,ch]:=a7 (G (G j7)) (E Tj a2) oA
lemma q1L:V 8788032 al 4:=U (H (H (F c6))) t0
lemma z7:a6 lg 7:=b2 (U (G (G (I c6))) (a3 I5))
lemma z8:a6 fv 7:=b2 (U (F (G (I c6))) (a3 z7))
lemma q1M:V gj al 6:=U (I (G (I c6))) o1
lemma q1N:V 13581504 al 7:=U (H (G (I c6))) w5
lemma oB:a4 dl im gk co da 0x218a48a4862 9 [] Ma al=true:=by decide +kernel
lemma Q4:V dl al 9:=c4 (F (G j7)) (E O8 (E (Z 4087 z8) (E E1 (E q1M (E Bj (E Th (E q1N a2))))))) oB
lemma q1O:V 13045760 al 4:=U (G (F (I c6))) Y4
lemma Q5:V po al 8:=U (F (F (I c6))) Td
lemma q1P:V ti al 6:=U (I (F (I c6))) o1
lemma q1Q:V 25776193536 al 4:=U (H (F (I c6))) A5
lemma q1R:V 42960161280 al 4:=U (G (I (I c6))) E1
lemma q1S:V 4527168 al 4:=U (F (I (I c6))) E6
lemma q1T:V iv al 4:=U (I (I (I c6))) t0
lemma q1U:V ig al 6:=U (H (I (I c6))) E3
lemma q1V:V pu al 6:=U (G (H (I c6))) O8
lemma Q6:V ln al 8:=U (F (H (I c6))) Q5
lemma Q7:V gm al 8:=U (I (H (I c6))) Q6
lemma Tk:V wk al 8:=U (H (H (I c6))) Q7
set_option maxHeartbeats 0 in
lemma oC:a4 du jq it cn de xq 11 [ci,cd,cf,cg,ch] Mb al=true:=by decide +kernel
lemma q1W:Y du al 11 [ci,cd,cf,cg,ch]:=a7 (I (G j7)) (E Bj (E E1 (E q1L (E Q4 (E q1O (E Q5 (E q1P (E q1Q (E q1R (E q1S (E q1T (E o1 (E q1U (E q1V (E Q6 (E Tk (E P8 a2))))))))))))))))) oC
lemma q1X:Y du al 11 [ci,cd,cf,ch]:=a9 cg (F (F (F c2))) q1K (a8 (G (G (H c6))) q1W)
lemma q1Y:Y du al 11 [ci,cd,ch]:=a9 cf (H (F (F c2))) q1E (a8 (F (G (H c6))) q1X)
lemma q1Z:Y du al 11 [ci,cd]:=a9 ch (F (I (F c2))) q1A (a8 (I (G (H c6))) q1Y)
lemma q20:Y du al 11 [cd]:=a9 ci (H (G (H c6))) q1z (a8 (F (F (F b9))) q1Z)
lemma q21:Y du al 11 []:=a9 cd (G (F (I c2))) q1w (a8 (G (F (F b5))) q20)
lemma Bm:V du al 11:=f5 q21
lemma J6:V ol aw 11:=U (G (F (H c6))) Bm
lemma q22:Y b4 (B 3055) 14 (B 3055):=e0 d9 e1 (F (F (H c6))) (a5 (I (F (H c6))) J6)
lemma q23:Y b4 bx 14 bx:=e0 d9 e1 (H (F (H c6))) Tj
lemma Tl:V oq be 10:=U (G (I (H c6))) Bk
lemma q24:Y b4 be 14 be:=e0 d9 e1 (F (I (H c6))) Tl
lemma q25:Y b4 bw 14 bw:=e0 d9 e1 (I (I (H c6))) Cg
lemma q26:V uo ai 6:=U (H (I (H c6))) r9
lemma hB:V 1625 ax 4:=U (G (H (H c6))) O5
lemma oD:a4 wc 3221279318 30064846217 ck dw 0x9a59a69248e2 11 [] Mc bj=true:=by decide +kernel
lemma q27:V wc bj 11:=c4 (H (G j7)) (E (a5 (F (H (H c6))) z5) (E u3 (E (a5 (F (H (H c6))) r9) (E (a5 (F (H (H c6))) q26) (E (a5 (F (H (H c6))) p0) (E (a5 (F (H (H c6))) k6) (E (a5 (F (H (H c6))) H5) (E (a5 (I (G (G b7))) hB) a2)))))))) oD
lemma q28:Y b4 bj 14 bj:=e0 d9 e1 (I (H (H c6))) q27
lemma q29:V 33294251968 ax 11:=U (H (H (H c6))) M6
lemma q2a:Y b4 ax 14 ax:=e0 d9 e1 (G (G (G c8))) q29
lemma Bn:V sw ar 11:=U (F (G (G c8))) Bm
lemma q2b:Y b4 cb 14 cb:=e0 d9 e1 (I (G (G c8))) (a5 (H (G (G c8))) Bn)
lemma q2c:Y b4 (B 3567) 14 (B 3567):=e0 d9 e1 (G (F (G c8))) (a5 (F (F (G c8))) J6)
lemma q2d:Y b4 bp 14 bp:=e0 d9 e1 (I (F (G c8))) Ti
lemma q2e:V mh bc 7:=U (H (F (G c8))) O7
lemma q2f:V ku bc 7:=U (G (I (G c8))) u3
lemma oE:a4 xi 516 12888047880 4095 32 32 5 [] Md ak=true:=by decide +kernel
lemma q2g:V xi ak 5:=c4 (G (F j7)) (E Cj a2) oE
lemma q2h:V 12061568 ar 5:=U (F (I (G c8))) q2g
lemma q2i:V 166440 ar 4:=U (I (I (G c8))) k6
lemma q2j:V nh ar 4:=U (H (I (G c8))) k6
lemma q2k:V 2622090 ak 4:=U (G (H (G c8))) u4
lemma q2l:V 2860 ar 4:=U (F (H (G c8))) E6
lemma q2m:V ru ar 6:=U (I (H (G c8))) q2
lemma q2n:V 167813130 ai 4:=U (H (H (G c8))) A4
lemma oF:a4 zj 268435474 33555584 511 0 0 3 [] Me bf=true:=by decide +kernel
lemma q2o:V zj bf 3:=c4 (F (F j7)) a2 oF
lemma q2p:V 102236166 bf 3:=U (G (G (F c8))) q2o
lemma oG:a4 jk uq ub dg jh 0x238a2 7 [] Mf bf=true:=by decide +kernel
lemma q2q:V jk bf 7:=c4 (I (F j7)) (E (a5 (F (G (F c8))) J3) (E (a5 (F (G (F c8))) q2n) (E q2p a2))) oG
lemma q2r:V mg bc 7:=U (I (G (F c8))) q2q
lemma q2s:V pg ar 6:=U (H (G (F c8))) q2
set_option maxHeartbeats 0 in
lemma oH:a4 fl xr xx cq di 0x8e28e59659648a2 10 [] Mg bc=true:=by decide +kernel
lemma Tm:V fl bc 10:=c4 (H (F j7)) (E q2e (E q2f (E (a5 (G (G (H c2))) q2h) (E (a5 (G (G (H c2))) q2i) (E (a5 (G (G (H c2))) q2j) (E (a5 (G (F (F c8))) q2k) (E (a5 (G (G (H c2))) q2l) (E (a5 (G (G (H c2))) q2m) (E q2r (E (a5 (G (G (H c2))) q2s) a2)))))))))) oH
lemma Tn:V ff ca 10:=U (F (F (F c8))) Tm
lemma q2t:Y b4 ca 14 ca:=e0 d9 e1 (I (F (F c8))) Tn
lemma q2u:Y b4 bc 14 bc:=e0 d9 e1 (H (F (F c8))) Tm
lemma q2v:Y b4 bu 14 bu:=e0 d9 e1 (G (I (F c8))) (a5 (F (G (G b7))) Bn)
lemma q2w:Y b4 ar 14 ar:=e0 d9 e1 (F (I (F c8))) Bn
lemma q2x:Y b4 bR 14 bR:=e0 d9 e1 (I (I (F c8))) (a5 (H (I (F c8))) Q3)
lemma q2y:Y b4 bt 14 bt:=e0 d9 e1 (G (H (F c8))) (a5 (I (H (I b7))) J6)
lemma To:V vs ap 9:=U (F (H (F c8))) Bd
lemma oI:a4 cx el ee ce 2080 2209 11 [] Mh ap=true:=by decide +kernel
lemma q2z:Y cx ap 11 []:=a7 (G (I j7)) (E To (E Te a2)) oI
lemma q2A:V rj ar 6:=U (I (H (F c8))) R9
lemma oJ:a4 ll yg wi sf dp 0x8a08e4922 9 [] Mi bu=true:=by decide +kernel
lemma q2B:Y ll bu 9 []:=a7 (F (I j7)) (E (a5 (F (F (G c0))) E3) (E (a5 (F (F (G c0))) p0) (E (a5 (F (F (G c0))) J3) (E (Z 3582 z6) (E (a5 (F (F (G c0))) z5) (E (a5 (F (G (G b7))) q2A) a2)))))) oJ
lemma oK:a4 ll yg wi sf ew 0x208e4922 9 [cf] Mj ai=true:=by decide +kernel
lemma q2C:Y ll ai 9 [cf]:=a7 (I (I j7)) (E E3 (E p0 (E J3 (E (Z 4094 z6) (E z5 a2))))) oK
lemma q2D:Y ll ai 9 []:=a9 cf (F (F (F b7))) q2B (a8 (F (G (I c5))) q2C)
lemma q2E:V ll ai 9:=f5 q2D
lemma Tp:V vy au 9:=U (H (H (F c8))) q2E
lemma oL:a4 cx el ee ce 32 33 11 [cd] Mk au=true:=by decide +kernel
lemma q2F:Y cx au 11 [cd]:=a7 (H (I j7)) (E Tp a2) oL
lemma oM:a4 cx el ee ce 2080 2145 11 [ci,cd] Ml aq=true:=by decide +kernel
lemma q2G:Y cx aq 11 [ci,cd]:=a7 (G (H j7)) (E Y7 (E Aq a2)) oM
lemma Tq:V nd ar 8:=U (G (G (I c8))) Q7
lemma Tr:V ot ar 8:=U (F (G (I c8))) Tq
lemma q2H:V mr ar 8:=U (I (G (I c8))) Tr
lemma oN:a4 cx el ee ce 2080 2146 11 [ci,cd,ch] Mm ar=true:=by decide +kernel
lemma q2I:Y cx ar 11 [ci,cd,ch]:=a7 (F (H j7)) (E q2H (E Qm a2)) oN
lemma q2J:V fv az 8:=U (H (G (I c8))) w7
lemma oO:a4 ep ny mo co 32 32 9 [] Mn az=true:=by decide +kernel
lemma q2K:Y ep az 9 []:=a7 (I (H j7)) (E q2J a2) oO
lemma oP:a4 ep ny mo co 32 33 9 [cd] Mo bi=true:=by decide +kernel
lemma q2L:Y ep bi 9 [cd]:=a7 (H (H j7)) (E Pn a2) oP
lemma q2M:V ep au 9:=U (G (F (I c8))) Bd
lemma q2N:Y ep bk 9 [cd,ch]:=g8 [cd,ch] (a5 (F (F (I c8))) q2M)
lemma q2O:V fv be 8:=U (I (F (I c8))) w7
lemma oQ:a4 ep ny mo co 32 32 9 [ci,cd,ch] Mp be=true:=by decide +kernel
lemma q2P:Y ep be 9 [ci,cd,ch]:=a7 (G (G j8)) (E q2O a2) oQ
lemma q2Q:V 200753 aj 4:=U (H (F (I c8))) t1
lemma oR:a4 ep ny mo co da 0x238e4922921 9 [ci,cd,cg,ch] Mq aj=true:=by decide +kernel
lemma q2R:Y ep aj 9 [ci,cd,cg,ch]:=a7 (F (G j8)) (E (Z 4091 z8) (E Sr (E I4 (E q2Q (E Be (E (Z 4091 o9) (E (Z 4091 t9) a2))))))) oR
lemma q2S:Y ep aj 9 [ci,cd,ch]:=a9 cg (H (F (H b9))) q2P (a8 (G (I (I c8))) q2R)
lemma q2T:Y ep aj 9 [cd,ch]:=a9 ci (F (I (H c3))) q2N (a8 (F (I (I c8))) q2S)
lemma q2U:Y ep aj 9 [cd]:=a9 ch (F (G (H b9))) q2L (a8 (I (I (I c8))) q2T)
lemma q2V:Y ep aj 9 []:=a9 cd (I (F (H c3))) q2K (a8 (G (F (F b5))) q2U)
lemma Ts:V ep aj 9:=f5 q2V
lemma Bo:V jn an 9:=U (H (I (I c8))) Ts
lemma oS:a4 ni 20486 1843201 jg 0 0 5 [] Mr aF=true:=by decide +kernel
lemma q2W:V ni aF 5:=c4 (I (G j8)) a2 oS
lemma oT:a4 gu nz yc es 32 34 8 [] Ms aF=true:=by decide +kernel
lemma q2X:V gu aF 8:=c4 (H (G j8)) (E q2W a2) oT
lemma oU:a4 lv sn xh cn da 0x218e08638e3 10 [] Mt aF=true:=by decide +kernel
lemma q2Y:Y lv aF 10 []:=a7 (G (F j8)) (E (a5 (F (G (F c2))) C9) (E (Z 3831 D1) (E (Z 3831 Aw) (E (a5 (F (G (F c2))) Ax) (E (a5 (F (G (F c2))) Bo) (E (a5 (G (G (F c2))) Qg) (E q2X a2))))))) oU
lemma oV:a4 gf nz yd mi 0 0 5 [] Mu X=true:=by decide +kernel
lemma u0:a6 gf 5:=g9 (F (F j8)) a2 oV
lemma z9:a6 ni 4:=b2 (U (G (H (I c8))) (a3 P1))
lemma Bp:a6 uk 4:=b2 (U (F (H (I c8))) (a3 z9))
lemma oW:a4 gu nz yc es eu 0x861860 6 [] Mv X=true:=by decide +kernel
lemma x0:a6 gu 6:=g9 (I (F j8)) (E u0 (E I8 (E Bp (E z9 a2)))) oW
lemma oX:a4 lv sn xh cn dp 0x8218e38e3 10 [cm] Mw an=true:=by decide +kernel
lemma q2Z:Y lv an 10 [cm]:=a7 (H (F j8)) (E (Z 3839 x0) (E C9 (E (Z 3839 D1) (E (Z 3839 Aw) (E Ax (E Bo a2)))))) oX
lemma q30:Y lv an 10 []:=a9 cm (F (I (I c0))) q2Y (a8 (I (G (G c0))) q2Z)
lemma q31:V lv an 10:=f5 q30
lemma oY:a4 cx el ee ce 32 32 11 [ci,cd,cf,ch] Mx an=true:=by decide +kernel
lemma q32:Y cx an 11 [ci,cd,cf,ch]:=a7 (G (I j8)) (E q31 a2) oY
lemma oZ:a4 cx el ee ce 32 34 11 [ci,cd,cj,cf,ch] My al=true:=by decide +kernel
lemma q33:Y cx al 11 [ci,cd,cj,cf,ch]:=a7 (F (I j8)) (E Q5 a2) oZ
lemma pA:a4 cx el ee ce 32 34 11 [cm,ci,cd,cj,cf,ch] Mz aj=true:=by decide +kernel
lemma q34:Y cx aj 11 [cm,ci,cd,cj,cf,ch]:=a7 (I (I j8)) (E Bb a2) pA
lemma pB:a4 cx el ee ce 32 34 11 [cs,cm,ci,cd,cj,cf,ch] Na ak=true:=by decide +kernel
lemma q35:Y cx ak 11 [cs,cm,ci,cd,cj,cf,ch]:=a7 (H (I j8)) (E Ck a2) pB
lemma pC:a4 cx el ee ce 32 34 11 [4032,cs,cm,ci,cd,cj,cf,ch] Nb ao=true:=by decide +kernel
lemma q36:Y cx ao 11 [4032,cs,cm,ci,cd,cj,cf,ch]:=a7 (G (H j8)) (E Bi a2) pC
lemma pD:a4 cx el ee ce 32 34 11 [4032,cs,cm,cp,ci,cd,cj,cf,ch] Nc ai=true:=by decide +kernel
lemma q37:Y cx ai 11 [4032,cs,cm,cp,ci,cd,cj,cf,ch]:=a7 (F (H j8)) (E D7 a2) pD
lemma Bq:a6 td 7:=b2 (U (I (H (I c8))) (a3 D4))
lemma Tt:a6 xd 7:=b2 (U (H (H (I c8))) (a3 Bq))
lemma J7:a6 fy 5:=b2 (U (G (G (H c8))) (a3 s1))
lemma q38:a6 pu 5:=b2 (U (F (G (H c8))) (a3 n2))
lemma Br:a6 s6 6:=b2 (U (I (G (H c8))) (a3 Ak))
lemma A0:a6 ib 5:=b2 (U (H (G (H c8))) (a3 u0))
lemma Bs:a6 s8 6:=b2 (U (G (F (H c8))) (a3 Ak))
lemma q39:V zr ap 4:=U (F (F (H c8))) H2
lemma pE:a4 gz sl pw co iq zu 8 [] Nd ap=true:=by decide +kernel
lemma q3a:Y gz ap 8 []:=a7 (I (H j8)) (E (Z 3967 x0) (E (Z 3967 J1) (E (Z 3967 z4) (E (Z 3967 z9) (E (Z 3967 u0) (E (Z 3967 Br) (E (Z 3967 J7) (E (Z 3967 J0) (E (Z 3967 A0) (E (Z 3967 Bs) (E H4 (E Z9 (E q39 a2))))))))))))) pE
lemma q3b:V ia aq 8:=U (I (F (H c8))) Sm
lemma pF:a4 gz sl pw co et 0x1f8628a28628e28a1 8 [cd] Nf aq=true:=by decide +kernel
lemma q3c:Y gz aq 8 [cd]:=a7 (H (H j8)) (E (Z 2047 x0) (E (Z 2047 J1) (E (Z 2047 z4) (E (Z 2047 z9) (E (Z 2047 u0) (E (Z 2047 Br) (E (Z 2047 J7) (E (Z 2047 J0) (E (Z 2047 A0) (E (Z 2047 Bs) (E q3b a2))))))))))) pF
lemma pG:a4 gz sl pw co di 0x8628a28628e28a1 8 [cd,ch] Ng X=true:=by decide +kernel
lemma q3d:Y gz X 8 [cd,ch]:=a7 (G (G j9)) (E (a3 x0) (E (a3 J1) (E (a3 z4) (E (a3 z9) (E (a3 u0) (E (a3 Br) (E (a3 J7) (E (a3 J0) (E (a3 A0) (E (a3 Bs) a2)))))))))) pG
lemma q3e:Y gz X 8 [cd]:=a9 ch (F (F (H b7))) q3c (a8 (I (I (I c8))) q3d)
lemma q3f:Y gz X 8 []:=a9 cd (F (I (H b7))) q3a (a8 (G (F (F b5))) q3e)
lemma q3g:a6 gz 8:=b2 (f5 q3f)
abbrev hI:=f8 cx el Nh X
abbrev hW:=n8 cx el ee ce de
abbrev W7:=j2 ce de xn 11 [63,4032,cs,cm,cp,ci,cd,cj,cf,ch] cx hI
abbrev W1:=W7.flatMap (fun s=>i6 cx ce de 10 (true,s))
abbrev V3:=r4 cx el ee ce de 10
set_option maxHeartbeats 0 in
lemma cF:(W1.take 30).all (V3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cG:(W1.drop 30).all (V3)=true:=by decide +kernel
lemma dX:W1.all (V3)=true:=u6 cF cG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pH:W7.all (hW 11)=true:=u7 cx el ee ce de 8 W7 (by decide +kernel) dX
lemma q3h:Y cx X 11 [63,4032,cs,cm,cp,ci,cd,cj,cf,ch]:=a7 (F (G j9)) (E (a3 s1) (E (a3 z7) (E (a3 Tt) (E (a3 w9) (E (a3 D1) (E (a3 u0) (E (a3 Az) (E (a3 J7) (E (a3 z4) (E (a3 w3) (E (a3 J1) (E (a3 C6) (E (a3 I1) (E (a3 q38) (E (a3 q3g) (E (a3 Qj) (E (a3 I8) a2))))))))))))))))) pH
lemma q3i:Y cx X 11 [4032,cs,cm,cp,ci,cd,cj,cf,ch]:=a9 63 (H (I (H b7))) q37 (a8 (H (F (H c8))) q3h)
lemma q3j:Y cx X 11 [4032,cs,cm,ci,cd,cj,cf,ch]:=a9 cp (G (I (G c3))) q36 (a8 (G (I (H c8))) q3i)
lemma q3k:Y cx X 11 [cs,cm,ci,cd,cj,cf,ch]:=a9 4032 (H (H (H b7))) q35 (a8 (F (I (H c8))) q3j)
lemma q3l:Y cx X 11 [cm,ci,cd,cj,cf,ch]:=a9 cs (F (H (H b7))) q34 (a8 (I (I (H c8))) q3k)
lemma q3m:Y cx X 11 [ci,cd,cj,cf,ch]:=a9 cm (F (G (G c0))) q33 (a8 (H (I (H c8))) q3l)
lemma q3n:Y cx X 11 [ci,cd,cf,ch]:=a9 cj (I (H (F c5))) q32 (a8 (G (H (H c8))) q3m)
lemma q3o:Y cx X 11 [ci,cd,ch]:=a9 cf (G (G (I c5))) q2I (a8 (F (G (H c6))) q3n)
lemma q3p:Y cx X 11 [ci,cd]:=a9 ch (F (F (H b7))) q2G (a8 (I (G (H c6))) q3o)
lemma q3q:Y cx X 11 [cd]:=a9 ci (G (G (F c3))) q2F (a8 (F (F (F b9))) q3p)
lemma q3r:Y cx X 11 []:=a9 cd (F (I (H b7))) q2z (a8 (G (F (F b5))) q3q)
lemma Tu:a6 cx 11:=b2 (f5 q3r)
lemma q3s:V iw al 9:=U (F (H (H c8))) Wf
lemma pI:a4 en ly jy ck 32 33 10 [] Ni bR=true:=by decide +kernel
lemma q3t:Y en bR 10 []:=a7 (I (G j9)) (E Sa a2) pI
lemma q3u:V fz aF 8:=U (I (H (H c8))) w7
lemma pJ:a4 en ly jy ck 32 33 10 [cp] Nj aF=true:=by decide +kernel
lemma q3v:Y en aF 10 [cp]:=a7 (H (G j9)) (E q3u a2) pJ
lemma pK:a4 en ly jy ck 32 33 10 [cm,cp] Nk ay=true:=by decide +kernel
lemma q3w:Y en ay 10 [cm,cp]:=a7 (G (F j9)) (E Sq a2) pK
lemma q3x:V 31138631709 bh 8:=U (H (H (H c8))) X3
lemma pL:a4 en ly jy ck 32 33 10 [cs,cm,cp] Nl bh=true:=by decide +kernel
lemma q3y:Y en bh 10 [cs,cm,cp]:=a7 (F (F j9)) (E q3x a2) pL
set_option maxHeartbeats 0 in
lemma pM:a4 en ly jy ck da 0x248a4925963 10 [63,cs,cm,cp] Nm an=true:=by decide +kernel
lemma q3z:Y en an 10 [63,cs,cm,cp]:=a7 (I (F j9)) (E (Z 3839 As) (E N6 (E I7 (E (Z 3839 t7) (E (Z 3839 E8) (E (Z 3839 z3) (E (Z 3839 z4) a2))))))) pM
lemma q3A:Y en an 10 [cs,cm,cp]:=a9 63 (F (F (I c0))) q3y (a8 (G (G (G d1))) q3z)
lemma q3B:Y en an 10 [cm,cp]:=a9 cs (H (F (I c0))) q3w (a8 (F (G (G d1))) q3A)
lemma q3C:Y en an 10 [cp]:=a9 cm (F (I (I c0))) q3v (a8 (I (G (G d1))) q3B)
lemma q3D:Y en an 10 []:=a9 cp (H (G (I c0))) q3t (a8 (H (G (G d1))) q3C)
lemma Tv:V en an 10:=f5 q3D
lemma Bt:V tc ax 8:=U (G (F (G d1))) E5
lemma Bu:V mz an 8:=U (F (F (G d1))) Bt
lemma q3E:V ja bk 8:=U (I (F (G d1))) P4
lemma pN:a4 ds lk km co 32 32 9 [] Nn bk=true:=by decide +kernel
lemma q3F:Y ds bk 9 []:=a7 (H (F j9)) (E q3E a2) pN
lemma q3G:V ja ay 8:=U (H (F (G d1))) D3
lemma pO:a4 ds lk km co 32 32 9 [ci] No ay=true:=by decide +kernel
lemma q3H:Y ds ay 9 [ci]:=a7 (G (I j9)) (E q3G a2) pO
lemma Q8:V ty aj 4:=U (G (I (G d1))) M9
lemma Bv:V vf aj 7:=U (F (I (G d1))) Z6
lemma Q9:a6 ja 7:=b2 (U (I (I (G d1))) (a3 Av))
lemma Tw:V mv ap 8:=U (H (I (G d1))) Q6
lemma pP:a4 ds lk km co et o8 9 [ci,cj] Np az=true:=by decide +kernel
lemma q3I:Y ds az 9 [ci,cj]:=a7 (F (I j9)) (E (Z 3963 y9) (E (a5 (H (H (F b6))) Q8) (E (a5 (H (H (F b6))) I9) (E (a5 (H (H (F b6))) x1) (E (a5 (H (H (F b6))) x2) (E (a5 (H (H (F b6))) w8) (E (Z 3963 o9) (E (a5 (H (H (F b6))) Bv) (E (Z 3963 Q9) (E (Z 3963 t7) (E (a5 (G (G (I b6))) Tw) a2))))))))))) pP
lemma pQ:a4 ds lk km co et o8 9 [ci,cd,cj] Nq be=true:=by decide +kernel
lemma q3J:Y ds be 9 [ci,cd,cj]:=a7 (I (I j9)) (E (Z 3067 y9) (E (a5 (I (F (F b6))) Q8) (E (a5 (I (F (F b6))) I9) (E (a5 (I (F (F b6))) x1) (E (a5 (I (F (F b6))) x2) (E (a5 (I (F (F b6))) w8) (E (Z 3067 o9) (E (a5 (I (F (F b6))) Bv) (E (Z 3067 Q9) (E (Z 3067 t7) (E (a5 (H (G (H c3))) Bg) a2))))))))))) pQ
lemma pR:a4 ds lk km co di 0x8e1863924924921 9 [ci,cd,cj,cg] Nr aj=true:=by decide +kernel
lemma q3K:Y ds aj 9 [ci,cd,cj,cg]:=a7 (H (I j9)) (E (Z 4091 y9) (E Q8 (E I9 (E x1 (E x2 (E w8 (E (Z 4091 o9) (E Bv (E (Z 4091 Q9) (E (Z 4091 t7) a2)))))))))) pR
lemma q3L:Y ds aj 9 [ci,cd,cj]:=a9 cg (H (F (H b9))) q3J (a8 (F (F (H c3))) q3K)
lemma q3M:Y ds aj 9 [ci,cj]:=a9 cd (I (F (H c3))) q3I (a8 (H (F (H c3))) q3L)
lemma q3N:Y ds aj 9 [ci]:=a9 cj (F (F (H b9))) q3H (a8 (G (I (H c3))) q3M)
lemma q3O:Y ds aj 9 []:=a9 ci (F (I (H c3))) q3F (a8 (F (G (F c3))) q3N)
lemma R0:V ds aj 9:=f5 q3O
lemma q3P:V rl ap 9:=U (G (H (G d1))) R0
lemma q3Q:V kg ap 9:=U (F (H (G d1))) R0
lemma pS:a4 cy ek ef cr 2080 2145 11 [] Ns ap=true:=by decide +kernel
lemma q3R:Y cy ap 11 []:=a7 (G (H j9)) (E q3P (E q3Q a2)) pS
lemma q3S:V 31632656192 au 9:=U (I (H (G d1))) y8
lemma pT:a4 cy ek ef cr 2080 2145 11 [cd] Nt au=true:=by decide +kernel
lemma q3T:Y cy au 11 [cd]:=a7 (F (H j9)) (E P7 (E q3S a2)) pT
lemma pU:a4 cy ek ef cr 2080 2210 11 [ci,cd] Nu ar=true:=by decide +kernel
lemma q3U:Y cy ar 11 [ci,cd]:=a7 (I (H j9)) (E Tq (E Tr a2)) pU
lemma Tx:V pe an 7:=U (H (H (G d1))) w5
lemma q3V:V 119275975 an 6:=U (G (G (F d1))) A7
lemma Ty:V zk an 6:=U (F (G (F d1))) A7
lemma q3W:V rl an 9:=U (I (G (F d1))) N8
lemma q3X:V 15270937472 an 6:=U (H (G (F d1))) Ci
set_option maxHeartbeats 0 in
lemma pV:a4 xc 3288334918 13073383817 yu da 0x238238e18a3 10 [] Nv an=true:=by decide +kernel
lemma q3Y:V xc an 10:=c4 (H (H j9)) (E C9 (E Tx (E Bu (E q3V (E Ty (E q3W (E q3X a2))))))) pV
lemma pW:a4 cy ek ef cr 32 32 11 [ci,cd,cf] Nw an=true:=by decide +kernel
lemma q3Z:Y cy an 11 [ci,cd,cf]:=a7 (G (G k3)) (E q3Y a2) pW
lemma pX:a4 cy ek ef cr 2080 2209 11 [ci,cd,cj,cf] Nx ax=true:=by decide +kernel
lemma q40:Y cy ax 11 [ci,cd,cj,cf]:=a7 (F (G k3)) (E Se (E Bt a2)) pX
lemma q41:V mz aw 8:=U (G (F (F d1))) Q7
lemma pY:a4 cy ek ef cr 32 34 11 [ci,cd,cj,cf,cg] Ny aw=true:=by decide +kernel
lemma q42:Y cy aw 11 [ci,cd,cj,cf,cg]:=a7 (I (G k3)) (E q41 a2) pY
lemma pZ:a4 cy ek ef cr 32 34 11 [db,ci,cd,cj,cf,cg] Nz al=true:=by decide +kernel
lemma q43:Y cy al 11 [db,ci,cd,cj,cf,cg]:=a7 (H (G k3)) (E Q6 a2) pZ
lemma qA:a4 cy ek ef cr 32 33 11 [cm,db,ci,cd,cj,cf,cg] Oa ai=true:=by decide +kernel
lemma q44:Y cy ai 11 [cm,db,ci,cd,cj,cf,cg]:=a7 (G (F k3)) (E y8 a2) qA
lemma qB:a4 cy ek ef cr 32 33 11 [63,cm,db,ci,cd,cj,cf,cg] Ob ak=true:=by decide +kernel
lemma q45:Y cy ak 11 [63,cm,db,ci,cd,cj,cf,cg]:=a7 (F (F k3)) (E Ay a2) qB
lemma q46:V kg ao 9:=U (F (F (F d1))) R0
lemma qC:a4 cy ek ef cr 32 33 11 [63,4032,cm,db,ci,cd,cj,cf,cg] Oc ao=true:=by decide +kernel
lemma q47:Y cy ao 11 [63,4032,cm,db,ci,cd,cj,cf,cg]:=a7 (I (F k3)) (E q46 a2) qC
lemma A3:a6 lr 7:=b2 (U (I (F (F d1))) (a3 w9))
lemma q48:a6 28998107163 6:=b2 (U (H (F (F d1))) (a3 Qz))
lemma q49:a6 la 5:=b2 (U (G (I (F d1))) (a3 m4))
lemma q4a:a6 nt 5:=b2 (U (F (I (F d1))) (a3 J0))
lemma Tz:a6 mw 5:=b2 (U (I (I (F d1))) (a3 Bc))
lemma q4b:a6 ox 5:=b2 (U (H (I (F d1))) (a3 A6))
lemma q4c:a6 22906404864 5:=b2 (U (G (H (F d1))) (a3 S5))
lemma q4d:a6 357827904 5:=b2 (U (F (H (F d1))) (a3 S4))
lemma Ua:a6 kw 5:=b2 (U (I (H (F d1))) (a3 S4))
lemma q4e:a6 26850100800 5:=b2 (U (H (H (F d1))) (a3 n2))
lemma q4f:a6 15267266574 4:=b2 (U (G (G (I d1))) (a3 Ps))
lemma Bw:a6 vd 8:=b2 (U (F (G (I d1))) (a3 t4))
lemma q4g:a6 ou 8:=b2 (U (I (G (I d1))) (a3 Bw))
lemma q4h:a6 27924103194 4:=b2 (U (H (G (I d1))) (a3 C7))
abbrev hJ:=f8 cy ek Od X
abbrev hX:=n8 cy ek ef cr ez
abbrev W8:=j2 cr ez uf 11 [63,4032,cm,db,cp,ci,cd,cj,cf,cg] cy hJ
abbrev W2:=W8.flatMap (fun s=>i6 cy cr ez 10 (true,s))
abbrev V4:=r4 cy ek ef cr ez 10
set_option maxHeartbeats 0 in
lemma cH:(W2.take 19).all (V4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cI:(W2.drop 19).all (V4)=true:=by decide +kernel
lemma dY:W2.all (V4)=true:=u6 cH cI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qD:W8.all (hX 11)=true:=u7 cy ek ef cr ez 8 W8 (by decide +kernel) dY
lemma q4i:Y cy X 11 [63,4032,cm,db,cp,ci,cd,cj,cf,cg]:=a7 (H (F k3)) (E (a3 Aa) (E (a3 Av) (E (a3 A3) (E (a3 Tt) (E (a3 Bq) (E (a3 q48) (E (a3 n2) (E (a3 q49) (E (a3 Qb) (E (a3 q4a) (E (a3 Tz) (E (a3 q4b) (E (a3 q4c) (E (a3 q4d) (E (a3 S4) (E (a3 Ua) (E (a3 E7) (E (a3 q4e) (E (a3 y7) (E (a3 q4f) (E (a3 q4g) (E (a3 q4h) a2)))))))))))))))))))))) qD
lemma q4j:Y cy X 11 [63,4032,cm,db,ci,cd,cj,cf,cg]:=a9 cp (G (I (G c3))) q47 (a8 (G (F (I d1))) q4i)
lemma q4k:Y cy X 11 [63,cm,db,ci,cd,cj,cf,cg]:=a9 4032 (H (H (H b7))) q45 (a8 (F (F (I d1))) q4j)
lemma q4l:Y cy X 11 [cm,db,ci,cd,cj,cf,cg]:=a9 63 (H (I (H b7))) q44 (a8 (I (F (I d1))) q4k)
lemma q4m:Y cy X 11 [db,ci,cd,cj,cf,cg]:=a9 cm (F (G (G c0))) q43 (a8 (H (F (I d1))) q4l)
lemma q4n:Y cy X 11 [ci,cd,cj,cf,cg]:=a9 db (G (I (I d1))) q42 (a8 (F (I (I d1))) q4m)
lemma q4o:Y cy X 11 [ci,cd,cj,cf]:=a9 cg (H (F (H b7))) q40 (a8 (I (I (I d1))) q4n)
lemma q4p:Y cy X 11 [ci,cd,cf]:=a9 cj (I (H (F c5))) q3Z (a8 (H (I (I d1))) q4o)
lemma q4q:Y cy X 11 [ci,cd]:=a9 cf (G (G (I c5))) q3U (a8 (G (H (I d1))) q4p)
lemma q4r:Y cy X 11 [cd]:=a9 ci (G (G (F c3))) q3T (a8 (F (F (F b9))) q4q)
lemma q4s:Y cy X 11 []:=a9 cd (F (I (H b7))) q3R (a8 (G (F (F b5))) q4r)
lemma Ub:a6 cy 11:=b2 (f5 q4s)
abbrev Fz:=f8 b4 ev Oe aF
abbrev hY:=n8 b4 ev fa cl da
abbrev rE:List e6:=[⟨0,Nat.sub 0x229658e3922 (d3 Fz),Fz⟩]
lemma qE:rE.all (hY 14)=true:=by decide +kernel
lemma q4t:Y b4 aF 14 aF:=A8 (G (I k3)) (E (Z 3831 Tu) (E (a5 (G (G (F c2))) q3s) (E (a5 (F (G (F c2))) Tv) (E (Z 3831 J4) (E (a5 (G (G (F c2))) Q5) (E (a5 (F (G (F c2))) Bu) (E (Z 3831 Ub) a2))))))) qE
lemma Uc:V fh bf 9:=U (F (H (I d1))) Pq
lemma Bx:V ko bk 9:=U (I (H (I d1))) Uc
lemma qF:a4 nc 3221278726 12888842249 co 32 32 10 [] Of bk=true:=by decide +kernel
lemma q4u:V nc bk 10:=c4 (F (I k3)) (E Bx a2) qF
lemma Ud:V nc ay 10:=U (H (H (I d1))) q4u
lemma q4v:Y b4 ay 14 ay:=e0 d9 e1 (G (G (H d1))) Ud
lemma q4w:Y b4 bl 14 bl:=e0 d9 e1 (F (G (H d1))) (a5 (H (G (G b5))) Pi)
lemma q4x:V fd bh 10:=U (I (G (H d1))) N0
lemma q4y:Y b4 bh 14 bh:=e0 d9 e1 (H (G (H d1))) q4x
lemma q4z:a6 6389784 3:=b2 (U (G (F (H d1))) (a3 y4))
lemma qG:a4 ie 2151710738 25772498952 dg jh 0x228a3 7 [] Og ai=true:=by decide +kernel
lemma Ue:V ie ai 7:=c4 (I (I k3)) (E (Z 4094 q4z) (E Ri (E p0 a2))) qG
lemma Uf:V wd an 7:=U (F (F (H d1))) Ue
lemma q4A:V 10385895 an 8:=U (I (F (H d1))) Ro
lemma q4B:V rx bt 8:=U (H (F (H d1))) D3
lemma qH:a4 ex kv kx cn 32 33 10 [] Oh bt=true:=by decide +kernel
lemma q4C:Y ex bt 10 []:=a7 (H (I k3)) (E q4B a2) qH
lemma qI:a4 ex kv kx cn 32 33 10 [db] Oi aF=true:=by decide +kernel
lemma q4D:Y ex aF 10 [db]:=a7 (G (H k3)) (E w7 a2) qI
lemma qJ:a4 ex kv kx cn 32 32 10 [] Oj aj=true:=by decide +kernel
lemma q4E:V ex aj 10:=c4 (F (H k3)) (E Z8 a2) qJ
lemma q4F:Y ex ay 10 [cm,db]:=g8 [cm,db] (a5 (I (F (I b9))) q4E)
lemma qK:a4 ex kv kx cn 32 32 10 [] Ok ak=true:=by decide +kernel
lemma q4G:V ex ak 10:=c4 (I (H k3)) (E S0 a2) qK
lemma q4H:Y ex bl 10 [cs,cm,db]:=g8 [cs,cm,db] (a5 (H (G (G b5))) q4G)
lemma qL:a4 ex kv kx cn 32 33 10 [4032,cs,cm,db] Ol bh=true:=by decide +kernel
lemma q4I:Y ex bh 10 [4032,cs,cm,db]:=a7 (H (H k3)) (E P4 a2) qL
lemma Ug:a6 rx 7:=b2 (U (G (I (H d1))) (a3 t6))
lemma q4J:V 201376512 an 4:=U (F (I (H d1))) Y5
set_option maxHeartbeats 0 in
lemma qM:a4 ex kv kx cn dw 0x8a3925965862 10 [63,4032,cs,cm,db] Om an=true:=by decide +kernel
lemma q4K:Y ex an 10 [63,4032,cs,cm,db]:=a7 (G (G k4)) (E (Z 3839 Ug) (E (Z 3839 I6) (E P6 (E q4J (E I7 (E P3 (E Ty (E Rn a2)))))))) qM
lemma q4L:Y ex an 10 [4032,cs,cm,db]:=a9 63 (F (F (I c0))) q4I (a8 (I (I (H d1))) q4K)
lemma q4M:Y ex an 10 [cs,cm,db]:=a9 4032 (F (G (I c0))) q4H (a8 (H (I (H d1))) q4L)
lemma q4N:Y ex an 10 [cm,db]:=a9 cs (H (F (I c0))) q4F (a8 (G (H (H d1))) q4M)
lemma q4O:Y ex an 10 [db]:=a9 cm (F (I (I c0))) q4D (a8 (F (H (H d1))) q4N)
lemma q4P:Y ex an 10 []:=a9 db (I (H (H d1))) q4C (a8 (H (H (H d1))) q4O)
lemma q4Q:V ex an 10:=f5 q4P
abbrev Ga:=f8 b4 ev On an
abbrev hZ:=n8 b4 ev fa cl fs
abbrev W9:List e6:=[⟨0,Nat.sub yq (d3 Ga),Ga⟩]
abbrev M4:=W9.flatMap (fun s=>i6 b4 cl fs 13 (true,s))
abbrev M1:=r4 b4 ev fa cl fs 13
set_option maxHeartbeats 0 in
lemma cJ:(M4.take 9).all (M1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cK:((M4.drop 9).take 1).all (M1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cL:(M4.drop 10).all (M1)=true:=by decide +kernel
lemma dZ:M4.all (M1)=true:=u6 cJ (j3 cK cL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qN:W9.all (hZ 14)=true:=u7 b4 ev fa cl fs 11 W9 (by decide +kernel) dZ
lemma q4R:Y b4 an 14 an:=A8 (F (G k4)) (E C9 (E Bu (E Tx (E (Z 3839 J4) (E (Z 3839 I5) (E Bo (E (Z 3839 Ba) (E Uf (E Sl (E q4A (E q4Q (E Tv (E P6 (E (Z 3839 Ua) (E (Z 3839 Tz) (E P3 a2)))))))))))))))) qN
lemma q4S:Y b4 bg 14 bg:=e0 d9 e1 (G (G (G d2))) Bl
lemma q4T:V 40812150784 ap 4:=U (F (G (G d2))) u4
lemma q4U:V 41439723520 ap 4:=U (I (G (G d2))) R6
lemma Uh:V vk ap 8:=U (H (G (G d2))) J5
lemma q4V:V 50176122880 ap 9:=U (G (F (G d2))) S0
set_option maxHeartbeats 0 in
lemma qO:a4 ss 3032662016 64596025344 cn di 0x8628a69269268a2 11 [] Oo ap=true:=by decide +kernel
lemma Ui:V ss ap 11:=c4 (I (G k4)) (E J5 (E Tw (E Ce (E O6 (E q4T (E Qo (E q4U (E Tc (E Uh (E q4V a2)))))))))) qO
lemma q4W:Y b4 (B 3951) 14 (B 3951):=e0 d9 e1 (F (F (G d2))) (a5 (I (F (G d2))) Ui)
lemma q4X:Y b4 bd 14 bd:=e0 d9 e1 (H (F (G d2))) Wc
lemma Uj:V oo az 10:=U (G (I (G d2))) Tg
lemma q4Y:Y b4 az 14 az:=e0 d9 e1 (F (I (G d2))) Uj
lemma q4Z:Y b4 bs 14 bs:=e0 d9 e1 (I (I (G d2))) Cp
lemma q50:Y b4 bf 14 bf:=e0 d9 e1 (H (I (G d2))) Uc
lemma q51:Y b4 ap 14 ap:=e0 d9 e1 (G (H (G d2))) Ui
lemma q52:Y b4 bv 14 bv:=e0 d9 e1 (F (H (G d2))) (a5 (G (F (G b9))) Q3)
lemma q53:Y b4 (B 4015) 14 (B 4015):=e0 d9 e1 (I (H (G d2))) (a5 (H (H (G d2))) J6)
lemma q54:Y b4 bn 14 bn:=e0 d9 e1 (G (G (F d2))) Bk
lemma q55:Y b4 bk 14 bk:=e0 d9 e1 (F (G (F d2))) Bx
lemma q56:V nj (B 4029) 10:=U (I (G (F d2))) Bl
lemma q57:Y b4 (B 4029) 14 (B 4029):=e0 d9 e1 (H (G (F d2))) q56
lemma q58:V 24702092759 au 9:=U (G (F (F d2))) Q4
lemma q59:V uo bo 7:=U (F (F (F d2))) Ad
lemma qP:a4 wq 3225440342 21476746625 cn dp 0x8e68e18a2 11 [] Op bo=true:=by decide +kernel
lemma q5a:V wq bo 11:=c4 (H (G k4)) (E (a5 (F (H (G c0))) z5) (E (a5 (F (H (G c0))) D7) (E (a5 (I (H (G c0))) q58) (E (Z 4030 A3) (E (a5 (F (H (G c0))) Ru) (E q59 a2)))))) qP
lemma q5b:Y b4 bo 14 bo:=e0 d9 e1 (I (F (F d2))) q5a
lemma Uk:V fh au 8:=U (H (F (F d2))) D7
lemma q5c:V 52613550129 au 6:=U (G (I (F d2))) o1
lemma q5d:V pv au 9:=U (F (I (F d2))) Ay
lemma q5e:V my bf 8:=U (I (I (F d2))) Qw
lemma qQ:a4 dm lm kk co 32 32 9 [] Oq bf=true:=by decide +kernel
lemma q5f:Y dm bf 9 []:=a7 (G (F k4)) (E q5e a2) qQ
lemma qR:a4 dm lm kk co 32 32 9 [] Os al=true:=by decide +kernel
lemma q5g:V dm al 9:=c4 (F (F k4)) (E Tk a2) qR
lemma q5h:V dm ar 9:=U (H (I (F d2))) q5g
lemma q5i:Y dm bu 9 [cd]:=g8 [cd] (a5 (F (G (G b7))) q5h)
lemma Ul:V dm ax 9:=U (G (H (F d2))) N8
lemma q5j:Y dm bj 9 [cd,cf]:=g8 [cd,cf] (a5 (I (G (G b7))) Ul)
lemma q5k:V fk bo 7:=U (F (H (F d2))) O9
lemma qS:a4 dm lm kk co 32 33 9 [cd,cf,cg] Ot bo=true:=by decide +kernel
lemma q5l:Y dm bo 9 [cd,cf,cg]:=a7 (I (F k4)) (E q5k a2) qS
lemma By:a6 me 5:=b2 (U (I (H (F d2))) (a3 m4))
lemma q5m:V va ai 4:=U (H (H (F d2))) A5
lemma qT:a4 dm lm kk co da 0x248a3924862 9 [ci,cd,cf,cg] Ou ai=true:=by decide +kernel
lemma q5n:Y dm ai 9 [ci,cd,cf,cg]:=a7 (H (F k4)) (E Sk (E Ue (E Sj (E p0 (E (Z 4094 By) (E E3 (E q5m a2))))))) qT
lemma q5o:Y dm ai 9 [cd,cf,cg]:=a9 ci (H (H (G c0))) q5l (a8 (G (G (I d2))) q5n)
lemma q5p:Y dm ai 9 [cd,cf]:=a9 cg (H (G (F b7))) q5j (a8 (G (G (F b5))) q5o)
lemma q5q:Y dm ai 9 [cd]:=a9 cf (F (F (F b7))) q5i (a8 (I (G (F b5))) q5p)
lemma q5r:Y dm ai 9 []:=a9 cd (I (H (G b7))) q5f (a8 (G (F (F b5))) q5q)
lemma Um:V dm ai 9:=f5 q5r
lemma q5s:V 46892321515 au 9:=U (F (G (I d2))) Um
abbrev Gb:=f8 b4 ev Ov au
abbrev iA:=n8 b4 ev fa cl dp
abbrev rF:List e6:=[⟨0,Nat.sub 0x9249e4925 (d3 Gb),Gb⟩]
lemma qU:rF.all (iA 14)=true:=by decide +kernel
lemma q5t:Y b4 au 14 au:=A8 (G (I k4)) (E Uk (E P7 (E Rw (E q5c (E q5d (E q5s a2)))))) qU
lemma q5u:Y b4 ao 14 ao:=e0 d9 e1 (I (G (I d2))) Q3
lemma q5v:Y b4 aw 14 aw:=e0 d9 e1 (H (G (I d2))) J6
lemma q5w:Y b4 al 14 al:=e0 d9 e1 (G (F (I d2))) Bm
lemma qV:a4 dz jp ix cz 32 33 12 [] Ow be=true:=by decide +kernel
lemma q5x:Y dz be 12 []:=a7 (F (I k4)) (E Tl a2) qV
lemma qW:a4 dz jp ix cz 32 33 12 [cg] Ox ca=true:=by decide +kernel
lemma q5y:Y dz ca 12 [cg]:=a7 (I (I k4)) (E Tn a2) qW
lemma qX:a4 dz jp ix cz 32 33 12 [cf,cg] Oy ay=true:=by decide +kernel
lemma q5z:Y dz ay 12 [cf,cg]:=a7 (H (I k4)) (E Ud a2) qX
lemma qY:a4 dz jp ix cz 32 33 12 [cj,cf,cg] Oz az=true:=by decide +kernel
lemma q5A:Y dz az 12 [cj,cf,cg]:=a7 (G (H k4)) (E Uj a2) qY
lemma qZ:a4 dz jp ix cz 32 34 12 [cd,cj,cf,cg] Pa bk=true:=by decide +kernel
lemma q5B:Y dz bk 12 [cd,cj,cf,cg]:=a7 (F (H k4)) (E Bx a2) qZ
lemma q5C:V 14176800768 aj 5:=U (F (F (I d2))) P2
set_option maxHeartbeats 0 in
lemma rA:a4 dz jp ix cz gr yv 12 [ci,cd,cj,cf,cg] Pb aj=true:=by decide +kernel
lemma q5D:Y dz aj 12 [ci,cd,cj,cf,cg]:=a7 (I (H k4)) (E E5 (E Q8 (E (Z 4091 d8) (E R0 (E Z8 (E (Z 4091 w6) (E Vm (E K0 (E Ql (E Q0 (E Z5 (E Z7 (E P9 (E q5C (E Bb a2))))))))))))))) rA
lemma q5E:Y dz aj 12 [cd,cj,cf,cg]:=a9 ci (F (I (H c3))) q5B (a8 (I (F (I d2))) q5D)
lemma q5F:Y dz aj 12 [cj,cf,cg]:=a9 cd (I (F (H c3))) q5A (a8 (I (F (F b5))) q5E)
lemma q5G:Y dz aj 12 [cf,cg]:=a9 cj (F (F (H b9))) q5z (a8 (H (F (F b5))) q5F)
lemma q5H:Y dz aj 12 [cg]:=a9 cf (H (G (H b9))) q5y (a8 (G (I (F b5))) q5G)
lemma q5I:Y dz aj 12 []:=a9 cg (H (F (H b9))) q5x (a8 (F (I (F b5))) q5H)
lemma q5J:V dz aj 12:=f5 q5I
lemma q5K:Y b4 aj 14 aj:=e0 d9 e1 (H (F (I d2))) q5J
lemma q5L:Y b4 ak 14 ak:=e0 d9 e1 (G (I (I d2))) M6
lemma Un:V kg ai 9:=U (F (I (I d2))) Um
abbrev Gc:=f8 b4 ev Pc ai
abbrev iB:=n8 b4 ev fa cl dt
abbrev rG:List e6:=[⟨0,Nat.sub 0x25a27923925963 (d3 Gc),Gc⟩]
lemma rB:rG.all (iB 14)=true:=by decide +kernel
lemma q5M:Y b4 ai 14 ai:=A8 (H (H k4)) (E (Z 4094 J4) (E z5 (E D7 (E y8 (E Ai (E Un (E Ah (E H5 (E (Z 4094 Z0) a2))))))))) rB
lemma q5N:a6 38168168675 7:=b2 (U (I (I (I d2))) (a3 w9))
lemma Uo:a6 lh 8:=b2 (U (H (I (I d2))) (a3 t4))
lemma q5O:a6 gy 8:=b2 (U (G (H (I d2))) (a3 Uo))
lemma rC:a4 wf 4243968 30067983616 jt 32 32 7 [] Pd al=true:=by decide +kernel
lemma q5P:V wf al 7:=c4 (G (G k5)) (E x3 a2) rC
lemma q5Q:V 62277267072 ap 7:=U (F (H (I d2))) q5P
lemma cW:a4 dh io gi dd 2080 2144 8 [] Ev ap=true:=by decide +kernel
lemma eA:Y dh ap 8 []:=a7 (F (G k5)) (E q5Q (E Tf a2)) cW
lemma cX:a4 dh io gi dd 32 32 8 [cd] Ew ar=true:=by decide +kernel
lemma eB:Y dh ar 8 [cd]:=a7 (I (G k5)) (E Rz a2) cX
lemma V8:a6 yn 3:=b2 (U (I (H (I d2))) (a3 C8))
lemma cY:a4 dh io gi dd dt 0x208628a2924922 8 [cd,cf] Ex al=true:=by decide +kernel
lemma eC:Y dh al 8 [cd,cf]:=a7 (H (G k5)) (E (Z 4087 s1) (E (Z 4087 C8) (E (Z 4087 N3) (E (Z 4087 V8) (E (Z 4087 I0) (E (Z 4087 I1) (E (Z 4087 w4) (E (Z 4087 D5) (E w5 a2))))))))) cY
lemma eD:V og ao 8:=U (H (H (I d2))) Ck
lemma cZ:a4 dh io gi dd dt 0x1f8628a2924922 8 [cm,cd,cf] Ey ao=true:=by decide +kernel
lemma eE:Y dh ao 8 [cm,cd,cf]:=a7 (G (F k5)) (E (Z 4063 s1) (E (Z 4063 C8) (E (Z 4063 N3) (E (Z 4063 V8) (E (Z 4063 I0) (E (Z 4063 I1) (E (Z 4063 w4) (E (Z 4063 D5) (E eD a2))))))))) cZ
set_option maxHeartbeats 0 in
lemma dA:a4 dh io gi dd dw 0x8628a2924922 8 [cm,cp,cd,cf] Ez X=true:=by decide +kernel
lemma eF:Y dh X 8 [cm,cp,cd,cf]:=a7 (F (F k5)) (E (a3 s1) (E (a3 C8) (E (a3 N3) (E (a3 V8) (E (a3 I0) (E (a3 I1) (E (a3 w4) (E (a3 D5) a2)))))))) dA
lemma eG:Y dh X 8 [cm,cd,cf]:=a9 cp (G (I (G c3))) eE (a8 (G (G (H d2))) eF)
lemma eH:Y dh X 8 [cd,cf]:=a9 cm (F (G (G c0))) eC (a8 (F (G (H d2))) eG)
lemma eI:Y dh X 8 [cd]:=a9 cf (G (G (I c5))) eB (a8 (I (G (F b5))) eH)
lemma eJ:Y dh X 8 []:=a9 cd (F (I (H b7))) eA (a8 (G (F (F b5))) eI)
lemma y1:a6 dh 8:=b2 (f5 eJ)
lemma eK:a6 63250345600 8:=b2 (U (I (G (H d2))) (a3 y1))
lemma dB:a4 dc ey eo ce 2080 2146 11 [] Fa ap=true:=by decide +kernel
lemma eL:Y dc ap 11 []:=a7 (I (F k5)) (E Uh (E To a2)) dB
lemma dC:a4 dc ey eo ce 2080 2145 11 [cd] Fb aq=true:=by decide +kernel
lemma eM:Y dc aq 11 [cd]:=a7 (H (F k5)) (E Y7 (E Px a2)) dC
lemma eN:V gg ar 9:=U (H (G (H d2))) P8
lemma eO:V 62277267130 ar 9:=U (G (F (H d2))) Q4
lemma dD:a4 dc ey eo ce 2080 2145 11 [cd,ch] Fc ar=true:=by decide +kernel
lemma eP:Y dc ar 11 [cd,ch]:=a7 (G (I k5)) (E eN (E eO a2)) dD
lemma eQ:V ln ax 8:=U (F (F (H d2))) Bt
lemma dE:a4 dc ey eo ce 2080 2146 11 [cd,cf,ch] Fd ax=true:=by decide +kernel
lemma eR:Y dc ax 11 [cd,cf,ch]:=a7 (F (I k5)) (E eQ (E Ul a2)) dE
lemma dF:a4 dc ey eo ce 32 33 11 [cd,cf,cg,ch] Fe al=true:=by decide +kernel
lemma eS:Y dc al 11 [cd,cf,cg,ch]:=a7 (I (I k5)) (E Q4 a2) dF
lemma dG:a4 dc ey eo ce 32 34 11 [cm,cd,cf,cg,ch] Ff ao=true:=by decide +kernel
lemma eT:Y dc ao 11 [cm,cd,cf,cg,ch]:=a7 (H (I k5)) (E Bi a2) dG
lemma dH:a4 dc ey eo ce 32 33 11 [cm,cp,cd,cf,cg,ch] Fg ak=true:=by decide +kernel
lemma eU:Y dc ak 11 [cm,cp,cd,cf,cg,ch]:=a7 (G (H k5)) (E Pw a2) dH
lemma M2:a6 pp 7:=b2 (U (I (F (H d2))) (a3 w9))
lemma M3:a6 rh 7:=b2 (U (H (F (H d2))) (a3 Bq))
lemma dI:a4 dc ey eo ce fp fo 11 [4032,cm,cp,cd,cf,cg,ch] Fh aj=true:=by decide +kernel
lemma eV:Y dc aj 11 [4032,cm,cp,cd,cf,cg,ch]:=a7 (F (H k5)) (E (Z 4091 z6) (E (Z 4091 z8) (E (Z 4091 M2) (E (Z 4091 M3) (E (Z 4091 z7) (E (Z 4091 y1) (E (Z 4091 t8) (E (Z 4091 n2) (E (Z 4091 w6) (E (Z 4091 w3) (E (Z 4091 m4) (E (Z 4091 D6) (E (Z 4091 t5) (E (Z 4091 t9) (E (Z 4091 A3) (E (Z 4091 t4) (E (Z 4091 D0) (E (Z 4091 A0) (E Ts a2))))))))))))))))))) dI
lemma dJ:a4 dc ey eo ce fp fo 11 [4032,cs,cm,cp,cd,cf,cg,ch] Fi ai=true:=by decide +kernel
lemma eW:Y dc ai 11 [4032,cs,cm,cp,cd,cf,cg,ch]:=a7 (I (H k5)) (E (Z 4094 z6) (E (Z 4094 z8) (E (Z 4094 M2) (E (Z 4094 M3) (E (Z 4094 z7) (E (Z 4094 y1) (E (Z 4094 t8) (E (Z 4094 n2) (E (Z 4094 w6) (E (Z 4094 w3) (E (Z 4094 m4) (E (Z 4094 D6) (E (Z 4094 t5) (E (Z 4094 t9) (E (Z 4094 A3) (E (Z 4094 t4) (E (Z 4094 D0) (E (Z 4094 A0) (E Un a2))))))))))))))))))) dJ
lemma dK:a4 dc ey eo ce fp fo 11 [63,4032,cs,cm,cp,cd,cf,cg,ch] Fj au=true:=by decide +kernel
lemma eX:Y dc au 11 [63,4032,cs,cm,cp,cd,cf,cg,ch]:=a7 (H (H k5)) (E (Z 4031 z6) (E (Z 4031 z8) (E (Z 4031 M2) (E (Z 4031 M3) (E (Z 4031 z7) (E (Z 4031 y1) (E (Z 4031 t8) (E (Z 4031 n2) (E (Z 4031 w6) (E (Z 4031 w3) (E (Z 4031 m4) (E (Z 4031 D6) (E (Z 4031 t5) (E (Z 4031 t9) (E (Z 4031 A3) (E (Z 4031 t4) (E (Z 4031 D0) (E (Z 4031 A0) (E Tp a2))))))))))))))))))) dK
lemma dL:a4 dc ey eo ce kq xl 11 [63,4032,cs,cm,cp,ci,cd,cf,cg,ch] Fk X=true:=by decide +kernel
lemma eY:Y dc X 11 [63,4032,cs,cm,cp,ci,cd,cf,cg,ch]:=a7 (i0 (G r8)) (E (a3 z6) (E (a3 z8) (E (a3 M2) (E (a3 M3) (E (a3 z7) (E (a3 y1) (E (a3 t8) (E (a3 n2) (E (a3 w6) (E (a3 w3) (E (a3 m4) (E (a3 D6) (E (a3 t5) (E (a3 t9) (E (a3 A3) (E (a3 t4) (E (a3 D0) (E (a3 A0) a2)))))))))))))))))) dL
lemma eZ:Y dc X 11 [63,4032,cs,cm,cp,cd,cf,cg,ch]:=a9 ci (G (G (F c3))) eX (a8 (G (I (H d2))) eY)
lemma fA:Y dc X 11 [4032,cs,cm,cp,cd,cf,cg,ch]:=a9 63 (H (I (H b7))) eW (a8 (F (I (H d2))) eZ)
lemma fB:Y dc X 11 [4032,cm,cp,cd,cf,cg,ch]:=a9 cs (F (H (H b7))) eV (a8 (I (I (H d2))) fA)
lemma fC:Y dc X 11 [cm,cp,cd,cf,cg,ch]:=a9 4032 (H (H (H b7))) eU (a8 (H (I (H d2))) fB)
lemma fD:Y dc X 11 [cm,cd,cf,cg,ch]:=a9 cp (G (I (G c3))) eT (a8 (G (H (H d2))) fC)
lemma fE:Y dc X 11 [cd,cf,cg,ch]:=a9 cm (F (G (G c0))) eS (a8 (F (H (H d2))) fD)
lemma fF:Y dc X 11 [cd,cf,ch]:=a9 cg (H (F (H b7))) eR (a8 (I (H (H d2))) fE)
lemma fG:Y dc X 11 [cd,ch]:=a9 cf (G (G (I c5))) eP (a8 (H (H (H d2))) fF)
lemma fH:Y dc X 11 [cd]:=a9 ch (F (F (H b7))) eM (a8 (I (I (I c8))) fG)
lemma fI:Y dc X 11 []:=a9 cd (F (I (H b7))) eL (a8 (G (F (F b5))) fH)
lemma Ft:a6 dc 11:=b2 (f5 fI)
lemma Fu:a6 vi 11:=b2 (U (G (G g7)) (a3 Ft))
lemma dM:a4 cu ec dy cq 32 32 9 [] Fl ai=true:=by decide +kernel
lemma Fv:V cu ai 9:=c4 (i5 (G r8)) (E z5 a2) dM
lemma fJ:Y cu bf 9 []:=g8 [] (a5 (F (G (F c8))) Fv)
lemma dN:a4 cu ec dy cq 32 32 9 [] Fm al=true:=by decide +kernel
lemma Fw:V cu al 9:=c4 (i0 (F r8)) (E Q7 a2) dN
lemma fK:Y cu bd 9 [63]:=g8 [63] (a5 (I (F (G b5))) Fw)
lemma fL:Y cu bg 9 [63,cm]:=g8 [63,cm] (a5 (F (H (F c6))) Q1)
lemma fM:Y cu az 9 [63,cm,cp]:=g8 [63,cm,cp] (a5 (H (H (F b6))) Bh)
lemma fN:V lu ap 4:=U (i0 (F (G g7))) O1
lemma V9:a6 my 7:=b2 (U (i5 (F (G g7))) (a3 Q2))
set_option maxHeartbeats 0 in
lemma dO:a4 cu ec dy cq dw 0x8a1924924923 9 [63,cs,cm,cp] Fn ap=true:=by decide +kernel
lemma fO:Y cu ap 9 [63,cs,cm,cp]:=a7 (i5 (F r8)) (E (Z 3967 o9) (E Pm (E H3 (E Ce (E fN (E H4 (E (Z 3967 V9) (E (Z 3967 x0) a2)))))))) dO
lemma fP:Y cu ap 9 [63,cm,cp]:=a9 cs (I (G g7)) fM (a8 (i0 (H (G g7))) fO)
lemma fQ:Y cu ap 9 [63,cm]:=a9 cp (i5 (H (G g7))) fL (a8 (G (F g7)) fP)
lemma fR:Y cu ap 9 [63]:=a9 cm (i0 (F (F g7))) fK (a8 (i5 (F (F g7))) fQ)
lemma fS:Y cu ap 9 []:=a9 63 (i0 (I (F g7))) fJ (a8 (i5 (I (F g7))) fR)
lemma fT:V me au 6:=U (i0 (H (F g7))) R9
lemma fU:V gm au 7:=U (i5 (H (F g7))) Uf
lemma dP:a4 cu ec dy cq ew 0x218228a2 9 [] Fo au=true:=by decide +kernel
lemma fV:V cu au 9:=c4 (i0 (I r8)) (E (Z 4031 x0) (E Rv (E fT (E Uk (E fU a2))))) dP
lemma fW:Y cu au 9 [cd]:=g8 [cd] fV
lemma fX:V ky ax 4:=U (G (I g7)) O1
lemma fY:V 20406075411 ax 6:=U (i0 (F (I g7))) Re
lemma fZ:V sj ax 6:=U (i5 (F (I g7))) o1
lemma dQ:a4 cu ec dy cq ew 0x208a2924 9 [] Fp ax=true:=by decide +kernel
lemma gA:V cu ax 9:=c4 (i5 (I r8)) (E O1 (E fX (E fY (E fZ (E Bg a2))))) dQ
lemma gB:Y cu ax 9 [ci,cd]:=g8 [ci,cd] gA
lemma gC:Y cu al 9 [ci,cd,cg]:=g8 [ci,cd,cg] Fw
lemma gD:Y cu ao 9 [cm,ci,cd,cg]:=g8 [cm,ci,cd,cg] Q1
lemma gE:Y cu aj 9 [cm,cp,ci,cd,cg]:=g8 [cm,cp,ci,cd,cg] Bh
lemma gH:Y cu ai 9 [cs,cm,cp,ci,cd,cg]:=g8 [cs,cm,cp,ci,cd,cg] Fv
lemma gI:V mx an 4:=U (I (I g7)) u4
lemma gJ:V fu an 4:=U (i0 (H (I g7))) X6
set_option maxHeartbeats 0 in
lemma dR:a4 cu ec dy cq de xp 9 [63,cs,cm,cp,ci,cd,cg] Fq an=true:=by decide +kernel
lemma gK:Y cu an 9 [63,cs,cm,cp,ci,cd,cg]:=a7 (i0 (H r8)) (E (Z 3839 t7) (E (Z 3839 z3) (E (Z 3839 H7) (E (Z 3839 t9) (E (Z 3839 By) (E (Z 3839 z9) (E (Z 3839 I8) (E (Z 3839 E8) (E (Z 3839 Bp) (E (Z 3839 V9) (E (Z 3839 u0) (E (Z 3839 x0) (E I7 (E N6 (E Fx (E gI (E gJ a2))))))))))))))))) dR
abbrev cR:=f8 cu ec Fr X
abbrev cT:=n8 cu ec dy cq fe
abbrev V6:=j2 cq fe 0x8a38648e49238e3863 9 [63,cs,cm,cp,ci,cd,cj,cg] cu cR
abbrev V5:=V6.flatMap (fun s=>i6 cu cq fe 8 (true,s))
abbrev V1:=r4 cu ec dy cq fe 8
set_option maxHeartbeats 0 in
lemma aZ:(V5.take 44).all (V1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bA:(V5.drop 44).all (V1)=true:=by decide +kernel
lemma cN:V5.all (V1)=true:=u6 aZ bA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:V6.all (cT 9)=true:=u7 cu ec dy cq fe 6 V6 (by decide +kernel) cN
lemma gM:Y cu X 9 [63,cs,cm,cp,ci,cd,cj,cg]:=a7 (i0 (i5 (H r8))) (E (a3 t7) (E (a3 z3) (E (a3 H7) (E (a3 t9) (E (a3 By) (E (a3 z9) (E (a3 I8) (E (a3 E8) (E (a3 Bp) (E (a3 V9) (E (a3 u0) (E (a3 x0) a2)))))))))))) dS
lemma gN:Y cu X 9 [63,cs,cm,cp,ci,cd,cg]:=a9 cj (I (H (F c5))) gK (a8 (i5 (H (I g7))) gM)
lemma gO:Y cu X 9 [cs,cm,cp,ci,cd,cg]:=a9 63 (H (I (H b7))) gH (a8 (G (H g7)) gN)
lemma gP:Y cu X 9 [cm,cp,ci,cd,cg]:=a9 cs (F (H (H b7))) gE (a8 (i0 (F (H g7))) gO)
lemma gQ:Y cu X 9 [cm,ci,cd,cg]:=a9 cp (G (I (G c3))) gD (a8 (i5 (F (H g7))) gP)
lemma gR:Y cu X 9 [ci,cd,cg]:=a9 cm (F (G (G c0))) gC (a8 (i0 (I (H g7))) gQ)
lemma gS:Y cu X 9 [ci,cd]:=a9 cg (H (F (H b7))) gB (a8 (H (G (F b9))) gR)
lemma gT:Y cu X 9 [cd]:=a9 ci (G (G (F c3))) fW (a8 (F (F (F b9))) gS)
lemma gU:Y cu X 9 []:=a9 cd (F (I (H b7))) fS (a8 (G (F (F b5))) gT)
lemma gV:a6 cu 9:=b2 (f5 gU)
lemma gW:a6 33806219231 11:=b2 (U (i5 (I (H g7))) (a3 Fu))
lemma gX:a6 oo 8:=b2 (U (i0 (H (H g7))) (a3 y1))
lemma gY:a6 385971671 8:=b2 (U (i5 (H (H g7))) (a3 Bw))
abbrev Eu:=f8 b4 ev Fs (B 4095)
abbrev cU:=n8 b4 ev fa cl cv
abbrev V7:List e6:=[⟨0,Nat.sub kz (d3 Eu),Eu⟩]
abbrev j5:=V7.flatMap (fun s=>i6 b4 cl cv 13 (true,s))
abbrev n0:=r4 b4 ev fa cl cv 13
abbrev L7:=r4 b4 ev fa cl cv 12
abbrev L5:=(j5.take 1).flatMap (i6 b4 cl cv 12)
set_option maxHeartbeats 0 in
lemma Za:(L5.take 8).all (L7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zb:((L5.drop 8).take 6).all (L7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zc:(L5.drop 14).all (L7)=true:=by decide +kernel
lemma Zl:L5.all (L7)=true:=u6 Za (j3 Zb Zc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bB:(j5.take 1).all (n0)=true:=Cy b4 ev fa cl cv 10 (j5.take 1) (by decide +kernel) Zl
set_option maxHeartbeats 0 in
lemma bC:((j5.drop 1).take 5).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bD:((j5.drop 6).take 1).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bE:((j5.drop 7).take 2).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bF:((j5.drop 9).take 3).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bG:((j5.drop 12).take 1).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bH:((j5.drop 13).take 1).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bI:((j5.drop 14).take 4).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bJ:((j5.drop 18).take 1).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bK:((j5.drop 19).take 2).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aH:((j5.drop 21).take 3).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aI:((j5.drop 24).take 2).all (n0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aJ:(j5.drop 26).all (n0)=true:=by decide +kernel
lemma cO:j5.all (n0)=true:=u6 bB (j3 bC (j3 bD (j3 bE (j3 bF (j3 bG (j3 bH (j3 bI (j3 bJ (j3 bK (j3 aH (j3 aI aJ)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:V7.all (cU 14)=true:=u7 b4 ev fa cl cv 11 V7 (by decide +kernel) cO
lemma gZ:Y b4 (B 4095) 14 (B 4095):=A8 (i5 (i5 (H r8))) (E (Z 4095 w9) (E (Z 4095 Q2) (E (Z 4095 Q9) (E (Z 4095 z7) (E (Z 4095 I5) (E (Z 4095 q5N) (E (Z 4095 A3) (E (Z 4095 z8) (E (Z 4095 y9) (E (Z 4095 z3) (E (Z 4095 t6) (E (Z 4095 Ug) (E (Z 4095 t8) (E (Z 4095 Bw) (E (Z 4095 Pu) (E (Z 4095 Uo) (E (Z 4095 q5O) (E (Z 4095 eK) (E (Z 4095 y1) (E (Z 4095 Ft) (E (Z 4095 Fu) (E (Z 4095 Ba) (E (Z 4095 Tu) (E (Z 4095 Ub) (E (Z 4095 Rp) (E (Z 4095 J4) (E (Z 4095 A6) (E (Z 4095 Y9) (E (Z 4095 s0) (E (Z 4095 gV) (E (Z 4095 m4) (E (Z 4095 Sf) (E (Z 4095 gW) (E (Z 4095 J7) (E (Z 4095 gX) (E (Z 4095 Ag) (E (Z 4095 y7) (E (Z 4095 q3) (E (Z 4095 Pz) (E (Z 4095 D0) (E (Z 4095 d8) (E (Z 4095 Ao) (E (Z 4095 gY) (E (Z 4095 I0) (E (Z 4095 Qa) (E (Z 4095 Sc) (E (Z 4095 u0) (E (Z 4095 S5) (E (Z 4095 Bc) a2))))))))))))))))))))))))))))))))))))))))))))))))) dT
abbrev Zx:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:a1 b4 e2 fa cl 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yx:(j2 cl 0 0 14 [] b4 (f8 b4 e2 [] X)).all (fun s=>Zx.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zd:a6 b4 14:=Yz aB d9 Yx (E rO (E rS (E rT (E rY (E rZ (E sC (E q11 (E q1k (E q22 (E q23 (E q24 (E q25 (E q28 (E q2a (E q2b (E q2c (E q2d (E q2t (E q2u (E q2v (E q2w (E q2x (E q2y (E q4t (E q4v (E q4w (E q4y (E q4R (E q4S (E q4W (E q4X (E q4Y (E q4Z (E q50 (E q51 (E q52 (E q53 (E q54 (E q55 (E q57 (E q5b (E q5t (E q5u (E q5v (E q5w (E q5K (E q5L (E q5M (E gZ a2)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,U9 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4106408566:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f6 b4 (Bz b4) (d6 r6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aD i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d6 r6 i=0
      . exact Or.inl hx0
      . by_cases hx1:d6 r6 i=b4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zi Ep (Nat.le_of_not_lt h))
 have hfin:d6 (G2 C.gates r6) C.output=e2:=by
  rw [← aC,d6,Zo,List.map_map]
  congr 1;unfold r6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=F7 (nu2:=1) (Zp C.gates hF F3.1 F3.2.1 12 r6 (Bz b4) Ep bU hinv C.output hfin) hs (by rw [Wp];exact hN)
 rw [← F3.2.2] at hb
 exact Zd hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cV (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4106408566:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124742__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def V0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[5,6]⟩,⟨.or,[8,12]⟩,⟨.or,[6,9]⟩,⟨.or,[5,14]⟩,⟨.or,[3,14]⟩,⟨.or,[2,13]⟩,⟨.or,[10,16]⟩,⟨.or,[0,15]⟩,⟨.and,[17,18]⟩,⟨.or,[1,7]⟩,⟨.or,[20,21]⟩,⟨.or,[15,22]⟩,⟨.and,[19,22]⟩,⟨.not,[23]⟩,⟨.or,[24,25]⟩],26⟩
theorem cS:PEqualNP.MetaComplexity.FanInTwo V0:=by
 intro g hg
 simp only [V0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124742__k15_aux
open PEqualNP.Outside.V_meta_124742__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124742__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨V0, cS, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cV C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
